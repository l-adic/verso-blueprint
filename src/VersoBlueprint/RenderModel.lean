/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import VersoBlueprint.RenderModel.Data
public meta import VersoBlueprint.RenderModel.Data
public meta import VersoBlueprint.ExternalRefSnapshot
public meta import VersoBlueprint.ExternalRefSnapshot.Data
public meta import VersoBlueprint.Macros.Data
public meta import VersoBlueprint.Realizations.Assessment
public meta import VersoBlueprint.TraversalIndex

public meta section

open Lean Verso Doc
open Verso.Genre (Manual)
open Verso.Genre.Manual

namespace Informal

/-- Reject environments whose imported facts are hidden or conflicting. -/
private def checkCaptureEnvironment : Lean.Elab.Term.TermElabM Unit := do
  if (← getEnv).header.isModule then
    throwError "Blueprint capture cannot run from inside a `module` file because Lean hides imported `.olean.private` proof bodies and `.olean.server` docstrings/ranges. Run `lake exe vbp build` (which runs `#blueprint_build` from a disposable non-module wrapper) or invoke `#blueprint_build` from a non-module file; see `doc/GETTING_STARTED.md`."
  Environment.reportImportedConflicts

/-- Environment-derived capture inputs collected in `TermElabM`, before pure projection
and IO source-link/path finalization. -/
structure CollectedSite where
  snapshot : Realizations.Assessment.Snapshot
  state : Environment.State
  options : Lean.Options
  projectTexPreludeChunks : Array String
  externalDeclSnippets : Informal.DeclSnippet.RenderExternalDeclSnippets
  externalRefFacts : ExternalRefEnvFacts

/-- Raw inline-declaration source locations captured per node before workspace reconciliation. -/
abbrev InlineDeclLocations := Lean.NameMap (Option Name × Data.SourceLocationResult)

/-- Purely projected site data before IO source-link and path reconciliation. -/
structure ProjectedSite where
  nodes : Array (RenderNode × InlineDeclLocations)
  groups : Array (Name × String)
  completion : Option Realizations.Assessment.Completion.Progress
  frontier : Frontier.Snapshot
  realizationDocuments : Array RealizationDocuments.Payload
  docstringBlocks : Realizations.Capture.RenderDocstrings
  externalDeclSnippets : Informal.DeclSnippet.RenderExternalDeclSnippets
  projectTexPreludeChunks : Array String
  options : Lean.Options
  externalRefFacts : ExternalRefEnvFacts

/-- Stage 1: collect all `Environment`/options/declaration-range facts inside `TermElabM`. -/
def collectSite (snapshot : Realizations.Assessment.Snapshot) :
    Lean.Elab.Term.TermElabM CollectedSite := do
  checkCaptureEnvironment
  let env ← getEnv
  let options ← getOptions
  let state := Environment.informalExt.getState env
  let externalDeclSnippets ← checkedExternalDeclSnippetStore (state.inventory.toArray.map (·.2))
  let externalCanonicals : Array Name :=
    state.inventory.toArray.foldl (init := #[]) fun acc (_, inv) =>
      inv.externalAssociationSnapshots.foldl (init := acc) fun acc ref =>
        if ref.present then acc.push ref.canonical.eraseMacroScopes else acc
  let externalRefFacts ← ExternalRefEnvFacts.collect externalCanonicals
  let projectTexPreludeChunks := Macros.texPreludeChunksOfEnv env
  return {
    snapshot
    state
    options
    projectTexPreludeChunks
    externalDeclSnippets
    externalRefFacts
  }

/-- Stage 2: pure projection from collected capture data to nodes, groups, completion,
frontier, and raw inline-declaration locations (no `TermElabM` or `IO`). -/
def projectSite (collected : CollectedSite) : ProjectedSite :=
  let snapshot := collected.snapshot
  let state := collected.state
  let (completion, frontier, realizationDocuments) := snapshot.completionWithFrontier
  let assessments := snapshot.assessmentMap
  let assessmentFor (label : Name) :=
    match assessments.get? label with
    | some assessment => assessment
    | none => snapshot.assessmentFor label
  let rawNodes := TraversalIndex.Nodes.capture state (some snapshot)
    (fun label => some (assessmentFor label))
  let nodes := rawNodes.map fun node =>
    let sourceInfo : InlineDeclLocations := match state.inventory.get? node.label with
      | some inv =>
        inv.inlineCodes.foldl (init := {}) fun acc code =>
          let mod? := if code.moduleName.isAnonymous then none else some code.moduleName
          let acc := code.definedDefs.foldl (init := acc) fun acc decl =>
            acc.insert decl.name.eraseMacroScopes (mod?, decl.sourceLocation)
          code.definedTheorems.foldl (init := acc) fun acc decl =>
            acc.insert decl.name.eraseMacroScopes (mod?, decl.sourceLocation)
      | none => {}
    ({ node with completion := completion.byNode.get? node.label }, sourceInfo)
  {
    nodes
    groups := state.groups.toArray
    completion := some completion.progress
    frontier
    realizationDocuments
    docstringBlocks := snapshot.renderDocstringBlocks
    externalDeclSnippets := collected.externalDeclSnippets
    projectTexPreludeChunks := collected.projectTexPreludeChunks
    options := collected.options
    externalRefFacts := collected.externalRefFacts
  }

/-- Stage 3: IO-only finalization of external declaration source links and inline
declaration source paths, deduplicating search paths, `.olean` lookups, external ref
resolution, and module path reconciliation across all nodes. -/
def finishSite (root : System.FilePath) (projected : ProjectedSite) : IO RenderModel := do
  let refSession ← ExternalRefRefreshSession.create projected.options root projected.externalRefFacts
  let reconcileCache ← IO.mkRef ({} : Std.HashMap (Option Name × String) (Except String String))
  let reconcileCached (mod? : Option Name) (rawLoc : Data.SourceLocationResult) :
      IO Data.SourceLocationResult := do
    let some loc := rawLoc.location | return rawLoc
    if !rawLoc.ok then
      return rawLoc
    let key := (mod?, loc.path)
    match (← reconcileCache.get)[key]? with
    | some (.ok relPath) =>
      return { rawLoc with location := some { loc with path := relPath } }
    | some (.error message) =>
      return Data.SourceLocationResult.unavailable message
    | none =>
      let reconciled ← Data.SourceLocationResult.reconcileForModule root mod?
        (Data.SourceLocationResult.found loc)
      match reconciled.ok, reconciled.location with
      | true, some rloc =>
        reconcileCache.modify (·.insert key (.ok rloc.path))
        return { rawLoc with location := some { loc with path := rloc.path } }
      | _, _ =>
        let msg := reconciled.error.getD "inline Lean declaration source location unavailable"
        reconcileCache.modify (·.insert key (.error msg))
        return Data.SourceLocationResult.unavailable msg
  let nodes ← projected.nodes.mapM fun (node, sourceInfo) => do
    let externalRefs ← node.externalRefs.mapM refSession.refresh
    let proofExternalRefs ← node.proofExternalRefs.mapM refSession.refresh
    let reconcileDecl (entry : CodeDeclData) : IO CodeDeclData := do
      match sourceInfo.get? entry.name.eraseMacroScopes with
      | some (mod?, rawLoc) =>
        let sourceLocation ← reconcileCached mod? rawLoc
        pure { entry with sourceLocation }
      | none => pure entry
    let definedDefs ← node.literateDeclarations.definedDefs.mapM reconcileDecl
    let definedTheorems ← node.literateDeclarations.definedTheorems.mapM reconcileDecl
    pure { node with
      externalRefs
      proofExternalRefs
      literateDeclarations := { definedDefs, definedTheorems } }
  return {
    nodes
    groups := projected.groups
    completion := projected.completion
    frontier := projected.frontier
    realizationDocuments := projected.realizationDocuments
    docstringBlocks := projected.docstringBlocks
    externalDeclSnippets := projected.externalDeclSnippets
    projectTexPreludeChunks := projected.projectTexPreludeChunks
  }

/-- Project an assessed realization snapshot and the current environment into a
typed `RenderModel`. -/
def RenderModel.ofSnapshot (snapshot : Realizations.Assessment.Snapshot) :
    Lean.Elab.Term.TermElabM RenderModel := do
  let collected ← collectSite snapshot
  let projected := projectSite collected
  let root ← workspaceRoot
  liftM <| finishSite root projected

/-- Capture the project's typed `RenderModel` through the single configured
realization projection (`Realizations.Assessment.elabRender`). -/
def captureRenderModel : Lean.Elab.Term.TermElabM RenderModel := do
  checkCaptureEnvironment
  Realizations.Assessment.elabRender RenderModel.ofSnapshot

/-- Capture the project's typed `RenderModel` for site builders invoked via
`#blueprint_build`. -/
def captureBlueprint : Lean.Elab.Term.TermElabM BlueprintCapture := do
  let model ← captureRenderModel
  return { model }

end Informal

end
