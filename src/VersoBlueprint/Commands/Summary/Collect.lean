/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import VersoBlueprint.Realizations.Completion
public import VersoBlueprint.Commands.Summary.Data
public import VersoBlueprint.Commands.Summary.Order
public import VersoBlueprint.Data
public import VersoBlueprint.Environment
public import VersoBlueprint.Graph
public import VersoBlueprint.Informal.Block.Common
public import VersoBlueprint.RenderModel.Data

public section

namespace Informal.Commands

/-!
Collects captured Blueprint nodes and frontier state into the serializable summary payload.
-/

open Lean
open Informal Data Environment
open Realizations

register_option verso.blueprint.summary.debugDiagnostics : Bool := {
  defValue := false
  descr := "Show maintainer diagnostics such as external declaration render failures in blueprint summaries"
}

structure EntryStatusFlags where
  completed : Bool := false
  completedDepsNo : Bool := false
  withIncompleteCode : Bool := false
  noProof : Bool := false
  hasAxiomLike : Bool := false
deriving Inhabited

private structure UsageCounts where
  statementUses : Nat := 0
  proofUses : Nat := 0
deriving Inhabited

private def UsageCounts.directUses (counts : UsageCounts) : Nat :=
  counts.statementUses + counts.proofUses

private def buildUsageMaps (entries : Array RenderNode) :
    NameMap UsageCounts × NameMap (Array Name) := Id.run do
  let mut counts : NameMap UsageCounts := {}
  let mut reverse : NameMap (Array Name) := {}
  for node in entries do
    for (target, deps) in Relation.byTarget node.statementUses node.proofUses do
      let usage := deps.foldl (init := counts.getD target {}) fun acc dep =>
        match dep.facet with
        | .statement => { acc with statementUses := acc.statementUses + 1 }
        | .proof => { acc with proofUses := acc.proofUses + 1 }
      counts := counts.insert target usage
      reverse := reverse.alter target fun labels => some ((labels.getD #[]).push node.label)
  return (counts, reverse)

partial def downstreamUseCount (reverseMap : NameMap (Array Name))
    (pending : List Name) (visited : NameSet := {}) (count : Nat := 0) : Nat :=
  match pending with
  | [] => count
  | label :: rest =>
    if visited.contains label then
      downstreamUseCount reverseMap rest visited count
    else
      let next := (reverseMap.getD label #[]).toList
      downstreamUseCount reverseMap (next ++ rest) (visited.insert label) (count + 1)

private def bumpEntryStatus (acc : EntryStatusCounts) (flags : EntryStatusFlags) : EntryStatusCounts :=
  {
    completed := acc.completed + (if flags.completed then 1 else 0)
    completedDepsNo := acc.completedDepsNo + (if flags.completedDepsNo then 1 else 0)
    withIncompleteCode := acc.withIncompleteCode + (if flags.withIncompleteCode then 1 else 0)
    noProof := acc.noProof + (if flags.noProof then 1 else 0)
  }

private def entryStatusFlags (assessment : Validation.NodeAssessment) : EntryStatusFlags :=
  let localFormalized := assessment.isLocallyComplete
  let withIncompleteCode := assessment.hasNative && !assessment.statementLocallyComplete
  {
    completed := assessment.isComplete
    completedDepsNo := localFormalized && !assessment.isComplete
    withIncompleteCode
    noProof := assessment.proof.any (!·.isLocallyComplete)
    hasAxiomLike := assessment.axiomLike
  }

private def mkIndexItem (label : Name) (kind : Data.NodeKind) (leanObjects : List Name := []) : IndexItem :=
  { label, kind := toString kind, leanObjects }

private def ownerDisplayName (node : RenderNode) : Option String :=
  match node.owner with
  | some owner => some (node.ownerDisplayName.getD owner.toString)
  | none => none

private def mkActionableItem?
    (assessment : Validation.NodeAssessment) (stage? : Option String)
    (usageMap : NameMap UsageCounts) (reverseMap : NameMap (Array Name))
    (node : RenderNode) (leanObjects : List Name) : Option PriorityItem :=
  let (statementStatus, proofStatus) := Informal.Graph.statusesForAssessment assessment stage?
  match stage? with
  | Option.none => Option.none
  | Option.some stage =>
    let usage := usageMap.getD node.label {}
    let downstreamUses := downstreamUseCount reverseMap (reverseMap.getD node.label #[]).toList
    Option.some {
      label := node.label
      kind := toString node.kind
      stage
      priority := node.priority
      ownerDisplayName := ownerDisplayName node
      effort := node.effort
      prUrl := node.prUrl
      issueUrl := node.issueUrl
      tags := node.tags.toList
      statementStatus := Informal.Graph.StatementStatus.toText statementStatus
      proofStatus := if assessment.proof.isSome then Informal.Graph.ProofStatus.toText proofStatus else ""
      directUses := usage.directUses
      downstreamUses
      leanObjects
    }

private def metadataIsQuickWin (priority effort : Option String) : Bool :=
  priority == some "high" && effort == some "small"

private def priorityItemIsQuickWin (item : PriorityItem) : Bool :=
  metadataIsQuickWin item.priority item.effort

private def addParentTheoremLikeItem (groups : NameMap (List IndexItem)) (parent : Name) (item : IndexItem) :
    NameMap (List IndexItem) :=
  groups.insert parent (item :: groups.getD parent [])

private structure SummaryBuildContext where
  actionableStages : NameMap String
  entries : Array RenderNode
  entriesByLabel : Std.HashMap Name RenderNode
  parentChildren : NameMap (Array Name)
  groupHeaders : NameMap String
  usageMap : NameMap UsageCounts
  reverseMap : NameMap (Array Name)

private def mkSummaryBuildContext (nodes : Array RenderNode)
    (actionableStages : NameMap String)
    (groups : Array (Name × String)) : SummaryBuildContext :=
  let entries := nodes.qsort (fun a b => a.label.toString < b.label.toString)
  let entriesByLabel := entries.foldl (init := ({} : Std.HashMap Name RenderNode)) fun acc node =>
    acc.insert node.label node
  let parentChildren := entries.foldl (init := ({} : NameMap (Array Name))) fun acc node =>
    match node.parent with
    | none => acc
    | some parent => acc.insert parent ((acc.getD parent #[]).push node.label)
  let groupHeaders := groups.foldl (init := ({} : NameMap String)) fun acc (label, title) =>
    acc.insert label title
  let (usageMap, reverseMap) := buildUsageMaps entries
  {
    actionableStages
    entries
    entriesByLabel
    parentChildren
    groupHeaders
    usageMap
    reverseMap
  }

private def SummaryBuildContext.downstreamUses (ctx : SummaryBuildContext) (label : Name) : Nat :=
  downstreamUseCount ctx.reverseMap (ctx.reverseMap.getD label #[]).toList

private def SummaryBuildContext.assessmentFor (ctx : SummaryBuildContext) (label : Name) :
    Validation.NodeAssessment :=
  ((ctx.entriesByLabel[label]?).bind (·.assessment)).getD {}

private def SummaryBuildContext.summaryFactsFor (ctx : SummaryBuildContext) (label : Name) :
    NodeSummaryFacts :=
  ((ctx.entriesByLabel[label]?).map (·.summaryFacts)).getD {}

private def SummaryBuildContext.actionableItem? (ctx : SummaryBuildContext)
    (node : RenderNode) : Option PriorityItem :=
  mkActionableItem? (node.assessment.getD {}) (ctx.actionableStages.get? node.label)
    ctx.usageMap ctx.reverseMap node node.summaryFacts.leanObjects.toList

private def SummaryBuildContext.childEntries (ctx : SummaryBuildContext) (children : Array Name) :
    Array RenderNode :=
  children.filterMap fun child => ctx.entriesByLabel[child]?

private def Summary.bumpNodeKindStatus (summary : Summary)
    (kind : Data.NodeKind) (flags : EntryStatusFlags) : Summary :=
  match kind with
  | Data.NodeKind.definition =>
    { summary with
      definitions := summary.definitions + 1
      definitionStatus := bumpEntryStatus summary.definitionStatus flags
    }
  | Data.NodeKind.proposition =>
    { summary with
      propositions := summary.propositions + 1
      propositionStatus := bumpEntryStatus summary.propositionStatus flags
    }
  | Data.NodeKind.lemma =>
    { summary with
      lemmas := summary.lemmas + 1
      lemmaStatus := bumpEntryStatus summary.lemmaStatus flags
    }
  | Data.NodeKind.theorem =>
    { summary with
      theorems := summary.theorems + 1
      theoremStatus := bumpEntryStatus summary.theoremStatus flags
    }
  | Data.NodeKind.corollary =>
    { summary with
      corollaries := summary.corollaries + 1
      corollaryStatus := bumpEntryStatus summary.corollaryStatus flags
    }

private def Summary.bumpAxiomStatus (summary : Summary) (flags : EntryStatusFlags) : Summary :=
  if flags.hasAxiomLike then
    { summary with
      axioms := summary.axioms + 1
      axiomStatus := bumpEntryStatus summary.axiomStatus flags
    }
  else
    summary

private def collectSummaryOverview (ctx : SummaryBuildContext) : Summary :=
  ctx.entries.foldl (init := ({} : Summary)) fun acc node =>
    let label := node.label
    let assessment := node.assessment.getD {}
    let facts := node.summaryFacts
    let hasStatement := facts.hasStatementProse
    let hasProof := facts.hasProofProse
    let hasCode := assessment.hasNative
    let statusFlags := entryStatusFlags assessment
    let kindStr := toString node.kind
    let leanObjects := facts.leanObjects.toList
    let incompleteDetails : List IncompleteItem :=
      facts.incompleteDetails.toList.map fun fact => {
        label
        kind := kindStr
        decl := fact.decl
        isTheorem := fact.isTheorem
        status := fact.status
      }
    let missingLeanDecls : List MissingLeanDeclItem :=
      facts.missingLeanDecls.toList.map fun decl => {
        label
        kind := kindStr
        written := decl
        canonical := decl
      }
    let renderFailures : List RenderFailureItem :=
      facts.renderFailures.toList.map fun fact => {
        label
        kind := kindStr
        written := fact.written
        canonical := fact.canonical
        message := fact.message
      }
    -- This is authored prose coverage inventory, not a validation requirement:
    -- prose can remain unassessed without erasing the fact that it is absent.
    let missingProseCoverage := hasCode &&
      ((node.kind.isTheoremLike && !hasProof) || !hasStatement)
    let item := mkIndexItem label node.kind leanObjects
    let pendingInformalEntries :=
      if missingProseCoverage then item :: acc.pendingInformalEntries else acc.pendingInformalEntries
    -- The two indexes partition the catalog, including entries without rendered occurrences.
    let (definitionIndex, theoremLikeIndex) :=
      if node.kind.isTheoremLike then
        (acc.definitionIndex, item :: acc.theoremLikeIndex)
      else
        (item :: acc.definitionIndex, acc.theoremLikeIndex)
    let axiomIndex := if statusFlags.hasAxiomLike then item :: acc.axiomIndex else acc.axiomIndex
    let acc := { acc with
      totalEntries := acc.totalEntries + 1
      leanOnlyEntries := acc.leanOnlyEntries + (if hasCode && !hasStatement then 1 else 0)
      informalOnlyEntries := acc.informalOnlyEntries + (if hasStatement && !hasCode then 1 else 0)
      totalStatus := bumpEntryStatus acc.totalStatus statusFlags
      pendingInformalEntries
      leanDecls := acc.leanDecls + facts.leanDecls
      incompleteDecls := acc.incompleteDecls + facts.incompleteDecls
      incompleteDetails := incompleteDetails ++ acc.incompleteDetails
      missingLeanDecls := missingLeanDecls ++ acc.missingLeanDecls
      renderFailures := renderFailures ++ acc.renderFailures
      definitionIndex
      theoremLikeIndex
      axiomIndex
    }
    acc.bumpNodeKindStatus node.kind statusFlags
    |>.bumpAxiomStatus statusFlags

private def collectTheoremLikeByParent (ctx : SummaryBuildContext) : List ParentTheoremGroup :=
  let grouped := ctx.entries.foldl (init := ({} : NameMap (List IndexItem))) fun acc node =>
    if node.kind.isTheoremLike then
      let leanObjects := node.summaryFacts.leanObjects.toList
      match node.parent with
      | some parent =>
        let item : IndexItem := mkIndexItem node.label node.kind leanObjects
        addParentTheoremLikeItem acc parent item
      | none => acc
    else
      acc
  grouped.toArray.toList.foldr (init := []) fun (parent, items) acc =>
    if (ctx.parentChildren.getD parent #[]).size <= 1 then
      acc
    else
      let header := ctx.groupHeaders.getD parent parent.toString
      { parent, header, entries := items.reverse } :: acc

private def collectActionableItems (ctx : SummaryBuildContext) : List PriorityItem :=
  let items := ctx.entries.foldl (init := #[]) fun acc node =>
    match ctx.actionableItem? node with
    | none => acc
    | some item => acc.push item
  (sortPriorityItems items).toList

private def usageItem? (ctx : SummaryBuildContext) (node : RenderNode) : Option UsageItem :=
  let usage := ctx.usageMap.getD node.label {}
  if usage.directUses == 0 then
    none
  else
    some {
      label := node.label
      kind := toString node.kind
      statementUses := usage.statementUses
      proofUses := usage.proofUses
      directUses := usage.directUses
      downstreamUses := ctx.downstreamUses node.label
      leanObjects := node.summaryFacts.leanObjects.toList
    }

private def collectUsageItems (ctx : SummaryBuildContext) : List UsageItem :=
  let items := ctx.entries.foldl (init := #[]) fun acc node =>
    match usageItem? ctx node with
    | none => acc
    | some item => acc.push item
  (sortUsageItems items).toList

private structure GroupHealthCounts where
  totalEntries : Nat := 0
  closedEntries : Nat := 0
  localOnlyEntries : Nat := 0
  readyEntries : Nat := 0
  blockedEntries : Nat := 0
  incompleteLeanEntries : Nat := 0
  unlockScore : Nat := 0

private def GroupHealthCounts.addEntry (counts : GroupHealthCounts)
    (ctx : SummaryBuildContext) (child : Name) : GroupHealthCounts :=
  let assessment := ctx.assessmentFor child
  let statusFlags := entryStatusFlags assessment
  let readyNow := (ctx.actionableStages.get? child).isSome
  let blockedNow := assessment.hasNative && !statusFlags.completed &&
    !statusFlags.completedDepsNo && !readyNow
  let incompleteLeanNow := assessment.hasNative &&
    !assessment.isLocallyComplete
  {
    totalEntries := counts.totalEntries + 1
    closedEntries := counts.closedEntries + (if statusFlags.completed then 1 else 0)
    localOnlyEntries := counts.localOnlyEntries + (if statusFlags.completedDepsNo then 1 else 0)
    readyEntries := counts.readyEntries + (if readyNow then 1 else 0)
    blockedEntries := counts.blockedEntries + (if blockedNow then 1 else 0)
    incompleteLeanEntries := counts.incompleteLeanEntries + (if incompleteLeanNow then 1 else 0)
    unlockScore := counts.unlockScore + ctx.downstreamUses child
  }

private def collectGroupHealth (ctx : SummaryBuildContext) : List GroupHealthItem :=
  let items := ctx.parentChildren.toArray.foldl (init := #[]) fun acc (parent, children) =>
    if children.size <= 1 then
      acc
    else
      let childEntries := ctx.childEntries children
      let counts := childEntries.foldl (init := ({} : GroupHealthCounts)) fun counts node =>
        counts.addEntry ctx node.label
      let nextPriority? :=
        let candidates := childEntries.foldl (init := #[]) fun acc node =>
          match ctx.actionableItem? node with
          | none => acc
          | some item => acc.push item
        let sorted := sortPriorityItems candidates
        if h : 0 < sorted.size then
          some sorted[0]
        else
          none
      acc.push {
        parent
        header := ctx.groupHeaders.getD parent parent.toString
        totalEntries := counts.totalEntries
        closedEntries := counts.closedEntries
        localOnlyEntries := counts.localOnlyEntries
        readyEntries := counts.readyEntries
        blockedEntries := counts.blockedEntries
        incompleteLeanEntries := counts.incompleteLeanEntries
        unlockScore := counts.unlockScore
        nextPriority?
      }
  (sortGroupHealthItems items).toList

private def collectCoverageSplit (ctx : SummaryBuildContext) : CoverageSplit :=
  ctx.entries.foldl (init := ({} : CoverageSplit)) fun acc node =>
    let assessment := node.assessment.getD {}
    if !assessment.hasNative then
      acc
    else if assessment.isComplete then
      { acc with requirementsComplete := acc.requirementsComplete + 1 }
    else if assessment.isLocallyComplete then
      { acc with nativeCompleteRequirementsPending := acc.nativeCompleteRequirementsPending + 1 }
    else if (ctx.actionableStages.get? node.label).isSome then
      { acc with readyToFormalize := acc.readyToFormalize + 1 }
    else
      { acc with blockedOrIncomplete := acc.blockedOrIncomplete + 1 }

private def collectDependencyLoadItems (ctx : SummaryBuildContext) : List DependencyLoadItem :=
  let items := ctx.entries.foldl (init := #[]) fun acc node =>
    let statementDeps := node.statementUses
    let proofDeps := node.proofUses
    let totalDeps := (Relation.byTarget statementDeps proofDeps).size
    if totalDeps == 0 then
      acc
    else
      let usage := ctx.usageMap.getD node.label {}
      acc.push {
        label := node.label
        kind := toString node.kind
        statementDeps := statementDeps.size
        proofDeps := proofDeps.size
        totalDeps
        directUses := usage.directUses
        downstreamUses := ctx.downstreamUses node.label
        leanObjects := node.summaryFacts.leanObjects.toList
      }
  (sortDependencyLoadItems items).toList

private def collectIndexItems (ctx : SummaryBuildContext) (keep : RenderNode → Bool) :
    List IndexItem :=
  ctx.entries.foldl (init := []) fun acc node =>
    if keep node then
      mkIndexItem node.label node.kind node.summaryFacts.leanObjects.toList :: acc
    else
      acc
  |>.reverse

private structure ProofDebtCounts where
  affectedEntries : Nat := 0
  incompleteDecls : Nat := 0
  missingDecls : Nat := 0

private def ProofDebtCounts.addNode (counts : ProofDebtCounts)
    (facts : NodeSummaryFacts) : ProofDebtCounts :=
  let incompleteDeclCount := facts.incompleteDecls
  let missingDeclCount := facts.missingLeanDecls.size
  let hasDebt := incompleteDeclCount > 0 || missingDeclCount > 0
  {
    affectedEntries := counts.affectedEntries + (if hasDebt then 1 else 0)
    incompleteDecls := counts.incompleteDecls + incompleteDeclCount
    missingDecls := counts.missingDecls + missingDeclCount
  }

private def ProofDebtCounts.totalDebt (counts : ProofDebtCounts) : Nat :=
  counts.incompleteDecls + counts.missingDecls

private def collectProofDebtHotspots (ctx : SummaryBuildContext) : List DebtHotspotItem :=
  let items := ctx.parentChildren.toArray.foldl (init := #[]) fun acc (parent, children) =>
    let counts :=
      children.foldl (init := ({} : ProofDebtCounts)) fun counts child =>
        counts.addNode (ctx.summaryFactsFor child)
    let totalDebt := counts.totalDebt
    if totalDebt == 0 then
      acc
    else
      acc.push {
        parent
        header := ctx.groupHeaders.getD parent parent.toString
        affectedEntries := counts.affectedEntries
        incompleteDecls := counts.incompleteDecls
        missingDecls := counts.missingDecls
        totalDebt
      }
  (sortDebtHotspotItems items).toList

private def collectOwnerRollups (ctx : SummaryBuildContext) : List OwnerRollupItem :=
  let rollups := ctx.entries.foldl (init := ({} : NameMap OwnerRollupItem)) fun acc node =>
    match node.owner with
    | none => acc
    | some owner =>
      let actionableItem? := ctx.actionableItem? node
      let actionable := actionableItem?.isSome
      let quickWin := actionableItem?.map priorityItemIsQuickWin |>.getD false
      let linkedPr := node.prUrl.isSome
      let displayName := (ownerDisplayName node).getD owner.toString
      let cur := acc.getD owner { owner, displayName }
      acc.insert owner {
        cur with
          totalEntries := cur.totalEntries + 1
          actionableEntries := cur.actionableEntries + (if actionable then 1 else 0)
          quickWins := cur.quickWins + (if quickWin then 1 else 0)
          linkedPrs := cur.linkedPrs + (if linkedPr then 1 else 0)
      }
  (sortOwnerRollupItems (rollups.toArray.map fun pair => pair.2)).toList

private def collectTagRollups (ctx : SummaryBuildContext) : List TagRollupItem :=
  let rollups := ctx.entries.foldl (init := ({} : Std.HashMap String TagRollupItem)) fun acc node =>
    let actionableItem? := ctx.actionableItem? node
    let actionable := actionableItem?.isSome
    let quickWin := actionableItem?.map priorityItemIsQuickWin |>.getD false
    let linkedPr := node.prUrl.isSome
    node.tags.foldl (init := acc) fun acc tag =>
      let cur := acc.getD tag { tag }
      acc.insert tag {
        cur with
          totalEntries := cur.totalEntries + 1
          actionableEntries := cur.actionableEntries + (if actionable then 1 else 0)
          quickWins := cur.quickWins + (if quickWin then 1 else 0)
          linkedPrs := cur.linkedPrs + (if linkedPr then 1 else 0)
      }
  (sortTagRollupItems (rollups.toArray.map fun pair => pair.2)).toList

/-- Derive a `Summary` purely from captured `RenderNode`s, frontier actionable stages,
group titles, and optional completion progress. -/
def buildSummaryFromNodes (nodes : Array RenderNode)
    (actionableStages : NameMap String := {})
    (groups : Array (Name × String) := #[])
    (completion : Option Realizations.Assessment.Completion.Progress := none)
    (showDebugDiagnostics : Bool := false) : Summary :=
  let ctx := mkSummaryBuildContext nodes actionableStages groups
  let summary := collectSummaryOverview ctx
  let actionableItems := collectActionableItems ctx
  let actionablePriorities := actionableItems.filter (·.downstreamUses > 0)
  {
    summary with
      completion
      showDebugDiagnostics
      theoremLikeByParent := collectTheoremLikeByParent ctx
      actionablePriorities
      mostUsed := collectUsageItems ctx
      groupHealth := collectGroupHealth ctx
      coverageSplit := collectCoverageSplit ctx
      heaviestPrerequisites := collectDependencyLoadItems ctx
      noPrerequisites := collectIndexItems ctx fun node =>
        node.statementUses.isEmpty && node.proofUses.isEmpty
      noDependents := collectIndexItems ctx fun node =>
        (ctx.usageMap.getD node.label {}).directUses == 0
      proofDebtHotspots := collectProofDebtHotspots ctx
      quickWins := actionableItems.filter priorityItemIsQuickWin
      ownerRollups := collectOwnerRollups ctx
      tagRollups := collectTagRollups ctx
  }

/-- Lazily derive a `Summary` from completed or initialized `TraverseState` stores
(`TraversalIndex.Nodes`, `frontier`, `groups`, and optional `completion`). -/
def buildSummaryFromState (state : Verso.Genre.Manual.TraverseState)
    (showDebugDiagnostics : Bool := false) : Except String Summary := do
  let frontier : Frontier.Snapshot ← TraversalIndex.RenderOverviews.required state `frontier
  let groups : Array (Name × String) ← TraversalIndex.RenderOverviews.required state `groups
  let completion : Option Realizations.Assessment.Completion.Progress ←
    if (state.getDomainObject? TraversalIndex.RenderOverviews.spec.name "completion").isNone then
      pure none
    else
      TraversalIndex.RenderOverviews.required state `completion
  let mut nodes : Array RenderNode := #[]
  for decoded in TraversalIndex.Nodes.allEntries state do
    match decoded with
    | .error err => throw s!"Malformed rendering node '{err.canonicalName}': {err.message}"
    | .ok stored => nodes := nodes.push stored.data
  return buildSummaryFromNodes nodes frontier.actionableStageMap groups completion showDebugDiagnostics

def buildSummaryOfState (state : Environment.State) (snapshot : Realizations.Assessment.Snapshot)
    (showDebugDiagnostics : Bool := false)
    (assessmentFor : Name → Validation.NodeAssessment := snapshot.assessmentFor)
    (actionableStages : NameMap String := snapshot.actionableStageMap)
    (completion : Realizations.Assessment.Completion.Progress := snapshot.completionIndex.progress) : Summary :=
  let nativeChecks : Std.HashMap Realizations.ObjectKey Validation.NativeLean.CheckedDeclaration :=
    snapshot.nativeChecks.foldl (fun checks checked => checks.insert checked.declaration checked) {}
  let factAssociations := TraversalIndex.Nodes.factRecordsByLabel state
  let nodes : Array RenderNode := snapshot.registry.nodes.map fun node =>
    let inv := (state.inventory.get? node.label).getD {}
    let summaryFacts := TraversalIndex.Nodes.summaryFactsFor snapshot nativeChecks
      (factAssociations[node.label]?.getD #[]) node.label inv
    {
      label := node.label
      kind := node.kind
      parent := node.parent
      statementUses := snapshot.defaultGraphUses node.label `statement
      proofUses := snapshot.defaultGraphUses node.label `proof
      owner := node.owner
      ownerDisplayName := node.owner.bind (fun o => (state.authors.get? o).map (·.displayName))
      tags := node.tags
      effort := node.effort
      priority := node.priority
      prUrl := node.prUrl
      issueUrl := node.issueUrl
      assessment := some (assessmentFor node.label)
      summaryFacts
    }
  buildSummaryFromNodes nodes actionableStages state.groups.toArray (some completion) showDebugDiagnostics

def buildSummary (snapshot : Realizations.Assessment.Snapshot)
    (assessmentFor : Name → Validation.NodeAssessment := snapshot.assessmentFor)
    (actionableStages : NameMap String := snapshot.actionableStageMap)
    (completion : Realizations.Assessment.Completion.Progress := snapshot.completionIndex.progress) : CoreM Summary := do
  reportImportedConflicts
  let showDebugDiagnostics :=
    (← getOptions).get
      verso.blueprint.summary.debugDiagnostics.name
      verso.blueprint.summary.debugDiagnostics.defValue
  let env ← getEnv
  let state := informalExt.getState env
  return buildSummaryOfState state snapshot showDebugDiagnostics
    (assessmentFor := assessmentFor) (actionableStages := actionableStages) (completion := completion)

end Informal.Commands

namespace Informal

/-- Pure summary projection derived from this model's captured nodes, frontier actions,
groups, and completion counts. -/
def RenderModel.toSummary (model : RenderModel) (showDebugDiagnostics : Bool := false) :
    Commands.Summary :=
  Commands.buildSummaryFromNodes model.nodes model.frontier.actionableStageMap
    model.groups model.completion showDebugDiagnostics

end Informal
