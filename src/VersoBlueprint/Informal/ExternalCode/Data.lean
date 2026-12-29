/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import Verso
public import VersoManual
public import VersoBlueprint.DirectiveArgParsing
public import VersoBlueprint.ExternalRefSnapshot.Data
public import VersoBlueprint.Informal.Block.Common
public import VersoBlueprint.Informal.LeanCodeLink
public import VersoBlueprint.LeanNameParsing

public section

/-!
Parsing and rendering support for external Lean declarations attached to an
informal block.

Directive authors write names with `(lean := "...")`. This module turns those
names into stable external references during elaboration, then renders the
shared external-code panel and hover-preview rows during HTML generation.
-/

namespace Informal

/--
If enabled, unresolved or ambiguous external Lean names in `(lean := "...")` are treated as
errors instead of warnings.
-/
register_option verso.blueprint.externalCode.strictResolve : Bool := {
  defValue := false
  descr := "Treat unresolved or ambiguous `(lean := ...)` external references as errors"
}

namespace ExternalCode

open VersoBlueprint.DeclSnippet (DeclHeaderBadge DeclHeaderOrigin)

open Verso Doc Elab
open Lean Elab

/--
Parse and normalize `(lean := "a,b,c")` directive values into canonical external refs.

Returns `(refs, invalidEntries)` where invalid entries keep the original token plus parse error.
-/
def parseExternalCodeList (lean : Option String) :
    Array Data.ExternalRef × Array String :=
  match lean with
  | none => (#[], #[])
  | some s =>
    (DirectiveArgParsing.splitCommaSeparatedList s).foldl (init := (#[], #[])) fun (acc, invalid) ref =>
      match LeanNameParsing.parseE ref with
      | .ok name =>
        let extRef := Data.ExternalRef.ofName name .directiveLean
        (acc.push extRef, invalid)
      | .error err =>
        (acc, invalid.push s!"{ref} ({err})")

/-- Canonical snippet lookup `(exports, snippet)` keyed by declaration `Name`. -/
abbrev DeclSnippetLookup :=
  Name → Option (VersoBlueprint.DeclSnippet.DenseSubVersoExport × VersoBlueprint.DeclSnippet.ManualDeclSnippet)

/-- An explicit capture failure takes precedence over any available payload. -/
private def resolvePresentSnippet (lookup : Name → Option α) (decl : Data.ExternalRef) :
    Except ExternalDeclRenderError α := do
  if let some err := decl.renderError? then throw err
  let some snippet := lookup decl.canonical | throw (.moduleUnavailable decl.canonical)
  return snippet

/-- Headings and folded panels need the same failure decision as individual rows. -/
def withResolvedRenderError (hasSnippet : Name → Bool)
    (decl : Data.ExternalRef) : Data.ExternalRef :=
  if !decl.present then decl else
  match resolvePresentSnippet (fun name => guard (hasSnippet name)) decl with
  | .ok _ => decl
  | .error err => { decl with renderError? := some err }

/-- Compute the declaration header status badge for one external reference
occurrence (shared by live page/panel rendering and native grafts). -/
def headerBadgeForDecl (decl : Data.ExternalRef) : DeclHeaderBadge :=
  Data.declarationBadge decl.provedStatus decl.present

/-- Resolve an occurrence once, using a locator for the manifest or a decoded
snippet for static output. Missing names and failures need no rendering resources. -/
def resolveDeclRow (lookup : Name → Option α) (decl : Data.ExternalRef) (Inline : Type := Empty) :
    VersoBlueprint.DeclSnippet.DeclRow α Inline :=
  if !decl.present then .missing decl.written.toString else
  match resolvePresentSnippet lookup decl with
  | .error err => .renderError decl.written.toString err.message decl.sourceHref?
  | .ok snippet => .snippet snippet (some (headerBadgeForDecl decl)) (externalDeclHeaderSourceOfRef? decl)

private abbrev RenderSnippet (m : Type → Type) :=
  VersoBlueprint.DeclSnippet.DenseSubVersoExport → VersoBlueprint.DeclSnippet.ManualDeclSnippet →
    Option DeclHeaderBadge → Option DeclHeaderOrigin → m Output.Html

private def renderWithHovers [Monad m] [MonadStateOf (Verso.Code.Hover.State Output.Html) m] :
    RenderSnippet m :=
  fun exports snippet badge origin =>
    Informal.DeclSnippet.renderDeclSnippetHtmlWithHovers exports snippet badge origin

/-- All static destinations use the shared declaration list. The page can
supply permanent anchors and name links. The hover table stays in `m`. -/
private def renderExternalDeclList [Monad m] (lookupSnippet : DeclSnippetLookup)
    (renderSnippet : RenderSnippet m)
    (decls : Array Data.ExternalRef)
    (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String))
    (adoptedDocstring? : Option Name) : m Output.Html := do
  if decls.isEmpty then return .empty
  let rows ← decls.mapM fun decl => do
    let linkName (name : Output.Html) := match decl.href? getDeclHref with
      | none => name
      | some href =>
        LeanCodeLink.renderResolved decl.canonical name "" (some href)
          (previewTitle := s!"{decl.canonical}")
    (resolveDeclRow lookupSnippet decl).render htmlMarkup ""
      (fun (exports, snippet) => renderSnippet exports snippet)
      (fun impossible => nomatch impossible)
      (getDeclAnchorAttrs decl) linkName (adoptedDocstring? == some decl.canonical)
  VersoBlueprint.DeclSnippet.DeclRow.renderList htmlMarkup rows

/--
Render the canonical hover-preview body for external Lean code references.

Callers with a destination hover table use `renderPreviewHtmlWithHovers`.
This standalone variant embeds the hovers. `adoptedDocstring?` names a declaration
whose docstring the block shows as its statement.
-/
def renderPreviewHtml
    (externalDecls : Array Data.ExternalRef)
    (lookupSnippet : DeclSnippetLookup)
    (getDeclHref : Name → Option String := fun _ => none)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String) := fun _ => #[])
    (adoptedDocstring? : Option Name := none) : Output.Html :=
  Id.run <| renderExternalDeclList lookupSnippet
    (fun exports snippet badge origin =>
      pure <| DeclSnippet.renderDeclSnippetSelfContained exports snippet badge origin)
    externalDecls getDeclHref getDeclAnchorAttrs adoptedDocstring?

/--
Register highlighted-code hovers in the destination document's `hoverState`.
Grafts and Slides continue the same table across panels and rendered fragments.
Canonical entries retain the docstring. A facet that shows it as prose can
request a separate panel with the adoption note.
-/
def renderPreviewHtmlWithHovers
    (externalDecls : Array Data.ExternalRef)
    (hoverState : Verso.Code.Hover.State Output.Html)
    (lookupSnippet : DeclSnippetLookup)
    (getDeclHref : Name → Option String := fun _ => none)
    (adoptedDocstring? : Option Name := none) :
    Output.Html × Verso.Code.Hover.State Output.Html :=
  (renderExternalDeclList (m := StateM (Verso.Code.Hover.State Output.Html))
    lookupSnippet renderWithHovers externalDecls getDeclHref (fun _ => #[]) adoptedDocstring?).run hoverState

/--
Render an external-code panel into a real page `Html.State`.

This is the normal page-rendering path for `(lean := ...)` references. It renders
directly from canonical `DeclSnippet` payloads into Verso's page hover table, so
repeated external declaration docstrings are emitted once per page without any
intermediate hover-marker rewriting.
-/
def renderPanelWithPageHovers [Monad m] (panelHeader : CodePanelHeader)
    (summaryTitle : String) (indicator : Output.Html)
    (externalDecls : Array Data.ExternalRef)
    (lookupSnippet : DeclSnippetLookup)
    (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String) := fun _ => #[])
    (folded : Bool := false)
    (adoptedDocstring? : Option Name := none) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Output.Html := do
  if externalDecls.isEmpty then
    pure .empty
  else
    let body ← renderExternalDeclList lookupSnippet renderWithHovers
      externalDecls getDeclHref getDeclAnchorAttrs adoptedDocstring?
    pure <| mkCodePanel panelHeader summaryTitle indicator body (folded := folded)

end ExternalCode
end Informal
