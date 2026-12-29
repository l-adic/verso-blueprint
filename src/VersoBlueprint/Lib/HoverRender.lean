/- 
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import Verso
public import VersoManual
public import VersoBlueprint.Lib.HtmlId
public import VersoBlueprintRuntime.InlinePreview
public import VersoBlueprintRuntime.PreviewBody
public import VersoBlueprint.TraversalIndex

public section

namespace Informal.HoverRender

open Lean

/--
Preview visibility behavior:
- `hover`: transient panel, auto-hide on leave/focusout, no close control.
- `pinned`: persistent panel, explicit close control.
-/
inductive PreviewMode where
  | hover
  | pinned
deriving Inhabited, Repr, BEq, ToJson, FromJson, Quote

def PreviewMode.dataValue : PreviewMode → String
  | .hover => "hover"
  | .pinned => "pinned"

/--
Preview placement behavior:
- `anchored`: positioned relative to the active trigger.
- `docked`: pinned to a stable panel location.
-/
inductive PreviewPlacement where
  | anchored
  | docked
deriving Inhabited, Repr, BEq, ToJson, FromJson, Quote

def PreviewPlacement.dataValue : PreviewPlacement → String
  | .anchored => "anchored"
  | .docked => "docked"

def previewKey (s : String) : String :=
  Informal.HtmlId.key s

def previewId (idPrefix value : String) : String :=
  Informal.HtmlId.prefixed idPrefix value

def inlinePreviewRenderProperty : Name := Name.mkSimple "Informal.inlinePreview.rendering"

def inlinePreviewMarkerBlock : Verso.Genre.Manual.Block := {
  name := Name.mkSimple "Informal.inlinePreview.marker"
  properties := ({} : Verso.NameMap String).insert inlinePreviewRenderProperty "1"
    (by unfold inlinePreviewRenderProperty; grind)
}

def inInlinePreviewRender [Monad m] :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Bool := do
  let ctxt ← Verso.Doc.Html.HtmlT.context
  pure <| match ctxt.propertyValue inlinePreviewRenderProperty with
    | some "1" => true
    | _ => false

def withInlinePreviewRenderContext {m α}
    (act : Verso.Doc.Html.HtmlT Verso.Genre.Manual m α) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m α :=
  withReader
    (fun ctx =>
      let tctx := ctx.traverseContext
      { ctx with
        traverseContext := {
          tctx with
          blockContext := tctx.blockContext.push (.other inlinePreviewMarkerBlock)
        }
      })
    act

/-- A local preview is one trigger with one sibling template containing a single
element. The page clones it on demand, so a key, a selector and a separate store
would all repeat the same association. -/
def templatePreviewRoot
    (rootClass triggerClass activeTriggerClass previewTitle panelClass : String)
    (trigger body : Verso.Output.Html)
    (focusable : Bool := false)
    (ariaLabel? : Option String := none)
    (eyebrow : String := "")
    (closeLabel : String := "Close preview")
    (extraTriggerAttrs : Array (String × String) := #[]) : Verso.Output.Html :=
  let triggerAttrs := Id.run do
    let mut attrs := #[
      ("class", s!"{triggerClass} {activeTriggerClass}"),
      ("data-bp-template-preview", panelClass),
      ("data-bp-preview-close-label", closeLabel),
      ("data-bp-preview-title", previewTitle)
    ]
    if !eyebrow.isEmpty then attrs := attrs.push ("data-bp-preview-eyebrow", eyebrow)
    if focusable then
      attrs := attrs.push ("tabindex", "0")
      attrs := attrs.push ("role", "button")
    if let some ariaLabel := ariaLabel? then
      attrs := attrs.push ("aria-label", ariaLabel)
    pure (attrs ++ extraTriggerAttrs)
  html%{
    <span class={rootClass}>
      <span {...triggerAttrs}>
        {trigger}
      </span>
      <template>
        {body}
      </template>
    </span>
  }

/-- Render an inline trigger whose manifest entry supplies the preview body. -/
def inlinePreviewTargetNode
    (node : Verso.Output.Html) (target : InlinePreviewTarget) : Verso.Output.Html :=
  .element "span" target.attrs node

/-- Render a resolved reference in native Manual HTML and in generated fragments. -/
def referenceHtml (reference : VersoBlueprint.PreviewBody.ResolvedReference)
    (children : Array Verso.Output.Html) : Verso.Output.Html :=
  reference.render (m := Id) (fun tag attrs nodes => .element tag attrs (.seq nodes)) children

end Informal.HoverRender
