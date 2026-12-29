/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoBlueprintRuntime.CodeGroup
public import VersoBlueprintRuntime.InlinePreview
public import VersoBlueprintVir.PageUi.Dom
meta import Vir.Compiler.Interface.JsonSafeDecoder

public section

namespace VersoBlueprint.Vir.Manifest

open Lean.Vir
open scoped Lean.Vir.Js
open VersoBlueprint.Vir.PageUi
open Informal.HoverRender (InlinePreviewTarget)
open Informal.PreviewManifest (EntryKind)

deriving instance Lean.Vir.Js.FromJsonSafe for EntryKind

def readEntryKind? (entry : Js.Any) : RuntimeM (Option EntryKind) := do
  let some raw ← jsFieldOpt entry "targetKind" | return none
  return (← Js.decode? (α := EntryKind) raw).toOption

/-- Search the generated arrays in place. Compare Lean strings as at generation:
JavaScript's UTF-16 order differs for supplementary characters. -/
def entry? (rows : Js.Array Js.Any) (key : String) : RuntimeM (Option Js.Any) := do
  let mut lo := 0
  let mut hi := (← rows.length).toUInt64.toNat
  for _ in [:hi] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    let row ← rows.get mid.toFloat
    match compare (← jsStringField row "key") key with
    | .eq => return some row
    | .lt => lo := mid + 1
    | .gt => hi := mid
  return none

def fragment? (rows : Js.Array Js.Any) (key : String) : RuntimeM (Option String) := do
  let some row ← entry? rows key | return none
  let html ← jsStringField row "html"
  return if Informal.BrowserString.isBlank html then none else some html

/-- Compiled references and manifest labels both use the canonical `Name`
spelling. Index only the defaults selected by the generator. Define own data
properties so labels such as `__proto__` work like every other name. -/
private def indexDefaults (rows : Js.Array Js.Any) : RuntimeM Js.Object := do
  let index ← Js.Object.empty
  let labelKey ← jsStr "label"
  for i in [:(← rows.length).toUInt64.toNat] do
    let entry ← rows.get i.toFloat
    unless ← jsBoolField entry "defaultPreview" do continue
    let some label ← Js.cast? (target := Js.String) (← Js.Object.get entry labelKey) | continue
    (Js.Object.Key.ofJs label).set index entry
  return index

/-- Only declaration docstrings arrive before the site has selected its
defaults. Resolve those labels when Cast renders them, sharing the index
across portals. Direct-key previews never build it. -/
def docstringTargets (scope : DomScope) :
    Browser.DomM (Js.Array Js.Any → String → RuntimeM (Option InlinePreviewTarget)) := do
  let cache ← RuntimeRef.new (none : Option Js.Object)
  scope.addDisposer (cache.set none)
  return fun rows label => do
    let index ← match ← cache.get with
      | some index => pure index
      | none => do
        let index ← indexDefaults rows
        cache.set (some index)
        pure index
    let name ← jsStr label
    unless ← Js.Object.hasOwn index name do return none
    let entry ← Js.Object.get index name
    let title ← jsStringField entry "title"
    let display ← jsStringField entry "authoredLabel"
    let key ← jsStringField entry "key"
    return some { InlinePreviewTarget.manifestBacked key (if title.isEmpty then display else title) with
      headerLabel? := some display
      headerHref? := ← jsStringField? entry "href" }

end VersoBlueprint.Vir.Manifest
