/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean

public section

/-!
Pure wire types for `{blueprint_tag_counts}` and `{blueprint_tag_count}`.

Only author-selected display options are serialized at elaboration time;
rendering and live count computation live in `Commands.TagCounts.Render`.
-/

namespace Informal.Commands

open Lean

/-- Metric selected by an inline `{blueprint_tag_count}` role. -/
inductive TagCountMetric where
  | openCount
  | complete
  | total
  | ready
deriving Inhabited, Repr, BEq, DecidableEq

def TagCountMetric.wireName : TagCountMetric → String
  | .openCount => "open"
  | .complete => "complete"
  | .total => "total"
  | .ready => "ready"

def TagCountMetric.parse? (raw : String) : Option TagCountMetric :=
  match raw.trimAscii.toString.toLower with
  | "open" => some .openCount
  | "complete" => some .complete
  | "total" => some .total
  | "ready" => some .ready
  | _ => none

instance : ToJson TagCountMetric where
  toJson m := Json.str m.wireName

instance : FromJson TagCountMetric where
  fromJson? json := do
    let raw ← json.getStr?
    match TagCountMetric.parse? raw with
    | some m => pure m
    | none => throw s!"unknown TagCountMetric '{raw}'; expected one of open, complete, total, ready"

/-- Author-configured options for `{blueprint_tag_counts}`. Stores no counts. -/
structure TagCountsBlockData where
  tags : Array String := #[]
  excludeTags : Array String := #[]
  title : Option String := none
  showOpen : Bool := false
deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Author-configured options for `{blueprint_tag_count}`. Stores no counts. -/
structure TagCountInlineData where
  tag : String
  metric : TagCountMetric := .openCount
  excludeTags : Array String := #[]
deriving Inhabited, Repr, BEq, FromJson, ToJson

end Informal.Commands
