/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

import VersoBlueprint
import VersoBlueprint.Vbp
import VersoBlueprintTests.Blueprint.Support

open Lean Verso Verso.Genre Manual Informal
open Verso.VersoBlueprintTests.Blueprint.Support

namespace Verso.VersoBlueprintTests.BlueprintTagCounts

set_option doc.verso true
set_option verso.blueprint.project "tagCountsProbe"

theorem completeHelper : True := True.intro

theorem openStub : True := by sorry

theorem refutedStub : False := by sorry

#docs (Manual) overviewDoc "Live Tag Counts Overview" :=
:::::::
:::theorem "tc.complete" (tags := "count-steps, shared") (lean := "completeHelper") (policyOptOuts := "[{\"kind\":\"formalization\"}]")
A completed theorem with a checked Lean proof.
:::

:::theorem "tc.openNative" (tags := "count-steps, shared") (lean := "openStub") (policyOptOuts := "[{\"kind\":\"formalization\"}]")
An open theorem with a sorry stub.
:::

:::theorem "tc.refuted" (tags := "count-steps, refuted") (lean := "refutedStub") (policyOptOuts := "[{\"kind\":\"formalization\"}]")
An isolated refuted test fixture excluded from active counts.
:::

:::theorem "tc.openProse" (tags := "count-steps, count-passes")
A ready prose-only obligation with no unfinished prerequisites.
:::

:::theorem "tc.blockedProse" (tags := "count-passes, count_1&<2>")
A blocked prose-only obligation that depends on {uses "tc.openProse"}[].
:::

{blueprint_tag_counts (tags := "count-passes, count-steps, count-empty, count_1&<2>") (exclude_tags := "refuted") (title := "Strategy progress") (show_open := true)}

{blueprint_tag_counts (exclude_tags := "refuted")}

Open steps: {blueprint_tag_count "count-steps" (exclude_tags := "refuted")}[] / {blueprint_tag_count "count-steps" (metric := total) (exclude_tags := "refuted")}[] (complete: {blueprint_tag_count "count-steps" (metric := "complete") (exclude_tags := "refuted")}[], ready: {blueprint_tag_count "count-steps" (metric := ready) (exclude_tags := "refuted")}[]).
:::::::

/--
error: blueprint_tag_count expects an empty body `[]`; select the metric with `(metric := "open" | "complete" | "total" | "ready")`
-/
#guard_msgs in
#docs (Manual) badNonEmptyBody "Bad non-empty role body" :=
:::::::
Count: {blueprint_tag_count "count-steps"}[text]
:::::::

/--
error: blueprint_tag_count requires a non-empty tag name
-/
#guard_msgs in
#docs (Manual) badEmptyTag "Bad empty tag" :=
:::::::
Count: {blueprint_tag_count "   "}[]
:::::::

/--
error: Expected one of "open", "complete", "total", "ready"
-/
#guard_msgs in
#docs (Manual) badMetric "Bad metric" :=
:::::::
Count: {blueprint_tag_count "count-steps" (metric := "bogus")}[]
:::::::

private def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw <| IO.userError message

private def jsonField? (json : Json) (field : String) : Option Json :=
  (json.getObjVal? field).toOption

private def jsonNatField? (json : Json) (field : String) : Option Nat :=
  (json.getObjValAs? Nat field).toOption

private def jsonArrayField? (json : Json) (field : String) : Option (Array Json) :=
  match jsonField? json field with
  | some (.arr values) => some values
  | _ => none

run_cmd Lean.Elab.Command.liftTermElabM do
  let impls := extension_impls%
  let model ← captureDefaultFormalizationModel
  let unassessed ← unassessedRenderModel
  liftM (m := IO) do
    -- 1. Render HTML and TeX from the captured RenderModel.
    let (blocks, st) ← traverseManualDocBlocksAndState impls overviewDoc (model := model)
    let (html, _) ← renderManualDocHtmlStringAndState impls overviewDoc (model := model)
    let tex ← renderManualBlocksTeXWithState impls blocks st

    -- Verify author-specified order and zero-count tag preservation.
    ensure (hasSubstr html "Strategy progress")
      s!"Expected custom title in tag counts HTML: {html}"
    ensure (appearsBefore html "data-bp-tag=\"count-passes\"" "data-bp-tag=\"count-steps\"" &&
        appearsBefore html "data-bp-tag=\"count-steps\"" "data-bp-tag=\"count-empty\"")
      s!"Expected author-specified tag order (count-passes, count-steps, count-empty): {html}"

    -- Verify live counts directly via resolveTagCounts and rendered HTML.
    let rows ← IO.ofExcept <|
      Informal.Commands.resolveTagCounts st #["count-passes", "count-steps", "count-empty"] #["refuted"]
    let some passesRow := rows.find? (·.tag == "count-passes")
      | throw <| IO.userError "Missing count-passes row"
    let some stepsRow := rows.find? (·.tag == "count-steps")
      | throw <| IO.userError "Missing count-steps row"
    let some emptyRow := rows.find? (·.tag == "count-empty")
      | throw <| IO.userError "Missing count-empty row"
    ensure (stepsRow.total == 3 && stepsRow.complete == 1 && stepsRow.openCount == 2 &&
        stepsRow.ready == 2 && stepsRow.readyNative == 1 && stepsRow.readyProse == 1 &&
        stepsRow.openLabels == #[Name.mkSimple "tc.openNative", Name.mkSimple "tc.openProse"])
      s!"Unexpected count-steps row: {repr stepsRow}"
    ensure (passesRow.total == 2 && passesRow.complete == 0 && passesRow.openCount == 2 &&
        passesRow.ready == 1 && passesRow.readyNative == 0 && passesRow.readyProse == 1 &&
        passesRow.openLabels == #[Name.mkSimple "tc.blockedProse", Name.mkSimple "tc.openProse"])
      s!"Unexpected count-passes row: {repr passesRow}"
    ensure (emptyRow.total == 0 && emptyRow.complete == 0 && emptyRow.openCount == 0 &&
        emptyRow.ready == 0 && emptyRow.openLabels.isEmpty)
      s!"Unexpected count-empty row: {repr emptyRow}"

    -- Verify `show_open := true` renders live links to open nodes and omits completed/refuted nodes.
    ensure (hasSubstr html "Open entries" &&
        hasSubstr html "<code>tc.openNative</code>" &&
        hasSubstr html "<code>tc.openProse</code>" &&
        hasSubstr html "<code>tc.blockedProse</code>")
      s!"Expected open-entry links in show_open table: {html}"

    -- Verify omitted-tags block lists all non-excluded tags in alphabetical order and drops `refuted`.
    let allRows ← IO.ofExcept <| Informal.Commands.resolveTagCounts st #[] #["refuted"]
    ensure (allRows.map (·.tag) == #["count-passes", "count-steps", "count_1&<2>", "shared"])
      s!"Unexpected default sorted tags: {repr (allRows.map (·.tag))}"

    -- Verify special characters in tag names are properly escaped in HTML and TeX.
    ensure (hasSubstr html "<code>count_1&amp;&lt;2&gt;</code>" &&
        !hasSubstr html "<code>count_1&<2></code>")
      s!"Expected HTML-escaped special-char tag: {html}"
    ensure (hasSubstr tex "\\texttt{count\\_1\\&<2>}" || hasSubstr tex "count\\_1\\&")
      s!"Expected TeX-escaped special-char tag: {tex}"

    -- Verify inline `{blueprint_tag_count}` metrics in HTML and TeX.
    ensure (hasSubstr html "data-bp-tag=\"count-steps\" data-bp-metric=\"open\">2</span>" &&
        hasSubstr html "data-bp-tag=\"count-steps\" data-bp-metric=\"total\">3</span>" &&
        hasSubstr html "data-bp-tag=\"count-steps\" data-bp-metric=\"complete\">1</span>" &&
        hasSubstr html "data-bp-tag=\"count-steps\" data-bp-metric=\"ready\">2</span>")
      s!"Inline blueprint_tag_count HTML mismatch: {html}"
    ensure (hasSubstr tex "\\begin{tabular}{lrrrrl}" &&
        hasSubstr tex "Open steps: 2 / 3 (complete: 1, ready: 2).")
      s!"TeX output mismatch: {tex}"

    -- Verify extra CSS for tag counts is attached via summaryAssetBundle.
    ensure (hasExtraCss st ".bp_tag_counts_table")
      "Expected summaryAssetBundle CSS containing .bp_tag_counts_table"

    -- 2. Verify exact agreement with `vbp query stats` and `vbp query work-queue --include-prose`.
    let files ← buildManualPreviewDataFiles impls overviewDoc (model := model)
    let index := files.manifest.index
    let runVbp (args : List String) : IO Json := do
      let plan? ← IO.ofExcept (VersoBlueprint.Vbp.parseQueryPlan args)
      let some plan := plan? | throw <| IO.userError s!"Expected query plan for {args}"
      match ← plan.run index with
      | .ok json => pure json
      | .error missing => throw <| IO.userError s!"Missing label: {missing.label}"
    let statsJson ← runVbp ["stats"]
    let some byTag := jsonField? statsJson "byTag" | throw <| IO.userError "stats missing byTag"
    let some incompleteByTag := jsonField? statsJson "incompleteByTag"
      | throw <| IO.userError "stats missing incompleteByTag"
    -- Including `refuted`, `count-steps` has 4 total and 3 incomplete.
    ensure (jsonNatField? byTag "count-steps" == some 4 &&
        jsonNatField? incompleteByTag "count-steps" == some 3 &&
        jsonNatField? byTag "count-passes" == some 2 &&
        jsonNatField? incompleteByTag "count-passes" == some 2)
      s!"CLI stats disagreed with rendered nodes: {statsJson.compress}"
    let stepsQueue ← runVbp ["work-queue", "--include-prose", "--tag", "count-steps", "--exclude-tag", "refuted"]
    let passesQueue ← runVbp ["work-queue", "--include-prose", "--tag", "count-passes", "--exclude-tag", "refuted"]
    ensure ((jsonArrayField? stepsQueue "entries").map (·.size) == some stepsRow.ready &&
        (jsonArrayField? passesQueue "entries").map (·.size) == some passesRow.ready)
      s!"CLI work-queue --include-prose disagreed with directive ready counts: {stepsQueue.compress} / {passesQueue.compress}"

    -- 3. Dynamic update check: mutating RenderModel without re-elaborating updates the rendered HTML.
    let updatedModel : Informal.RenderModel := {
      model with
      nodes := model.nodes.map fun node =>
        if node.label == Name.mkSimple "tc.openNative" then
          { node with completion := some { satisfied := 1, total := 1 } }
        else
          node
    }
    let updatedHtml ← renderManualDocHtmlString impls overviewDoc (model := updatedModel)
    ensure (hasSubstr updatedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"open\">1</span>" &&
        hasSubstr updatedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"complete\">2</span>" &&
        hasSubstr updatedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"total\">3</span>")
      s!"Updated RenderModel did not refresh live counts: {updatedHtml}"

    -- 4. Uncaptured model reports `uncaptured` for open, complete, AND ready (never silently `0`).
    let uncapturedHtml ← renderManualDocHtmlString impls overviewDoc (model := unassessed)
    ensure (hasSubstr uncapturedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"open\">uncaptured</span>" &&
        hasSubstr uncapturedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"complete\">uncaptured</span>" &&
        hasSubstr uncapturedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"ready\">uncaptured</span>" &&
        hasSubstr uncapturedHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"total\">3</span>")
      s!"Uncaptured RenderModel should report uncaptured for open/complete/ready: {uncapturedHtml}"

    -- 5. Partially uncaptured model reports `N (+M uncaptured)` for open, complete, and ready.
    let partialModel : Informal.RenderModel := {
      model with
      nodes := model.nodes.map fun node =>
        if node.label == Name.mkSimple "tc.openNative" then
          { node with completion := none, assessment := none }
        else
          node
    }
    let partialHtml ← renderManualDocHtmlString impls overviewDoc (model := partialModel)
    ensure (hasSubstr partialHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"open\">1 (+1 uncaptured)</span>" &&
        hasSubstr partialHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"complete\">1 (+1 uncaptured)</span>" &&
        hasSubstr partialHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"ready\">1 (+1 uncaptured)</span>" &&
        hasSubstr partialHtml "data-bp-tag=\"count-steps\" data-bp-metric=\"total\">3</span>")
      s!"Partially uncaptured RenderModel mismatch: {partialHtml}"

end Verso.VersoBlueprintTests.BlueprintTagCounts
