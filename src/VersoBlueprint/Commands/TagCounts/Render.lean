/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import Verso
public import VersoManual
public import VersoBlueprint.Commands.Summary.Html
public import VersoBlueprint.Commands.TagCounts.Data
public import VersoBlueprint.Lib.ExtensionDecode
public import VersoBlueprint.Realizations.Completion
public import VersoBlueprint.TeX
public import VersoBlueprint.TraversalIndex

public section

/-!
Live tag-count projections and Verso Manual rendering extensions
(`Block.tagCounts` and `Inline.tagCount`).

Every count and node link is derived at render time from `TraversalIndex.Nodes`
and the captured `Frontier.Snapshot`.
-/

namespace Informal.Commands

open Lean
open Verso Doc Html Genre Manual

/-- Live per-tag counts derived from captured nodes and the frontier snapshot. -/
structure TagCountRow where
  tag : String
  total : Nat := 0
  complete : Nat := 0
  openCount : Nat := 0
  unassessed : Nat := 0
  uncaptured : Nat := 0
  readyNative : Nat := 0
  readyProse : Nat := 0
  openLabels : Array Name := #[]
deriving Inhabited, Repr, BEq

def TagCountRow.ready (row : TagCountRow) : Nat :=
  row.readyNative + row.readyProse

private def formatCapturedCount (count uncaptured total : Nat) : String :=
  if uncaptured == 0 then
    toString count
  else if uncaptured == total then
    "uncaptured"
  else
    s!"{count} (+{uncaptured} uncaptured)"

def TagCountRow.metricText (row : TagCountRow) : TagCountMetric → String
  | .openCount => formatCapturedCount row.openCount row.uncaptured row.total
  | .complete => formatCapturedCount row.complete row.uncaptured row.total
  | .total => toString row.total
  | .ready => formatCapturedCount row.ready row.uncaptured row.total

/--
Derive live per-tag counts directly from captured render nodes and the frontier
snapshot. Readiness shares `Frontier.Work.actionableStageMap` and
`Frontier.Work.readyLeanCreationTargets` with `vbp query work-queue --include-prose`,
and completion states share `Completion.Counts.state` with `vbp query stats`.
-/
def computeTagCounts
    (nodes : Array Informal.RenderNode)
    (frontier : Informal.Frontier.Snapshot)
    (requestedTags : Array String := #[])
    (excludeTags : Array String := #[]) : Array TagCountRow := Id.run do
  let stageMap := frontier.actionableStageMap
  let includedNodes : NameSet :=
    nodes.foldl (init := {}) fun acc node => acc.insert node.label
  let readyProseNodes : NameSet :=
    (frontier.readyLeanCreationTargets (fun label => includedNodes.contains label)).foldl
      (init := {}) fun acc target => acc.insert target.node
  let mut byTag : Std.HashMap String TagCountRow := {}
  for node in nodes do
    if excludeTags.any (fun excluded => node.tags.contains excluded) then
      continue
    let completionState := (node.completion.map (·.state)).getD "uncaptured"
    let isComplete := completionState == "complete"
    let isOpen := completionState == "incomplete"
    let isUnassessed := completionState == "unassessed"
    let isUncaptured := completionState == "uncaptured"
    let isNativeReady := node.assessment.isSome && (stageMap.get? node.label).isSome
    let isProseReady := !isNativeReady && readyProseNodes.contains node.label
    for tag in node.tags.toList.eraseDups do
      let cur := byTag.getD tag { tag }
      let next : TagCountRow := {
        cur with
        total := cur.total + 1
        complete := cur.complete + (if isComplete then 1 else 0)
        openCount := cur.openCount + (if isOpen then 1 else 0)
        unassessed := cur.unassessed + (if isUnassessed then 1 else 0)
        uncaptured := cur.uncaptured + (if isUncaptured then 1 else 0)
        readyNative := cur.readyNative + (if isNativeReady then 1 else 0)
        readyProse := cur.readyProse + (if isProseReady then 1 else 0)
        openLabels := if isOpen then cur.openLabels.push node.label else cur.openLabels
      }
      byTag := byTag.insert tag next
  let finalize (row : TagCountRow) : TagCountRow :=
    let sorted := row.openLabels.qsort fun a b =>
      Informal.Data.Label.publicString a < Informal.Data.Label.publicString b
    { row with openLabels := sorted }
  if !requestedTags.isEmpty then
    return requestedTags.toList.eraseDups.toArray.map fun tag =>
      finalize (byTag.getD tag { tag })
  else
    let tags := (byTag.toArray.map Prod.fst).qsort (· < ·)
    return tags.filterMap fun tag =>
      if excludeTags.contains tag then none
      else some (finalize (byTag.getD tag { tag }))

/-- Resolve live tag counts from the current traversal state's captured model. -/
def resolveTagCounts (state : TraverseState)
    (requestedTags : Array String := #[])
    (excludeTags : Array String := #[]) : Except String (Array TagCountRow) := do
  let frontier : Informal.Frontier.Snapshot ←
    Informal.TraversalIndex.RenderOverviews.required state `frontier
  let mut nodes : Array Informal.RenderNode := #[]
  for decoded in Informal.TraversalIndex.Nodes.allEntries state do
    match decoded with
    | .ok entry => nodes := nodes.push entry.data
    | .error err =>
      throw s!"Malformed rendering node '{err.canonicalName}': {err.message}"
  return computeTagCounts nodes frontier requestedTags excludeTags

private def renderOpenLabelHtml (state : TraverseState) (label : Name) : Output.Html :=
  let display := Informal.Data.Label.publicString label
  match Informal.TraversalIndex.Nodes.href? state label with
  | some href => html%{<a href={href}><code>{.text display}</code></a>}
  | Option.none => html%{<code>{.text display}</code>}

private def renderOpenLabelsCellHtml (state : TraverseState) (labels : Array Name) : Output.Html :=
  if labels.isEmpty then
    html%{<span class="bp_tag_counts_none">—</span>}
  else
    let links := labels.toList.map (renderOpenLabelHtml state)
    let separated := (links.intersperse html%{<span>{", "}</span>}).toArray
    html%{<span class="bp_tag_counts_links">{separated}</span>}

private def renderTagCountRowHtml (state : TraverseState) (showOpen : Bool)
    (row : TagCountRow) : Output.Html :=
  let openCell : Output.Html :=
    if showOpen then
      html%{<td class="bp_tag_counts_open_entries">{renderOpenLabelsCellHtml state row.openLabels}</td>}
    else
      .empty
  let openClass :=
    if row.openCount > 0 then "bp_tag_counts_num bp_tag_counts_num_open"
    else "bp_tag_counts_num"
  html%{
    <tr data-bp-tag={row.tag}>
      <td class="bp_tag_counts_tag"><code>{.text row.tag}</code></td>
      <td class={openClass}>{.text (row.metricText .openCount)}</td>
      <td class="bp_tag_counts_num">{.text (row.metricText .complete)}</td>
      <td class="bp_tag_counts_num">{.text (row.metricText .total)}</td>
      <td class="bp_tag_counts_num">{.text (row.metricText .ready)}</td>
      {openCell}
    </tr>
  }

private def renderTagCountsHtml (state : TraverseState) (data : TagCountsBlockData)
    (rows : Array TagCountRow) : Output.Html :=
  let titleNode : Output.Html :=
    match data.title.map (·.trimAscii.toString) with
    | some title =>
      if title.isEmpty then .empty
      else html%{<p class="bp_tag_counts_title">{.text title}</p>}
    | Option.none => .empty
  let bodyNode : Output.Html :=
    if rows.isEmpty then
      html%{<p class="bp_summary_empty">No tagged blueprint entries were registered.</p>}
    else
      let openHeader : Output.Html :=
        if data.showOpen then html%{<th>Open entries</th>} else .empty
      let bodyRows := rows.map (renderTagCountRowHtml state data.showOpen)
      html%{
        <table class="bp_tag_counts_table">
          <thead>
            <tr>
              <th>Tag</th>
              <th class="bp_tag_counts_num">Open</th>
              <th class="bp_tag_counts_num">Complete</th>
              <th class="bp_tag_counts_num">Total</th>
              <th class="bp_tag_counts_num">Ready</th>
              {openHeader}
            </tr>
          </thead>
          <tbody>
            {bodyRows}
          </tbody>
        </table>
      }
  html%{
    <div class="bp_tag_counts">
      {titleNode}
      {bodyNode}
    </div>
  }

private def renderTagCountsTeX (data : TagCountsBlockData) (rows : Array TagCountRow) :
    Verso.Output.TeX :=
  open Verso.Output.TeX in
  let body : Verso.Output.TeX :=
    if rows.isEmpty then
      .text "No tagged blueprint entries were registered."
    else
      let spec := if data.showOpen then "lrrrrl" else "lrrrr"
      let header : Verso.Output.TeX :=
        if data.showOpen then
          .raw "Tag & Open & Complete & Total & Ready & Open entries \\\\\\hline\n"
        else
          .raw "Tag & Open & Complete & Total & Ready \\\\\\hline\n"
      let rowNodes := rows.map fun row =>
        let openList : Verso.Output.TeX :=
          if data.showOpen then
            let names :=
              if row.openLabels.isEmpty then "-"
              else String.intercalate ", " (row.openLabels.toList.map Informal.Data.Label.publicString)
            .seq #[.raw " & ", .text names]
          else
            .empty
        .seq #[
          .command "texttt" #[] #[.text row.tag],
          .raw " & ", .text (row.metricText .openCount),
          .raw " & ", .text (row.metricText .complete),
          .raw " & ", .text (row.metricText .total),
          .raw " & ", .text (row.metricText .ready),
          openList,
          .raw " \\\\\n"
        ]
      .environment "tabular" #[] #[.raw spec] (#[header] ++ rowNodes)
  match data.title.map (·.trimAscii.toString) with
  | some title =>
    if title.isEmpty then body else Informal.TeX.boldHeading title body
  | Option.none => body

open Verso Doc Elab Genre Manual in
block_extension Block.tagCounts (tagCounts : TagCountsBlockData) where
  data := toJson tagCounts
  usePackages := Informal.TeX.standardMathUsePackages
  traverse _id _data _contents := do
    return none
  toTeX :=
    some <| fun _goI _goB _id json _blocks => do
      let some data ←
          Informal.ExtensionDecode.decode?
            (α := TagCountsBlockData)
            json
            (fun err => s!"Malformed data in Block.tagCounts.toTeX ({err})")
        | pure .empty
      match resolveTagCounts (← Verso.Doc.TeX.state) data.tags data.excludeTags with
      | .ok rows => pure (renderTagCountsTeX data rows)
      | .error message =>
        Verso.reportError message
        pure .empty
  toHtml :=
    some <| fun _goI _goB _id json _blocks => do
      let some data ←
          Informal.ExtensionDecode.decode?
            (α := TagCountsBlockData)
            json
            (fun err => s!"Malformed data in Block.tagCounts.toHtml ({err})")
        | pure .empty
      let state ← HtmlT.state
      match resolveTagCounts state data.tags data.excludeTags with
      | .ok rows => pure (renderTagCountsHtml state data rows)
      | .error message =>
        Verso.reportError message
        pure .empty
  extraCss := summaryAssetBundle.css
  extraJs := summaryAssetBundle.js

open Verso Doc Elab Genre Manual in
inline_extension Inline.tagCount (tagCount : TagCountInlineData) where
  data := toJson tagCount
  usePackages := Informal.TeX.standardMathUsePackages
  traverse _id _data _contents := do
    return none
  toTeX :=
    some <| fun _goI _id json _inlines => do
      let some data ←
          Informal.ExtensionDecode.decode?
            (α := TagCountInlineData)
            json
            (fun err => s!"Malformed data in Inline.tagCount.toTeX ({err})")
        | pure .empty
      match resolveTagCounts (← Verso.Doc.TeX.state) #[data.tag] data.excludeTags with
      | .ok rows =>
        let row := rows[0]?.getD { tag := data.tag }
        pure <| Verso.Output.TeX.text (row.metricText data.metric)
      | .error message =>
        Verso.reportError message
        pure .empty
  toHtml :=
    some <| fun _goI _id json _inlines => do
      let some data ←
          Informal.ExtensionDecode.decode?
            (α := TagCountInlineData)
            json
            (fun err => s!"Malformed data in Inline.tagCount.toHtml ({err})")
        | pure .empty
      let state ← HtmlT.state
      match resolveTagCounts state #[data.tag] data.excludeTags with
      | .ok rows =>
        let row := rows[0]?.getD { tag := data.tag }
        let value := row.metricText data.metric
        pure html%{
          <span class="bp_tag_count" data-bp-tag={data.tag} data-bp-metric={data.metric.wireName}>{.text value}</span>
        }
      | .error message =>
        Verso.reportError message
        pure .empty
  extraCss := summaryAssetBundle.css
  extraJs := summaryAssetBundle.js

end Informal.Commands
