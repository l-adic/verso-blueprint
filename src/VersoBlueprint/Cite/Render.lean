/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import VersoManual.Bibliography
public import VersoBlueprint.Cite.Data
public import VersoBlueprint.Commands.Common
public import VersoBlueprint.Informal.Block.Store
public import VersoBlueprint.Lib.ExtensionDecode
public import VersoBlueprint.Lib.HoverRender
public import VersoBlueprint.TeX
public import VersoBlueprint.TraversalIndex

public section

open Lean
open Verso Doc
open Verso.Genre Manual

namespace Informal.Cite

open Verso.Genre.Manual.Bibliography

def citeAssetBundle : Informal.Commands.BlueprintAssetBundle :=
  Informal.Commands.previewPanelAssetBundle

private def CitationUsageData.insertUnique (d : CitationUsageData) (u : CitationUse) : CitationUsageData :=
  if d.uses.any (fun e =>
      e.href == u.href
      && ToJson.toJson e.summary == ToJson.toJson u.summary
      && e.kind == u.kind
      && e.index == u.index) then
    d
  else
    { d with uses := d.uses ++ [u] }

private def updateCitationUsageData (u : CitationUse) (j : Json) : Json :=
  let d : CitationUsageData :=
    match fromJson? (α := CitationUsageData) j with
    | .ok data => data
    | .error _ => {}
  toJson (d.insertUnique u)

private def headerTitle (h : PartHeader) : String :=
  (h.metadata.bind (·.shortContextTitle) <|> h.metadata.bind (·.shortTitle)).getD h.titleString

private def headerLocations (headers : Array PartHeader) : Array HeaderLocation := Id.run do
  let mut out : Array HeaderLocation := #[]
  let mut nums : Array String := #[]
  for h in headers[1:] do
    if let some n := h.metadata.bind (·.assignedNumber) then
      nums := nums.push (toString n)
    let number? :=
      if nums.isEmpty then
        none
      else
        some (String.intercalate "." nums.toList)
    out := out.push { title := headerTitle h, number := number? }
  out

private def chapterText (h : HeaderLocation) : String :=
  match h.number with
  | some n => s!"Chapter {n}: {h.title}"
  | none => s!"Chapter: {h.title}"

private def sectionText (h : HeaderLocation) : String :=
  match h.number with
  | some n => s!"Section {n}: {h.title}"
  | none => s!"Section: {h.title}"

private def theoremContext? (ctxt : TraverseContext) : Option TheoremContext :=
  let rec go (ctx : List BlockContext) : Option TheoremContext :=
    match ctx with
    | [] => none
    | .other b :: rest =>
      if b.name.toString == "Informal.Block.informal" then
        match fromJson? (α := Informal.BlockOccurrence) b.data with
        | .ok d => some { label := d.label, isProof := d.isProof }
        | .error _ => go rest
      else
        go rest
    | _ :: rest => go rest
  go ctxt.blockContext.toList.reverse

/-- Render a stored citation-summary payload using the current traversal state. -/
def CitationSummary.text (summary : CitationSummary) (state : TraverseState) : String := Id.run do
  let mut parts : Array String := #[]
  if let some chapter := summary.chapter then
    parts := parts.push (chapterText chapter)
  if let some sectionLoc := summary.sectionLoc then
    parts := parts.push (sectionText sectionLoc)
  if let some theoremCtx := summary.theoremCtx then
    let title := match Informal.TraversalIndex.Nodes.display? state theoremCtx.label with
      | some display => if theoremCtx.isProof then display.proofTitle else display.title
      | none => theoremCtx.label.toString
    parts := parts.push title
  if parts.isEmpty then
    summary.documentName.getD "Document root"
  else
    String.intercalate ", " parts.toList

private def usageSummary (ctxt : TraverseContext) : CitationSummary := Id.run do
  let hs := headerLocations ctxt.headers
  {
    chapter := hs[0]?
    sectionLoc := if hs.size > 1 then hs.back? else none
    theoremCtx := theoremContext? ctxt
    documentName := ctxt.path.back?
  }

/-- The text of one cited item and its bibliography destination, if the site has one. -/
def CiteItem.reference (item : CiteItem) (state : TraverseState) (style : CitationStyle) :
    String × Option String :=
  let href? := (TraversalIndex.Bibliography.href? state item.label).map fun href =>
    s!"{href.takeWhile (· != '#')}#{bibliographyEntryId item.label}"
  (pieceText style item.citation, href?)

def citationPreviewBody (entryHtml : Verso.Output.Html)
    (kind : Option CitePartKind) (index : Option String) :
    Verso.Output.Html :=
  let locator? := locatorText kind index
  html%{
    <div class="bp_bibliography_hover">
      <div class="bp_bibliography_hover_entry">
        {entryHtml}
      </div>
      {match locator? with
        | some loc =>
          html%{<div class="bp_bibliography_hover_meta">
              <span class="bp_bibliography_hover_meta_label">Locator</span>
              <span class="bp_bibliography_hover_meta_value">{.text loc}</span>
            </div>}
        | Option.none => .empty}
    </div>
  }

@[inline_extension Inline.bpCite]
public def Inline.bpCite.descr : InlineDescr where
  traverse id data _contents := do
    let some cfg ← Informal.ExtensionDecode.decode? (α := CiteInlineData) data
        (fun _ => "Malformed data in Inline.bpCite.traverse")
      | return none
    let ctxt ← read
    let path := ctxt.path
    let tagBase :=
      match cfg.citations with
      | [] => "--bp-cite"
      | first :: _ => s!"--bp-cite-{citationAnchorId first.label}"
    let _ ← Verso.Genre.Manual.externalTag id path tagBase
    let href? := (← get).externalTags[id]? |>.map (·.relativeLink)
    let summary := usageSummary ctxt
    let locatorIndex := normalizedLocatorIndex cfg.index
    for item in cfg.citations do
      let previewData : CitationPreviewData := {
        item
        style := cfg.style
        kind := cfg.kind
        index := locatorIndex
      }
      let previewKey := previewData.key
      modify fun st =>
        let st := Informal.TraversalIndex.CitationPreviews.saveData st previewKey (toJson previewData)
        let st := Informal.TraversalIndex.CitationUsages.saveId st item.label id
        match href? with
        | some href =>
          Informal.TraversalIndex.CitationUsages.modifyData
            st
            item.label
            (updateCitationUsageData {
              href,
              summary,
              kind := cfg.kind,
              index := locatorIndex
            })
        | Option.none => st
    pure none
  extraCss := citeAssetBundle.css
  extraJs := citeAssetBundle.js
  usePackages := Informal.TeX.standardMathUsePackages
  toTeX :=
    open Verso.Output.TeX in
    some <| fun go _id data content => do
      let some cfg ← Informal.ExtensionDecode.decode? (α := CiteInlineData) data
          (fun _ => "Malformed data in Inline.bpCite.toTeX")
        | pure .empty
      let pieces := cfg.citations.map fun item => Output.TeX.raw (pieceText cfg.style item.citation)
      let note? ← if content.isEmpty then pure none else some <$> content.mapM go
      pure <| cfg.layout .raw id pieces (note?.map Output.TeX.seq)
  toHtml :=
    open Verso.Doc.Html in
    some <| fun goI id data content => do
      let some cfg ← Informal.ExtensionDecode.decode? (α := CiteInlineData) data
          (fun _ => "Malformed data in Inline.bpCite.toHtml")
        | pure .empty
      let st ← HtmlT.state
      let inPreviewRender ← Informal.HoverRender.inInlinePreviewRender
      let citeAnchorId? := st.externalTags[id]? |>.map (·.htmlId.toString)
      let wrapTarget (h : Output.Html) : Output.Html :=
        match citeAnchorId? with
        | some anchorId => html%{<span id={anchorId}>{h}</span>}
        | Option.none => h
      let mkLink (item : CiteItem) := do
        let (txt, href?) := item.reference st cfg.style
        let linkNode : Output.Html :=
          match href? with
          | some href => html%{<a href={href}>{.text txt}</a>}
          | Option.none => html%{<span>{.text txt}</span>}
        if inPreviewRender then
          pure linkNode
        else
          let previewKey := citationPreviewKey item cfg.style cfg.kind cfg.index
          let previewTarget := { Informal.HoverRender.InlinePreviewTarget.manifestBacked
            previewKey (citationPreviewTitle item) with eyebrow? := some "Citation" }
          pure <| Informal.HoverRender.inlinePreviewTargetNode linkNode previewTarget
      let links ← cfg.citations.mapM mkLink
      let note? ← if content.isEmpty then pure none else some <$> content.mapM goI
      let span (h : Output.Html) : Output.Html := html%{<span>{h}</span>}
      pure <| wrapTarget (cfg.layout .text span links (note?.map Output.Html.seq))

end Informal.Cite

namespace Informal.TraversalIndex.CitationPreviews

/-- Decode every citation-preview store entry, preserving per-entry decode errors. -/
def entries (state : Verso.Genre.Manual.TraverseState) :
    Array (Except Informal.TraversalIndex.DecodeError
      (Informal.TraversalIndex.StoredEntry Informal.Cite.CitationPreviewData)) :=
  Informal.TraversalIndex.decodeStoreEntries state domainName

end Informal.TraversalIndex.CitationPreviews

namespace Informal.TraversalIndex.CitationUsages

/-- Decode citation-use backlinks for one bibliography label. -/
def data? (state : Verso.Genre.Manual.TraverseState) (label : String) :
    Option Informal.Cite.CitationUsageData := do
  let obj ← object? state label
  match Informal.TraversalIndex.decodeObjectData obj with
  | .error _ => none
  | .ok stored => some stored.data

end Informal.TraversalIndex.CitationUsages
