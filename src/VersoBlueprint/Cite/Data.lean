/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Lean
public import VersoManual.Bibliography
import Vir.Package.Name
public import VersoBlueprint.Data
public import VersoBlueprint.Informal.Block.Model
public import VersoBlueprint.Lib.HtmlId

public section

open Lean Elab Command
open Verso Doc Elab
open Verso.Genre Manual
open Verso.ArgParse

namespace Informal.Cite

open Verso.Genre.Manual.Bibliography

def parseBibLabel (s : String) : Name :=
  let s := s.trimAscii.toString
  let n := s.toName
  if n.isAnonymous then Name.mkSimple s else n

def normalizeLabel (label : String) : String :=
  (parseBibLabel label).toString

/-- `Vir.nameKey` terminates components with `/` and never emits `_` or `-`.
Use `_` inside fragments and reserve `-` for joining preview fields. -/
private def keyPart (n : Name) : String :=
  (Vir.nameKey n).replace "/" "_"

/-- Identity shared by the bibliography row and previews of a registered work. -/
def citationAnchorId (label : String) : String :=
  keyPart (parseBibLabel label)

/-- The entry fragment shared by inline citations and their bibliography rows. -/
def bibliographyEntryId (label : String) : String :=
  s!"bp-bib-{citationAnchorId label}"

initialize bibExt : PersistentEnvExtension (Name × Name) (Name × Name) (Lean.NameMap Name) ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun es => do
      let out := es.foldl (init := ({} : Lean.NameMap Name)) fun acc entry =>
        entry.foldl (init := acc) fun acc (label, decl) =>
          acc.insert label decl
      pure out
    addEntryFn := fun st (label, decl) =>
      st.insert label decl
    exportEntriesFn := fun st =>
      st.toArray
  }

def lookupDecl? (env : Environment) (label : String) : Option Name :=
  let key := parseBibLabel label
  (bibExt.getState env).find? key

def allBibEntries (env : Environment) : List (String × Name) :=
  let entries : Array (String × Name) :=
    (bibExt.getState env).toArray.map fun (label, decl) => (label.toString, decl)
  let entries := Array.qsort entries (fun a b => a.1 < b.1)
  Array.toList entries

inductive CitePartKind where
  | chapter
  | section
  | theorem
  | proposition
  | lemma
  | corollary
  | page
  | equation
  | figure
deriving Inhabited, Repr, BEq, FromJson, ToJson, Quote

def CitePartKind.parse? (s : String) : Option CitePartKind :=
  match s.trimAscii.toString.toLower with
  | "chapter" | "ch" => some .chapter
  | "section" | "sec" => some .section
  | "theorem" | "thm" => some .theorem
  | "proposition" | "prop" => some .proposition
  | "lemma" | "lem" => some .lemma
  | "corollary" | "cor" => some .corollary
  | "page" | "p" | "pp" => some .page
  | "equation" | "eq" => some .equation
  | "figure" | "fig" => some .figure
  | _ => none

def CitePartKind.text : CitePartKind → String
  | .chapter => "Chapter"
  | .section => "Section"
  | .theorem => "Theorem"
  | .proposition => "Proposition"
  | .lemma => "Lemma"
  | .corollary => "Corollary"
  | .page => "p."
  | .equation => "Equation"
  | .figure => "Figure"

inductive CitationStyle where
  | textual
  | parenthetical
  | here
deriving Inhabited, Repr, BEq, FromJson, ToJson, Quote

structure CiteItem where
  label : String
  citation : Citable
deriving FromJson, ToJson

/--
Serialized payload for one bibliography citation inline.

This keeps the citation targets plus any locator information (`kind` / `index`)
so traversal can later register reverse-usage metadata for the bibliography panel.
-/
structure CiteInlineData where
  citations : List CiteItem := []
  style : CitationStyle := .parenthetical
  kind : Option CitePartKind := none
  index : Option String := none
deriving Inhabited, FromJson, ToJson

/--
Manifest payload for one citation hover preview.

The preview is keyed by the rendered citation form and locator, not by the
inline occurrence that requested it, so repeated citations can share one
manifest entry without page-local template ownership.
-/
structure CitationPreviewData where
  item : CiteItem
  style : CitationStyle := .parenthetical
  kind : Option CitePartKind := none
  index : Option String := none
deriving FromJson, ToJson

/--
One numbered document location extracted from the current part-header stack.

`number` is already normalized to display text because the underlying Manual
numbering can be numeric or alphabetic (for example appendices).
-/
structure HeaderLocation where
  title : String
  number : Option String := none
deriving Inhabited, FromJson, ToJson

/--
Reference to the informal block surrounding a bibliography citation use site.

The label and facet identify the use site; its kind and number come from the
shared rendering registry when the citation summary is displayed.
-/
structure TheoremContext where
  label : Informal.Data.Label
  isProof : Bool := false
deriving Inhabited, FromJson, ToJson

/--
Structured location summary for a bibliography citation use.

This is intentionally stored as data rather than preformatted text so the final
"Cited from" panel can render numbering using the same block-numbering policy as
the main blueprint HTML.
-/
structure CitationSummary where
  chapter : Option HeaderLocation := none
  sectionLoc : Option HeaderLocation := none
  theoremCtx : Option TheoremContext := none
  documentName : Option String := none
deriving Inhabited, FromJson, ToJson

/--
One backlink from a bibliography entry to a concrete citation use site in the document.

`summary` captures the location context, while `kind` / `index` preserve any explicit
locator that the citation inline itself requested.
-/
structure CitationUse where
  href : String
  summary : CitationSummary := {}
  kind : Option CitePartKind := none
  index : Option String := none
deriving Inhabited, FromJson, ToJson

/--
Accumulated citation-use backlinks for one bibliography label.

The bibliography block reads this payload to populate the per-entry "Cited from"
list and deduplicates entries with `insertUnique`.
-/
structure CitationUsageData where
  uses : List CitationUse := []
deriving Inhabited, FromJson, ToJson

private partial def inlineToPlain : Doc.Inline Manual → String
  | .text s | .code s | .math _ s => s
  | .bold xs | .emph xs | .concat xs | .other _ xs | .link xs _ =>
    xs.toList.foldl (init := "") fun acc x => acc ++ inlineToPlain x
  | .linebreak .. => " "
  | .footnote _ xs => xs.toList.foldl (init := "") fun acc x => acc ++ inlineToPlain x
  | .image alt _ => alt

private def authorText (c : Citable) : String :=
  let last (x : Doc.Inline Manual) := inlineToPlain (Bibliography.lastName x)
  match c.authors.toList with
  | [] => "?"
  | [a] => last a
  | [a, b] => s!"{last a} and {last b}"
  | a :: _ => s!"{last a} et al."

def normalizedLocatorIndex (index : Option String) : Option String :=
  match index.map (·.trimAscii.toString) with
  | some i =>
    if i.isEmpty then Option.none else some i
  | Option.none => Option.none

def locatorText (kind : Option CitePartKind) (index : Option String) : Option String :=
  let index := normalizedLocatorIndex index
  match kind, index with
  | Option.none, Option.none => Option.none
  | some k, Option.none => some k.text
  | Option.none, some i => some i
  | some k, some i =>
    some s!"{k.text} {i}"

/-- Arrange citation pieces, the locator and an authored note in the order every
output uses. `group` wraps a composite part, such as an HTML span; text outputs
pass `id`. -/
def CiteInlineData.layout [Append α] (cfg : CiteInlineData) (text : String → α) (group : α → α)
    (pieces : List α) (note? : Option α) : α :=
  let body := match pieces with
    | [] => text ""
    | first :: rest => rest.foldl (init := first) fun acc piece => acc ++ group (text "; ") ++ piece
  let core := match locatorText cfg.kind cfg.index with
    | some loc => group (body ++ text ", " ++ group (text loc))
    | none => body
  match cfg.style, note? with
  | .parenthetical, none => group (text "(" ++ core ++ text ")")
  | .parenthetical, some note => group (text "(" ++ core ++ text ", " ++ note ++ text ")")
  | .textual, none | .here, none => core
  | .textual, some note | .here, some note => group (core ++ text ", " ++ note)

def pieceText (style : CitationStyle) (c : Citable) : String :=
  let who := authorText c
  let year := c.year
  match style with
  | .textual => s!"{who} ({year})"
  | .parenthetical | .here => s!"{who}, {year}"

def citationPreviewKey (item : CiteItem) (style : CitationStyle)
    (kind : Option CitePartKind) (index : Option String) : String :=
  let styleKey :=
    match style with
    | .textual => "textual"
    | .parenthetical => "parenthetical"
    | .here => "here"
  let kindKey := kind.map (fun k => Informal.HtmlId.key k.text) |>.getD "none"
  let indexKey := (normalizedLocatorIndex index).map (fun i => keyPart (.mkSimple i)) |>.getD "none"
  s!"bp-cite-{citationAnchorId item.label}-{styleKey}-{kindKey}-{indexKey}"

def CitationPreviewData.key (data : CitationPreviewData) : String :=
  citationPreviewKey data.item data.style data.kind data.index

def citationPreviewTitle (item : CiteItem) : String :=
  s!"Bibliography: {item.label}"

def Inline.bpCite (citations : List CiteItem) (style : CitationStyle := .parenthetical)
    (kind : Option CitePartKind := none) (index : Option String := none) : Manual.Inline where
  data := toJson ({ citations, style, kind, index } : CiteInlineData)

end Informal.Cite

