/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import VersoBlueprint.Commands.SerializedExtension
public import VersoBlueprint.Commands.TagCounts.Data
public meta import Lean
public meta import Verso
public meta import VersoManual
public meta import VersoBlueprint.Commands.SerializedExtension
public meta import VersoBlueprint.Commands.TagCounts.Data
public meta import VersoBlueprint.DirectiveArgParsing
public meta import VersoBlueprint.Environment

public meta section

namespace Informal.Commands

open Lean Verso.ArgParse

instance : FromArgVal TagCountMetric Verso.Doc.Elab.DocElabM where
  fromArgVal := {
    description := doc!"tag count metric (`\"open\"`, `\"complete\"`, `\"total\"`, or `\"ready\"`)"
    signature := CanMatch.Ident ∪ CanMatch.String
    get := fun
      | .name id =>
        match TagCountMetric.parse? id.getId.toString with
        | some metric => pure metric
        | none => throwErrorAt id "Expected one of `open`, `complete`, `total`, `ready`"
      | .str s =>
        match TagCountMetric.parse? s.getString with
        | some metric => pure metric
        | none => throwErrorAt s "Expected one of \"open\", \"complete\", \"total\", \"ready\""
      | other =>
        throwError "Expected a metric identifier or string, got {toMessageData other}"
  }

/-- Arguments accepted by `{blueprint_tag_counts ...}`. -/
structure BlueprintTagCountsConfig where
  tags : Option String := none
  exclude_tags : Option String := none
  title : Option String := none
  show_open : Option Bool := none

instance : FromArgs BlueprintTagCountsConfig Verso.Doc.Elab.DocElabM where
  fromArgs :=
    BlueprintTagCountsConfig.mk <$>
      .named `tags .string true <*>
      .named `exclude_tags .string true <*>
      .named `title .string true <*>
      .named' `show_open true

/-- Arguments accepted by `{blueprint_tag_count ...}[]`. -/
structure BlueprintTagCountConfig where
  tag : WithSyntax String
  metric : Option TagCountMetric := none
  exclude_tags : Option String := none

instance : FromArgs BlueprintTagCountConfig Verso.Doc.Elab.DocElabM where
  fromArgs :=
    BlueprintTagCountConfig.mk <$>
      .positional `tag (.withSyntax .string) <*>
      .named' `metric true <*>
      .named `exclude_tags .string true

private def parseTagList (raw? : Option String) : Array String :=
  match raw? with
  | some raw => Informal.DirectiveArgParsing.splitCommaSeparatedList raw
  | none => #[]

private def resolveTagCountsBlockData (cfg : BlueprintTagCountsConfig) : TagCountsBlockData := {
  tags := parseTagList cfg.tags
  excludeTags := parseTagList cfg.exclude_tags
  title := cfg.title.bind fun raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  showOpen := cfg.show_open.getD false
}

open Verso Doc Elab in
/--
Render a live per-tag progress table directly from the assessed Blueprint
snapshot at build time.
-/
@[block_command]
def _root_.blueprint_tag_counts : BlockCommandOf BlueprintTagCountsConfig := fun cfg => do
  Informal.Environment.reportImportedConflicts
  serializedBlockTerm `Informal.Commands.Block.tagCounts (resolveTagCountsBlockData cfg)

open Verso Doc Elab in
/--
Render a single live count (`open`, `complete`, `total`, or `ready`) for a tag
directly inside Verso prose.
-/
@[role]
def _root_.blueprint_tag_count : RoleExpanderOf BlueprintTagCountConfig
  | cfg, contents => do
    Informal.Environment.reportImportedConflicts
    unless contents.isEmpty do
      throwError "blueprint_tag_count expects an empty body `[]`; select the metric with `(metric := \"open\" | \"complete\" | \"total\" | \"ready\")`"
    let tag := cfg.tag.val.trimAscii.toString
    if tag.isEmpty then
      throwErrorAt cfg.tag.syntax "blueprint_tag_count requires a non-empty tag name"
    let data : TagCountInlineData := {
      tag
      metric := cfg.metric.getD .openCount
      excludeTags := parseTagList cfg.exclude_tags
    }
    serializedInlineTerm `Informal.Commands.Inline.tagCount data

end Informal.Commands
