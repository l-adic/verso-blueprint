/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoBlueprint
import VersoBlueprint.Realizations.Assessment
import VersoBlueprint.Vbp.Frontier

open Lean Elab Command Term Informal Realizations Validation Translations
namespace DeclarationScope

set_option verso.blueprint.project "Scope"
set_option verso.blueprint.standardPolicy false

-- Neither direction actually needs the proof which points back.
@[blueprint "left"] theorem leftBase : True := True.intro
@[blueprint "right"] theorem rightBase : True := True.intro
@[blueprint "left" (autoDeps := true)] theorem leftUser : True := rightBase
@[blueprint "right" (autoDeps := true)] theorem rightUser : True := leftBase

-- All proofs are locally valid. Only an explicit Blueprint prerequisite is missing.
@[blueprint "source" (proofUses := ["absent"])] theorem provider : True := True.intro
@[blueprint "siblings" (autoDeps := true)] theorem intermediate : True := provider
@[blueprint "siblings" (autoDeps := true)] theorem consumer : True := intermediate
@[blueprint "siblings" (autoDeps := true)] theorem independent : True := True.intro
@[blueprint "outside" (autoDeps := true)] theorem downstream : True := consumer
@[blueprint "outside" (autoDeps := true)] theorem clear : True := independent
@[blueprint "filtered" (autoDeps := true) (proofUses := [-provider])]
theorem excluded : True := provider
@[blueprint "filtered" (autoDeps := true)] theorem included : True := provider

-- An explicitly authored use covers the whole group even when inference
-- reaches only its successful member.
@[blueprint "manual" (autoDeps := true) (proofUses := ["siblings"])]
theorem overlapping : True := independent
@[blueprint "manual"] theorem other : True := True.intro

-- The only path from the client to a repair crosses a hidden sibling edge.
@[blueprint "work"] theorem unfinished : True := by sorry
@[blueprint "chain" (autoDeps := true)] theorem first : True := unfinished
@[blueprint "chain" (autoDeps := true)] theorem second : True := first
@[blueprint "chain"] theorem unrelated : True := True.intro
@[blueprint "client" (autoDeps := true)] theorem needsWork : True := second
@[blueprint "ready" (autoDeps := true)] theorem ready : True := unrelated

private def proof (node decl : Name) : RequirementKey :=
  .named (.declaration ⟨node, `Scope, `lean, `proof⟩ ⟨.forSystem `lean `Scope, decl.toString⟩) `proof

private def check (ok : Bool) (message : String) : TermElabM Unit :=
  unless ok do throwError message

run_cmd liftTermElabM do
  let .ok snapshot ← Assessment.run | throwError "Could not assess scoped dependencies"
  let r := snapshot.registry
  let complete (k : RequirementKey) := (r.resultForRequirement k).complete
  let requires (k t : RequirementKey) := (r.requirement? k).any (·.prerequisites.contains t)
  let a := proof `left ``leftUser
  let b := proof `right ``rightUser
  check (complete a && complete b && requires a (proof `right ``rightBase) &&
    requires b (proof `left ``leftBase) && !requires a b && !requires b a)
    "Grouping two independent uses introduced a proof cycle"
  let blocked := proof `siblings ``intermediate
  let internal := proof `siblings ``consumer
  let free := proof `siblings ``independent
  let external := proof `outside ``downstream
  let unaffected := proof `outside ``clear
  check (requires internal blocked && requires external internal && !requires external blocked &&
    !complete internal && !complete external && complete free && complete unaffected &&
    requires unaffected free && !requires unaffected internal)
    "An internal use must block its actual dependents and leave its siblings independent"
  check (!(snapshot.uses.any fun e => e.source == `siblings && e.reference.label == `siblings) &&
    snapshot.uses.any (fun e => e.source == `outside && e.requirements == canonical #[internal, free]))
    "Hide self arrows and expose the union of the actually selected contracts"
  let (_, saved, _) := snapshot.completionWithFrontier
  check (saved.requirements.any (fun row => row.key == internal && row.prerequisites.contains blocked) &&
    saved.uses.any (fun edge => edge.source.node == `outside &&
      edge.resolutionOutcome.requirements == canonical #[internal, free]))
    "Saving the frontier lost the internal prerequisite or widened the visible edge"
  check (complete (proof `filtered ``excluded) && !complete (proof `filtered ``included))
    "One site's exclusion must not change its sibling's selection"
  for decl in #[``overlapping, ``other] do
    let k := proof `manual decl
    check (!complete k && #[blocked, internal, free].all (requires k))
      "An inferred overlap narrowed an authored dependency"

  let query := VersoBlueprint.Vbp.Navigation.prepare { frontier := saved }
  let paths (node : Name) := query.reachableActions? ⟨node, `Scope, `lean, `proof⟩
  check ((paths `client).any fun routes => routes.any fun route =>
    route.action == .finishNative (proof `work ``unfinished) &&
    route.path.any fun step => step.source == .requirement (proof `chain ``second) &&
      step.target == .requirement (proof `chain ``first))
    "The saved site must retain the path through the same-label prerequisite"
  check ((paths `ready).any (·.isEmpty))
    "A use of an independent declaration exposed a repair on a sibling"

end DeclarationScope
