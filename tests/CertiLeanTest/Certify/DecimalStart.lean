/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Report.Claim.Report

/-!
# A decimal constant from the initial memory

A `Nat` literal from `2 ^ 64` on is a closed term whose initializer converts the digits of a string
of the C file (`lean_cstr_to_nat`). The counted route runs this initializer first, in the initial
memory, where the string still has its bytes (`Runtime.DecimalStart`), so the claim about the
function has no premise on the constant.

* `wide` compares its argument with `2 ^ 64`;
* `describe` does so too and puts one of two texts before a list, so it reads static strings beside
  the constant.

The initializer has the same entry check as every other initializer: it reuses the proof about the
names of the recording from the entry check of the function that is certified, and does not go
through these names again.

The memories of these claims are the ones that a caller reaches from the start of the program by placing
constructor objects and closures. So they hold no string and no big number of a caller, and the report says
so. `describe.certified.refines_graph` is for all of them.
-/

namespace CertiLeanTest.Certify.DecimalStart

open Lean Meta CertiLean.EndToEnd CertiLean.CompCert.V318.Concrete

#assert_axioms Runtime.lineReady_of_decimalBody Runtime.DecimalStart.of_ready
  Runtime.DecimalStart.checked

/-- Whether `n` needs more than one word. -/
def wide (n : Nat) : Bool := 18446744073709551616 ≤ n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wide

example := fun base runtime =>
  (wide.certified.refines_initial_cells base runtime : DecimalRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

open CertiLeanCertify in
-- The memories of this claim hold no number from `2 ^ 63` on of a caller, which `wide` could be called with.
run_meta do
  let claim := ``wide.certified.refines_initial_cells
  let takes ← takenBy ``wide
  unless takes == .numbers && claimMemories (← getEnv) claim == .placed do throwError "unexpected memories"
  unless (← domainsAt ``wide takes claim) == #[.reachedNumbers] do throwError "missing domain"

/-- Puts a text about the size of `n` before `rest`. -/
def describe (n : Nat) (rest : List String) : List String :=
  if 18446744073709551616 ≤ n then "more than one word" :: rest else "one word" :: rest

open Elab Command CertiLean.Tactic CertiLean.Tactic.Certify CertiLeanCertify in
/-- Certify a function as the tool does, which asks for the claims of the counted route when the chosen one has a
premise, and print the claim of the report with its premises. -/
elab "certify_reported " id:ident : command => do
  let claims ← liftTermElabM do
    let f ← realizeGlobalConstNoOverload id
    let before ← getEnv
    let decision : DecisionM Certified := do
      let (_, recording, _) ← prepareDeclaration f
      certifyRecorded f recording (← constructorCounts f) (← optionParameter f) (retry := retryConditional f)
    let .ok verdict ← decision.run | throwError "rejected {f}"
    let claim ← reportedClaim f verdict.refines (addedTheorems before (← getEnv))
    logInfo m!"{claim.reported}, premises {claim.premises?}"
    return #[verdict.refines, claim.reported]
  Axioms.assertAxioms claims Axioms.defaultAllowed

set_option certified.callerHeaps true in
/--
info: CertiLeanTest.Certify.DecimalStart.describe.certified.refines_graph, premises some ([])
---
info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (drop warning, all) in
certify_reported describe

example := fun base runtime =>
  (describe.certified.refines_initial_cells base runtime : DecimalRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

example := fun base runtime =>
  (describe.certified.refines_graph base runtime : ∀ _, DecimalRuns _ _ _ _ _ _ _ _ _ _ _ _ _ _)

#assert_axioms StartupRuns.mapFinal

open CertiLeanCertify in
-- A call `describe 0 [s]` has a string `s` of the caller. No memory of the claim after the initializers
-- holds it, so that claim covers no such call. The claim over the graphs of a caller does.
run_meta do
  let env ← getEnv
  let form (claim : Name) : MetaM ClaimForm := do
    let some form := claimFormOf? env claim (← getConstInfo claim).type | throwError "unclassified {claim}"
    return form
  let takes ← takenBy ``describe
  unless takes == .arrays do throwError "`describe` takes strings"
  let start := ``describe.certified.refines_initial_cells
  let initial ← form start
  unless initial.memories == .placed && initial.covers (.objects false) && !initial.covers takes do
    throwError "the claim after the initializers has the memories {repr initial.memories}"
  unless (claimReportWithReached env start takes).1.1 == some #[startPremise] do
    throwError "the report misses the restriction to the start"
  let graph ← form ``describe.certified.refines_graph
  unless graph.covers takes && graph.premises.isEmpty &&
      graph.reached?.any (·.predicate == "HeapGraph") do
    throwError "the claim over graphs has the memories {repr graph.memories}"

/-- The rules in the proofs of the initializers of `f`: that the constant can be read, and its entry
check. -/
def rules (f : Name) : MetaM (List (Name × Bool)) := do
  let env ← getEnv
  let proofs := env.constants.map₂.toList.filter fun (name, _) => f.isPrefixOf name &&
    name.components.contains `initAt && (name matches .str _ "cell_ready" | .str _ "ready")
  let rules := [``Runtime.DecimalStart.of_ready, ``Closing.Input.of_checkedRecording,
    ``Closing.Input.of_lineCalleeCheck, ``Runtime.DecimalStart.checked]
  return rules.map fun rule => (rule, proofs.any fun (_, info) =>
    ((info.value? (allowOpaque := true)).bind (·.find? (·.isConstOf rule))).isSome)

/--
info: [(`CertiLean.CompCert.V318.Concrete.Runtime.DecimalStart.of_ready, true),
  (`CertiLean.EndToEnd.Closing.Input.of_checkedRecording, true),
  (`CertiLean.EndToEnd.Closing.Input.of_lineCalleeCheck, false),
  (`CertiLean.CompCert.V318.Concrete.Runtime.DecimalStart.checked, false)]
-/
#guard_msgs in
#eval rules ``describe

end CertiLeanTest.Certify.DecimalStart
