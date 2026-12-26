/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` (the root route)

With `certified.kernelShare 0`, which skips the attempts in Lean, `certified_decide` proves `10 < 2 ^ 5`, `True` and `¬ (2 ^ 5 < 10)`, which have no fixed-width
integer literal, from the total correctness claims of their roots, with the axioms `propext`,
`Classical.choice` and `Quot.sound` only; the proof of `10 < 2 ^ 5` is
`Source.Claim.TotalCorrect.of_totalCorrect_true` applied to `root.certified.total` and
`root.observed`. It proves a conjunction of two `UInt8` facts on the run route:
`EndToEnd.Replay.of_checkRounds` applied to the total correctness claim of the decision function, whose
parameters are the four literals, and to the checked run `root.certified.run`. It rejects the
false propositions `10 > 2 ^ 5` (the certified program of the root returns `false`) and
`(3 : UInt8) = 4` (the run of the decision function on its literals returns `false`). The root of `[1, 2, 3].all (· < 5) = true` calls the
specialization `List.all._at_.….spec_0`, on which the routes of `certify` give no total correctness claim:
`certified_decide` proves it by checked Clight replay of the closed call (`Decide.replayRoot?`),
with `root.certified.total` and `root.observed` from `Replay.total` at the execution equation
`root.certified.execution` that the kernel checks, and rejects `[1, 2, 3].all (· < 2) = true`, whose
replay returns `false`. `CertiLeanTest.Decide.Reasons` has false propositions that are refuted in
Lean, as the default order does before any C code. It rejects a goal with a free variable and a goal with no
`Decidable` instance. No declaration of this file or of the roots it adds is an axiom. The goals
whose roots call other functions, on the call route, are in `CertiLeanTest.Decide.KernelCalls`, a
module of its own so that the two build in parallel. The mode `+native` is `CertiLeanAsm.Native`,
in the package of the directory Asm, and is tested there (`CertiLeanAsm.Witness.Native`).
-/

namespace CertiLean.Tactic.DecideTests

open Lean

set_option certified.kernelShare 0 in
theorem pow_lt : 10 < 2 ^ 5 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_lt

-- The proof of `pow_lt` is `TotalCorrect.of_totalCorrect_true` applied to the total correctness claim of
-- its root and to the observation.
run_meta do
  let .thmInfo info ← getConstInfo ``pow_lt | throwError "pow_lt is not a theorem"
  let root := ``pow_lt ++ `certified_decide_1_1
  unless info.value.getAppFn.isConstOf ``Source.Claim.TotalCorrect.of_totalCorrect_true do
    throwError "the proof of pow_lt is not an application of TotalCorrect.of_totalCorrect_true"
  for used in [root ++ `certified ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of pow_lt does not use {used}"

set_option certified.kernelShare 0 in
theorem uint8_facts : (3 : UInt8) < 5 ∧ (7 : UInt8) ≠ 2 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.uint8_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint8_facts

-- The proof of `uint8_facts` is `Replay.of_checkRounds` applied to the total correctness claim of its
-- decision function, whose parameters are the four literals, and to the checked run on them. It
-- does not use the root route's observation.
run_meta do
  let .thmInfo info ← getConstInfo ``uint8_facts | throwError "uint8_facts is not a theorem"
  let root := ``uint8_facts ++ `certified_decide_1_1
  unless info.value.getAppFn.isConstOf ``EndToEnd.Replay.of_checkRounds do
    throwError "the proof of uint8_facts is not an application of Replay.of_checkRounds"
  for used in [root ++ `certified ++ `total, root ++ `certified ++ `run] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of uint8_facts does not use {used}"
  if (← getEnv).contains (root ++ `observed) then
    throwError "the run route of uint8_facts adds the observation {root ++ `observed}"
  let .defnInfo g ← getConstInfo root | throwError "{root} is not a definition"
  unless g.type.isArrow do
    throwError "the decision function {root} has no parameter"

set_option certified.kernelShare 0 in
theorem true_fact : True := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.true_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms true_fact

set_option certified.kernelShare 0 in
theorem not_lt_fact : ¬ (2 ^ 5 < 10) := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.not_lt_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_lt_fact

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : 10 > 2 ^ 5 := by certified_decide (share := 0)

/--
error: certified_decide: the proposition is false: the C function of its decision function CertiLean.Tactic.DecideTests._example.certified_decide_1, certified with total correctness, returns false on its literals (the kernel checks the run `CertiLean.Tactic.DecideTests._example.certified_decide_1.certified.run`)
-/
#guard_msgs in
example : (3 : UInt8) = 4 := by certified_decide (share := 0)

set_option certified.kernelShare 0 in
/-- The root of this goal is certified by checked Clight replay only. -/
theorem all_fact : [1, 2, 3].all (· < 5) = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.all_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms all_fact

-- The total correctness claim and the observation of the root of `all_fact` are `Replay.total` at the
-- execution equation that the kernel checks.
run_meta do
  for fact in [``all_fact] do
    let root := fact ++ `certified_decide_1_1
    let .thmInfo info ← getConstInfo fact | throwError "{fact} is not a theorem"
    for claim in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains claim do
        throwError "the proof of {fact} does not use {claim}"
      let .thmInfo claimInfo ← getConstInfo claim | throwError "{claim} is not a theorem"
      for used in [``EndToEnd.Replay.total, root ++ `certified ++ `execution] do
        unless claimInfo.value.getUsedConstants.contains used do
          throwError "{claim} is not a replay claim: it does not use {used}"

/--
error: certified_decide: the proposition is false: the certified program of the root CertiLean.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks the total correctness claim for the constant false)
-/
#guard_msgs in
example : [1, 2, 3].all (· < 2) = true := by certified_decide (share := 0)

/--
error: certified_decide: the proposition has free variables:
  n + 0 = n
-/
#guard_msgs in
example (n : Nat) : n + 0 = n := by certified_decide

/--
error: certified_decide: no Decidable instance for
  ∀ (n : Nat), n = n
-/
#guard_msgs in
example : ∀ n : Nat, n = n := by certified_decide

-- No constant of this file's environment outside the imports is an axiom.
run_meta do
  let axioms := (← getEnv).constants.map₂.foldl (init := #[]) fun found name info =>
    if info matches .axiomInfo _ then found.push name else found
  unless axioms.isEmpty do
    throwError "the tests of certified_decide add the axioms {axioms}"

end CertiLean.Tactic.DecideTests
