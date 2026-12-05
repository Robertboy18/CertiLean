/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Decide

/-!
# Tests for `certified_decide` (kernel mode)

`certified_decide` proves `10 < 2 ^ 5`, a conjunction of two `UInt8` facts, `True` and
`¬ (2 ^ 5 < 10)` from the level-(3) claims of their roots, with the axioms `propext`,
`Classical.choice` and `Quot.sound` only; the proof of `10 < 2 ^ 5` is
`Source.Claim.TotalCorrect.of_totalCorrect_true` applied to `root.codegen.total` and
`root.observed`. It rejects the false propositions `10 > 2 ^ 5` and `(3 : UInt8) = 4` (the
certified program returns `false`). It rejects the root of `[1, 2, 3].all (· < 5) = true` with
`certify`'s phase and reason, although `decide` proves that goal: there is no fallback. It
rejects a goal with a free variable and a goal with no `Decidable` instance. The tactic has no
native mode. No declaration of this file or of the roots it adds is an axiom. The goals whose
roots call other functions, on the call route, are in `LeanCodegenTest.Decide.KernelCalls`, a
module of its own so that the two build in parallel.
-/

namespace LeanCodegen.Tactic.DecideTests

open Lean

theorem pow_lt : 10 < 2 ^ 5 := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pow_lt

-- The proof of `pow_lt` is `TotalCorrect.of_totalCorrect_true` applied to the level-(3) claim of
-- its root and to the observation.
run_meta do
  let .thmInfo info ← getConstInfo ``pow_lt | throwError "pow_lt is not a theorem"
  let root := ``pow_lt ++ `certified_decide_1_1
  unless info.value.getAppFn.isConstOf ``Source.Claim.TotalCorrect.of_totalCorrect_true do
    throwError "the proof of pow_lt is not an application of TotalCorrect.of_totalCorrect_true"
  for used in [root ++ `codegen ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of pow_lt does not use {used}"

theorem uint8_facts : (3 : UInt8) < 5 ∧ (7 : UInt8) ≠ 2 := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.uint8_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint8_facts

theorem true_fact : True := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.true_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms true_fact

theorem not_lt_fact : ¬ (2 ^ 5 < 10) := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.not_lt_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_lt_fact

/--
error: certified_decide: the proposition is false: the certified program of the root LeanCodegen.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks its level-3 claim for the constant false)
-/
#guard_msgs in
example : 10 > 2 ^ 5 := by certified_decide

/--
error: certified_decide: the proposition is false: the certified program of the root LeanCodegen.Tactic.DecideTests._example.certified_decide_1 returns false (the kernel checks its level-3 claim for the constant false)
-/
#guard_msgs in
example : (3 : UInt8) = 4 := by certified_decide

/--
error: certified_decide: certify rejects the root LeanCodegen.Tactic.DecideTests._example.certified_decide_1: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegen.Tactic.DecideTests._example.certified_decide_1 (witness value (value (value (value (value (value (value (hole))))))), without node checks): let _x.15 := List.all._at_.LeanCodegen.Tactic.DecideTests._example.certified_decide_1.spec_0 _uniq.14; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; on its own, each function of the C file that the root calls: certify rejects List.all._at_.LeanCodegen.Tactic.DecideTests._example.certified_decide_1.spec_0: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: cases on x.1 : tobj: the discriminant has the type tobj in the emitter context, not UInt8
  line: let _x.7 := List.all._at_.LeanCodegen.Tactic.DecideTests._example.certified_decide_1.spec_0 tail.4: a self call, which the line route does not take
-/
#guard_msgs in
example : [1, 2, 3].all (· < 5) = true := by certified_decide

/-- `decide` proves the goal that `certified_decide` rejects above. -/
example : [1, 2, 3].all (· < 5) = true := by decide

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

end LeanCodegen.Tactic.DecideTests
