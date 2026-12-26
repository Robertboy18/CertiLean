/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on `Nat` comparisons at the dispatcher

`certified_decide` proves `isThree 3 = true`, `below5 4 = true` and `atMost5 6 = false`, whose roots
call a `@[noinline]` callee that takes a `Nat` and compares it with a literal by `lean_nat_dec_eq`,
`lean_nat_dec_lt` or `lean_nat_dec_le` (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`). `certify` evaluates
them under the inline-closure header (`Config.lp64InlineClosure`, `Calls.bodiesCallNatDec`), whose
comparisons call the adapted `lean_is_scalar`. The roots are certified with total correctness at the
dispatcher of their programs on the call route (`Tactic.Certify.Calls.dispatcherNodes`): the
callee's `Nat` parameter is the tagged word of a `{n : Nat // n < 2 ^ 63}`
(`Tactic.Certify.LeanScalar.smallNat`), and the `Computes` theorem of the callee applies
`Tactic.Header.NatCompare.computes_natTest_small` at the comparison
(`Tactic.Certify.Calls.natDecDispatcherNodes`). This instantiates every premise of the row at the
programs of the roots: the call targets of the comparison and of the adapted `lean_is_scalar`, the
distinct parameters, the `lean_is_scalar` layer of the dispatcher and the bound `n < 2 ^ 63` of each
`Nat` (the parameter's `Subtype.property`, `Tactic.Certify.LeanScalar.smallNatBound?`), so the
premises are satisfiable. Each proof has the axioms `propext`, `Classical.choice` and `Quot.sound`
only. The goals are examples: the row is general (every program and runtime with these call targets
and layer, every two `Nat`s below `2 ^ 63`).
-/

namespace CertiLean.Tactic.DecideTests.NatDecDispatcher

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- Whether `n` is `3` (`Nat.decEq`). -/
@[noinline] def isThree (n : Nat) : Bool := n == 3

/-- Whether `n` is below `5` (`Nat.decLt`). -/
@[noinline] def below5 (n : Nat) : Bool := decide (n < 5)

/-- Whether `n` is at most `5` (`Nat.decLe`). -/
@[noinline] def atMost5 (n : Nat) : Bool := decide (n ≤ 5)

theorem isThree_three : isThree 3 = true := by certified_decide

/--
info: 'CertiLean.Tactic.DecideTests.NatDecDispatcher.isThree_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isThree_three

theorem below5_four : below5 4 = true := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.NatDecDispatcher.below5_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms below5_four

theorem atMost5_six : atMost5 6 = false := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.NatDecDispatcher.atMost5_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atMost5_six

-- The proof of each goal uses the total correctness claim of its root at the dispatcher, and the
-- `Computes` theorem of its callee applies the row of the `Nat` comparison.
run_meta do
  for (goal, callee) in [(``isThree_three, ``isThree), (``below5_four, ``below5),
      (``atMost5_six, ``atMost5)] do
    let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
    let root := goal ++ `certified_decide_1_1
    for used in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {goal} does not use {used}"
    let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
      | throwError "no total correctness claim of the root of {goal}"
    for used in [``CertiLean.Tactic.Header.totalCorrect_of_computes_calledExternalsCheck,
        ``CertiLean.EndToEnd.functional_of_mem_dispatcherAllowed] do
      unless total.value.getUsedConstants.contains used do
        throwError "the total correctness claim of the root of {goal} does not use {used}"
    let .thmInfo computes ← getConstInfo (root ++ `certified ++ `callee ++ callee ++ `computes)
      | throwError "no Computes theorem of the callee {callee} of {goal}"
    for used in [``CertiLean.Tactic.Header.NatCompare.computes_natTest_small,
        ``CertiLean.EndToEnd.dispatcher] do
      unless computes.value.getUsedConstants.contains used do
        throwError "the Computes theorem of the callee {callee} of {goal} does not use {used}"
    unless (← inferType (mkConst (root ++ `certified ++ `total))).getUsedConstants.contains
        ``CertiLean.EndToEnd.dispatcher do
      throwError "the total correctness claim of the root of {goal} is not at the dispatcher"

end CertiLean.Tactic.DecideTests.NatDecDispatcher
