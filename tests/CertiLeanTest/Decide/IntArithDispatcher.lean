/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on `Int` arithmetic at the dispatcher

`certified_decide` proves `(2 : Int) + 3 < 6`, `-(2 : Int) < 0`, `(2 : Int) - 5 < 0` and
`(2 : Int) * 3 ≤ 6`, whose roots call `lean_nat_to_int`, then `lean_int_add`, `lean_int_neg`,
`lean_int_sub` or `lean_int_mul`, then `lean_int_dec_lt` or `lean_int_dec_le`, and release their
`Int` objects by `lean_dec`. `certify` evaluates them under the inline-closure header
(`Config.lp64InlineClosure`), and the lowering defines the four arithmetic functions by their
bodies (`ToClight.intArithBodies`, `EmitC.IntArithClight.definitionsIn`), with
`lean_int64_to_int` and `lean_scalar_to_int64`. The roots are certified with total correctness at the
dispatcher of their programs on the call route (`Tactic.Certify.Calls.dispatcherNodes`): the
`Computes` theorem of each root applies `Tactic.Header.IntArith.computes_intBinary_small` (at
`.add`, `.sub` and `.mul`) or `Tactic.Header.IntArith.computes_intNeg_small` at the call of the
arithmetic function, on the scalar objects that `computes_natToInt_small` returns, and
`Tactic.Header.NatCompare.computes_intDec_small` on its result, the scalar object of a negative
`Int` in `neg_lt` and `sub_lt`. These instantiate every premise of the two rows at the programs of
the roots: the call targets of `lean_is_scalar`, `lean_scalar_to_int64`, `lean_unbox`,
`lean_int64_to_int` and `lean_box`, the equation of the two `lean_object *` types (`boxPointer`),
the `lean_is_scalar` layer of the dispatcher and the `Source.Model.IntSmall` bounds of the
arguments and the result, so the premises are satisfiable. Each proof has the axioms `propext`,
`Classical.choice` and `Quot.sound` only. The goals are examples: the rows are general (every
program and runtime with these call targets and layer).
-/

namespace CertiLean.Tactic.DecideTests.IntArithDispatcher

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

theorem add_lt : (2 : Int) + 3 < 6 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntArithDispatcher.add_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_lt

theorem neg_lt : -(2 : Int) < 0 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntArithDispatcher.neg_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_lt

theorem sub_lt : (2 : Int) - 5 < 0 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntArithDispatcher.sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_lt

theorem mul_le : (2 : Int) * 3 ≤ 6 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntArithDispatcher.mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_le

-- The proof of each goal uses the total correctness claim of its root at the dispatcher, whose `Computes`
-- theorem applies the row of its arithmetic function, with call targets in the inline-closure
-- header.
run_meta do
  for (goal, row) in [(``add_lt, ``CertiLean.Tactic.Header.IntArith.computes_intBinary_small),
      (``neg_lt, ``CertiLean.Tactic.Header.IntArith.computes_intNeg_small),
      (``sub_lt, ``CertiLean.Tactic.Header.IntArith.computes_intBinary_small),
      (``mul_le, ``CertiLean.Tactic.Header.IntArith.computes_intBinary_small)] do
    let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
    let root := goal ++ `certified_decide_1_1
    for used in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {goal} does not use {used}"
    let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
      | throwError "no total correctness claim of the root of {goal}"
    for used in [root ++ `certified ++ `computes,
        ``CertiLean.Tactic.Header.totalCorrect_of_computes_calledExternalsCheck,
        ``CertiLean.EndToEnd.functional_of_mem_dispatcherAllowed] do
      unless total.value.getUsedConstants.contains used do
        throwError "the total correctness claim of the root of {goal} does not use {used}"
    let .thmInfo computes ← getConstInfo (root ++ `certified ++ `computes)
      | throwError "no Computes theorem of the root of {goal}"
    for used in [row, ``CertiLean.Tactic.Header.NatToInt.computes_natToInt_small,
        ``CertiLean.Tactic.Header.NatCompare.computes_intDec_small,
        ``CertiLean.EndToEnd.Closing.Input.inlineHeader_mem,
        ``CertiLean.EndToEnd.dispatcher_taggedDec, ``CertiLean.EndToEnd.dispatcher] do
      unless computes.value.getUsedConstants.contains used do
        throwError "the Computes theorem of the root of {goal} does not use {used}"
    unless (← inferType (mkConst (root ++ `certified ++ `total))).getUsedConstants.contains
        ``CertiLean.EndToEnd.dispatcher do
      throwError "the total correctness claim of the root of {goal} is not at the dispatcher"

end CertiLean.Tactic.DecideTests.IntArithDispatcher
