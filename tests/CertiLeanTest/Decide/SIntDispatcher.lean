/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on `Int8`, `Int16` and `Int32` bounds at the dispatcher

`certified_decide` proves `Int8.minValue.toInt < 0`, `Int16.minValue.toInt ≤ Int8.minValue.toInt`
and `Int16.maxValue.toInt ≤ Int32.maxValue.toInt`, whose roots call `lean_int8_of_nat`,
`lean_int16_of_nat` or `lean_int32_of_nat` on a tagged `Nat`, negate the result for a minimum,
convert it to an `Int` by `lean_int8_to_int`, `lean_int16_to_int` or `lean_int32_to_int`, then call
`lean_int_dec_lt` or `lean_int_dec_le` (the first after `lean_nat_to_int` on `0`). `certify`
evaluates them under the inline-closure header (`Config.lp64InlineClosure`): the lowering defines
the `ofNat` conversions by their bodies (`ToClight.intOfNatBodies`,
`EmitC.OfNatClight.intDefinition`), it defines the `toInt` conversions by their bodies
(`ToClight.toIntBodies`, `EmitC.IntArithClight.toIntDefinition` at `EmitC.IntArithClight.Signed`),
with `lean_int64_to_int`, and it declares the large branches `lean_int8_of_big_int` to
`lean_int32_of_big_int` of the `ofNat` conversions (`ToClight.intBigKinds`,
`ToClight.intBigDefinitions`, `EmitC.OfNatClight.intBigExternal`; both in
`ToClight.signedDefinitions`), big-number functions of `lean.h` that the dispatcher has no
call of (`EndToEnd.bignumName`). The roots are certified with total correctness at the dispatcher of their
programs on the call route (`Tactic.Certify.Calls.dispatcherNodes`): the `Computes` theorem of each
root applies `Tactic.Header.IntArith.computes_intOfNat_small` at each call of `lean_intN_of_nat`,
`Tactic.Header.IntArith.computes_intToInt` at each call of `lean_intN_to_int` and
`Tactic.Header.NatCompare.computes_intDec_small` at the comparison. These instantiate every premise
of the two rows at the programs of the roots: the call targets of the adapted `lean_is_scalar`, of
the `lean_unbox` of the inline-closure header, of `lean_int64_to_int` and of `lean_box`, the
distinct parameter and locals, the equation of the two `lean_object *` types (`boxPointer`), the
`lean_is_scalar` layer of the dispatcher and the bound `n < 2 ^ 63` of each `Nat`, so the premises
are satisfiable. Each proof has the axioms `propext`, `Classical.choice` and `Quot.sound` only. The
goals are examples: the rows are general (every program and runtime with these call targets and
layer, every value of the three types for `computes_intToInt`).
-/

namespace CertiLean.Tactic.DecideTests.SIntDispatcher

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

theorem int8_min_lt : Int8.minValue.toInt < 0 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.SIntDispatcher.int8_min_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms int8_min_lt

theorem int16_min_le : Int16.minValue.toInt ≤ Int8.minValue.toInt := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.SIntDispatcher.int16_min_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms int16_min_le

theorem int32_max_le : Int16.maxValue.toInt ≤ Int32.maxValue.toInt := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.SIntDispatcher.int32_max_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms int32_max_le

-- The proof of each goal uses the total correctness claim of its root at the dispatcher, whose `Computes`
-- theorem applies the rows of `lean_intN_of_nat` and `lean_intN_to_int` and that of the
-- comparison, with call targets in the inline-closure header.
run_meta do
  for goal in [``int8_min_lt, ``int16_min_le, ``int32_max_le] do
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
    for used in [``CertiLean.Tactic.Header.IntArith.computes_intOfNat_small,
        ``CertiLean.Tactic.Header.IntArith.computes_intToInt,
        ``CertiLean.Tactic.Header.NatCompare.computes_intDec_small,
        ``CertiLean.EndToEnd.Closing.Input.inlineHeader_mem, ``CertiLean.EndToEnd.dispatcher] do
      unless computes.value.getUsedConstants.contains used do
        throwError "the Computes theorem of the root of {goal} does not use {used}"
    unless (← inferType (mkConst (root ++ `certified ++ `total))).getUsedConstants.contains
        ``CertiLean.EndToEnd.dispatcher do
      throwError "the total correctness claim of the root of {goal} is not at the dispatcher"

end CertiLean.Tactic.DecideTests.SIntDispatcher
