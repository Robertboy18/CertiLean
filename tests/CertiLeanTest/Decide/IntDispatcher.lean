/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on `Int` comparisons at the dispatcher

`certified_decide` proves `(1 : Int) ≠ 0` (the statement of `Int.one_ne_zero`,
Init/Data/Int/Order.lean:148, a goal of the toolchain corpus), `(2 : Int) < 3` and `(2 : Int) ≤ 2`,
whose roots call `lean_nat_to_int` and `lean_int_dec_eq`, `lean_int_dec_lt` or
`lean_int_dec_le`, and release their `Int` objects by `lean_dec`. `certify` evaluates them under
the inline-closure header (`Config.lp64InlineClosure`), whose `lean_unbox` is an internal
function, and certifies the roots with total correctness at the dispatcher of their programs on the call
route (`Tactic.Certify.Calls.dispatcherNodes`, `Calls.dispatcherTotal`): the `Computes` theorem of
each root applies `Tactic.Header.NatToInt.computes_natToInt_small` and
`Tactic.Header.NatCompare.computes_intDec_small` at its call nodes, with call targets in the
inline-closure header (`EndToEnd.Closing.Input.inlineHeader_mem`), and `EndToEnd.dispatcher_taggedDec`
at its calls of `lean_dec`; its total takes the externals of the dispatcher
(`EndToEnd.functional_of_mem_dispatcherAllowed`). These instantiate every premise of those
theorems at the programs of the roots. Each proof has the axioms `propext`, `Classical.choice` and
`Quot.sound` only. The goals are examples: the route is general (every root under the
inline-closure header whose lowered file defines these functions).
-/

namespace CertiLean.Tactic.DecideTests.IntDispatcher

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

theorem one_ne_zero : (1 : Int) ≠ 0 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntDispatcher.one_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_ne_zero

theorem two_lt_three : (2 : Int) < 3 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntDispatcher.two_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_lt_three

theorem two_le_two : (2 : Int) ≤ 2 := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntDispatcher.two_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_le_two

-- The proof of each goal uses the total correctness claim of its root at the dispatcher, whose `Computes`
-- theorem applies the theorems of `lean_nat_to_int`, of the comparison and of `lean_dec`, with a
-- call target in the inline-closure header, and whose closed checks compare the identifiers as
-- numbers (`callsClosedCheck_of_key`, `calledExternalsCheck_of_key`, `lookup_of_lookupKey`).
run_meta do
  for goal in [``one_ne_zero, ``two_lt_three, ``two_le_two] do
    let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
    let root := goal ++ `certified_decide_1_1
    for used in [root ++ `certified ++ `total, root ++ `observed] do
      unless info.value.getUsedConstants.contains used do
        throwError "the proof of {goal} does not use {used}"
    let .thmInfo total ← getConstInfo (root ++ `certified ++ `total)
      | throwError "no total correctness claim of the root of {goal}"
    for used in [root ++ `certified ++ `computes,
        ``CertiLean.Tactic.Header.totalCorrect_of_computes_calledExternalsCheck,
        ``CertiLean.EndToEnd.functional_of_mem_dispatcherAllowed,
        ``CertiLean.Source.Claim.callsClosedCheck_of_key,
        ``CertiLean.Source.Claim.calledExternalsCheck_of_key,
        ``CertiLean.Source.Claim.lookup_of_lookupKey] do
      unless total.value.getUsedConstants.contains used do
        throwError "the total correctness claim of the root of {goal} does not use {used}"
    let .thmInfo computes ← getConstInfo (root ++ `certified ++ `computes)
      | throwError "no Computes theorem of the root of {goal}"
    for used in [``CertiLean.Tactic.Header.NatToInt.computes_natToInt_small,
        ``CertiLean.Tactic.Header.NatCompare.computes_intDec_small,
        ``CertiLean.EndToEnd.Closing.Input.inlineHeader_mem,
        ``CertiLean.EndToEnd.dispatcher_taggedDec, ``CertiLean.EndToEnd.dispatcher] do
      unless computes.value.getUsedConstants.contains used do
        throwError "the Computes theorem of the root of {goal} does not use {used}"
    unless (← inferType (mkConst (root ++ `certified ++ `total))).getUsedConstants.contains
        ``CertiLean.EndToEnd.dispatcher do
      throwError "the total correctness claim of the root of {goal} is not at the dispatcher"

/-- The externals of the dispatcher, without big-number functions, are payload, release or
big-number externals (`EndToEnd.functional_of_mem_dispatcherAllowed` at `bignums = []`). -/
example : ∀ external ∈ CertiLean.EndToEnd.dispatcherExternals ++ [],
    CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime.Payload external ∨
      CertiLean.EndToEnd.ReleaseExternal external ∨
      CertiLean.EndToEnd.BignumExternal external :=
  CertiLean.EndToEnd.functional_of_mem_dispatcherAllowed rfl

end CertiLean.Tactic.DecideTests.IntDispatcher
