/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide

/-!
# Tests for `certified_decide` on a function with `Int` parameters

`certified_decide` proves `intBelow 2 3 = true`, whose root calls `lean_nat_to_int` on each
literal, then the function `intBelow` of the C file with the two `Int` objects, and releases them
by `lean_dec`. The call graph of the root has a node for `intBelow` whose parameters are small
`Int`s (`Tactic.Certify.LeanScalar.smallInt`, read by `Tactic.Certify.parameterSignatureOf?`):
the `Computes` theorem of the node quantifies `{i : Int // Source.Model.IntSmall i}` for each
parameter, whose argument is the scalar object `lean_box((unsigned)i)`, and applies
`Tactic.Header.NatCompare.computes_intDec_small` at the call of `lean_int_dec_lt`, with the
bounds of its two arguments from the subtypes. At the call of `intBelow` in the root, each
argument is the result of `lean_nat_to_int`, the scalar object of a known `Int`
(`Tactic.Certify.Calls.argumentOf`), whose bound `decide` proves. The proof has the axioms
`propext`, `Classical.choice` and `Quot.sound` only. The goal is an example: the route is general
(every function whose `Int` parameters a root passes the scalar objects of known small `Int`s).

The module of the root and `intBelow` is a candidate of the contract module route
(`Tactic.Certify.ContractModule.candidate`): its bodies call `Int.decLt` and, with count steps
(the `lean_dec` of the two `Int` objects), `lean_nat_to_int`, which that route does not take. The
decision without that route takes the call route at the dispatcher, whose claim the proof uses.
-/

namespace CertiLean.Tactic.DecideTests.IntCallee

open Lean Meta

-- These tests are about proofs from certified C code, so Lean's kernel decision does not run.
set_option certified.kernelShare 0

/-- Whether an integer is below another, in a function of its own: a call of `Int.decLt` on its
two borrowed `Int` parameters. -/
@[noinline] def intBelow (a b : @& Int) : Bool := decide (a < b)

theorem intBelow_two_three : intBelow 2 3 = true := by certified_decide

/-- info: 'CertiLean.Tactic.DecideTests.IntCallee.intBelow_two_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intBelow_two_three

-- The proof uses the total correctness claim of its root, whose `Computes` theorem applies the theorem of
-- the node of `intBelow`; that theorem quantifies small `Int`s and applies the theorem of
-- `lean_int_dec_lt` with the bounds of the subtypes.
run_meta do
  let goal := ``intBelow_two_three
  let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
  let root := goal ++ `certified_decide_1_1
  for used in [root ++ `certified ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of {goal} does not use {used}"
  let node := root ++ `certified ++ `callee ++ ``intBelow ++ `computes
  let .thmInfo computes ← getConstInfo (root ++ `certified ++ `computes)
    | throwError "no Computes theorem of the root of {goal}"
  for used in [node, ``CertiLean.Tactic.Header.NatToInt.computes_natToInt_small,
      ``CertiLean.EndToEnd.dispatcher_taggedDec] do
    unless computes.value.getUsedConstants.contains used do
      throwError "the Computes theorem of the root of {goal} does not use {used}"
  let .thmInfo callee ← getConstInfo node | throwError "no Computes theorem of {node}"
  unless callee.type.getUsedConstants.contains ``CertiLean.Source.Model.IntSmall do
    throwError "the Computes theorem of {node} quantifies no small Int"
  for used in [``CertiLean.Tactic.Header.NatCompare.computes_intDec_small, ``Subtype.property,
      ``CertiLean.Runtime.Header.Inline.castedValue_of_canonical] do
    unless callee.value.getUsedConstants.contains used do
      throwError "the Computes theorem of {node} does not use {used}"

-- The root is a candidate of the contract module route, at the evaluation of its recording under
-- `Config.lp64`; that route rejects it, and the proof above has the claim of the call route.
run_meta do
  let root := ``intBelow_two_three ++ `certified_decide_1_1
  let recording ← CertiLean.Tactic.Certify.evalRecording (root ++ `certified ++ `record)
  let evaluation := CertiLean.EndToEnd.evaluate CertiLean.EndToEnd.Config.lp64 recording
  unless (CertiLean.Tactic.Certify.ContractModule.candidate (some evaluation) root).isSome do
    throwError "{root} is no candidate of the contract module route"

/-- The premise of the node of a small `Int` parameter is satisfiable: `0` is a small `Int`, and
so are the bounds `-2 ^ 31` and `2 ^ 31 - 1`. -/
example : CertiLean.Source.Model.IntSmall 0 ∧ CertiLean.Source.Model.IntSmall (-2 ^ 31) ∧
    CertiLean.Source.Model.IntSmall (2 ^ 31 - 1) := by decide

/-- The input type of the node of `intBelow` is inhabited. -/
example : Nonempty ({i : Int // CertiLean.Source.Model.IntSmall i} ×
    {i : Int // CertiLean.Source.Model.IntSmall i}) :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩)⟩

end CertiLean.Tactic.DecideTests.IntCallee
