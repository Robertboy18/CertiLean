/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Decide

/-!
# Tests for `certified_decide` on a function with `Int` parameters

`certified_decide` proves `intBelow 2 3 = true`, whose root calls `lean_nat_to_int` on each
literal, then the function `intBelow` of the C file with the two `Int` objects, and releases them
by `lean_dec`. The call graph of the root has a node for `intBelow` whose parameters are small
`Int`s (`Tactic.Codegen.LeanScalar.smallInt`, read by `Tactic.Codegen.parameterSignatureOf?`):
the `Computes` theorem of the node quantifies `{i : Int // Source.Model.IntSmall i}` for each
parameter, whose argument is the scalar object `lean_box((unsigned)i)`, and applies
`Tactic.Header.NatCompare.computes_intDec_small` at the call of `lean_int_dec_lt`, with the
bounds of its two arguments from the subtypes. At the call of `intBelow` in the root, each
argument is the result of `lean_nat_to_int`, the scalar object of a known `Int`
(`Tactic.Codegen.Calls.argumentOf`), whose bound `decide` proves. The proof has the axioms
`propext`, `Classical.choice` and `Quot.sound` only. The goal is an example: the route is general
(every function whose `Int` parameters a root passes the scalar objects of known small `Int`s).
-/

namespace LeanCodegen.Tactic.DecideTests.IntCallee

open Lean Meta

/-- Whether an integer is below another, in a function of its own: a call of `Int.decLt` on its
two borrowed `Int` parameters. -/
@[noinline] def intBelow (a b : @& Int) : Bool := decide (a < b)

theorem intBelow_two_three : intBelow 2 3 = true := by certified_decide

/-- info: 'LeanCodegen.Tactic.DecideTests.IntCallee.intBelow_two_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intBelow_two_three

-- The proof uses the level-(3) claim of its root, whose `Computes` theorem applies the theorem of
-- the node of `intBelow`; that theorem quantifies small `Int`s and applies the theorem of
-- `lean_int_dec_lt` with the bounds of the subtypes.
run_meta do
  let goal := ``intBelow_two_three
  let .thmInfo info ← getConstInfo goal | throwError "{goal} is not a theorem"
  let root := goal ++ `certified_decide_1_1
  for used in [root ++ `codegen ++ `total, root ++ `observed] do
    unless info.value.getUsedConstants.contains used do
      throwError "the proof of {goal} does not use {used}"
  let node := root ++ `codegen ++ `callee ++ ``intBelow ++ `computes
  let .thmInfo computes ← getConstInfo (root ++ `codegen ++ `computes)
    | throwError "no Computes theorem of the root of {goal}"
  for used in [node, ``LeanCodegen.Tactic.Header.NatToInt.computes_natToInt_small,
      ``LeanCodegen.EndToEnd.dispatcher_taggedDec] do
    unless computes.value.getUsedConstants.contains used do
      throwError "the Computes theorem of the root of {goal} does not use {used}"
  let .thmInfo callee ← getConstInfo node | throwError "no Computes theorem of {node}"
  unless callee.type.getUsedConstants.contains ``LeanCodegen.Source.Model.IntSmall do
    throwError "the Computes theorem of {node} quantifies no small Int"
  for used in [``LeanCodegen.Tactic.Header.NatCompare.computes_intDec_small, ``Subtype.property,
      ``LeanCodegen.Runtime.Header.Inline.castedValue_of_canonical] do
    unless callee.value.getUsedConstants.contains used do
      throwError "the Computes theorem of {node} does not use {used}"

/-- The premise of the node of a small `Int` parameter is satisfiable: `0` is a small `Int`, and
so are the bounds `-2 ^ 31` and `2 ^ 31 - 1`. -/
example : LeanCodegen.Source.Model.IntSmall 0 ∧ LeanCodegen.Source.Model.IntSmall (-2 ^ 31) ∧
    LeanCodegen.Source.Model.IntSmall (2 ^ 31 - 1) := by decide

/-- The input type of the node of `intBelow` is inhabited. -/
example : Nonempty ({i : Int // LeanCodegen.Source.Model.IntSmall i} ×
    {i : Int // LeanCodegen.Source.Model.IntSmall i}) :=
  ⟨(⟨0, by decide⟩, ⟨0, by decide⟩)⟩

end LeanCodegen.Tactic.DecideTests.IntCallee
