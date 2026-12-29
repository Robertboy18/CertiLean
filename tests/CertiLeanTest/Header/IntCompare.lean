/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.CheckContract

/-!
# Integer comparison certificates

For the three Boolean comparisons, check the default dispatcher theorem on
pairs of small signed integers and the numeric theorem on arbitrary integers.
Then request the LP64 contract for those same
functions. The contract covers the slow paths through the big-integer runtime
under `MpzTied`, with an external `lean_unbox` for order comparisons. The
`Offset` instances exercise contract selection through a type alias.
-/
namespace CertiLeanTest.Header.IntCompare

open Lean Elab Command

/-- Check the dispatcher's exact source function and input domain. Restore the
environment so the contract can use the same declaration and certificate names. -/
local elab "check_int_total " id:ident : command => do
  let saved ← getEnv
  try
    let cert ← CertiLean.Tactic.Certify.certifyCommand (← `(certilean $id))
    let some total := cert.total? | throwError "missing comparison total"
    let #[(wide, _)] := cert.extraTotals | throwError "missing full-width comparison"
    liftTermElabM do
      -- Keep the dispatcher statement below, and check the second theorem on arbitrary integers.
      Meta.forallTelescope (← getConstInfo wide).type fun args body => do
        let (``CertiLean.EmitC.BinaryTest.Computes, #[ty, _, _, codec, a, b, answer]) := body.getAppFnArgs
          | throwError "unexpected comparison statement {body}"
        let source ← Term.elabTerm id none
        unless ty.isConstOf ``Int && codec.isConstOf ``CertiLean.Tactic.Header.Inline.Numbers.int &&
            args.size == 2 && args[0]! == a && args[1]! == b &&
            (← Meta.isDefEq answer (mkApp2 source a b)) do
          throwError "expected both source operands in {body}"
      let type := (← getConstInfo total).type
      let expected ← Term.elabTerm (← `(fun a : Subtype CertiLean.Source.Model.IntSmall ×
          Subtype CertiLean.Source.Model.IntSmall => $id a.1.val a.2.val)) none
      let (``CertiLean.Source.Claim.TotalCorrect, #[_, _, _, _, _, system, _, _, source]) :=
        type.getAppFnArgs | throwError "expected total correctness, got {type}"
      let (``CertiLean.Source.Claim.clightSystem, #[_, runtime, _]) := system.getAppFnArgs
        | throwError "expected a Clight system, got {system}"
      unless runtime.isAppOf ``CertiLean.EndToEnd.dispatcher && (← Meta.isDefEq source expected) do
        throwError "unexpected comparison total {type}"
  finally
    setEnv saved

/-- `a == b` on `Int`. -/
def intEq (a b : Int) : Bool := a == b

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_int_total intEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract intEq

/-- The claim of `intEq`: its Clight function refines its body under the contracts. -/
theorem intEq_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines intEq.certified.program intEq.certified.function
      intEq.certified.declaration intEq.certified.code :=
  intEq.certified.refines

/-- `a < b` on `Int`. -/
def intLt (a b : Int) : Bool := decide (a < b)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_int_total intLt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract intLt

/-- The claim of `intLt`: its Clight function refines its body under the contracts. -/
theorem intLt_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines intLt.certified.program intLt.certified.function
      intLt.certified.declaration intLt.certified.code :=
  intLt.certified.refines

/-- The program of `intLt` is assembled with the LP64 header. -/
example : intLt.certified.input.inlineClosure = false := rfl

/-- `a ≤ b` on `Int`. -/
def intLe (a b : Int) : Bool := decide (a ≤ b)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_int_total intLe

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract intLe

/-- The claim of `intLe`: its Clight function refines its body under the contracts. -/
theorem intLe_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines intLe.certified.program intLe.certified.function
      intLe.certified.declaration intLe.certified.code :=
  intLe.certified.refines

/-- The program of `intLe` is assembled with the LP64 header. -/
example : intLe.certified.input.inlineClosure = false := rfl

/-- An `Int` under another name, with the order of `Int`, as `Std.Time.Year.Offset` is. -/
def Offset : Type := Int
deriving LE, LT

/-- The `DecidableEq` of `Int` on `Offset`: its compiled body is the call of `Int.decEq`. -/
instance instDecidableEqOffset : DecidableEq Offset := inferInstanceAs (DecidableEq Int)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqOffset

/-- The claim of `instDecidableEqOffset`: its Clight function refines its body under the
contracts. -/
theorem instDecidableEqOffset_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines instDecidableEqOffset.certified.program
      instDecidableEqOffset.certified.function instDecidableEqOffset.certified.declaration
      instDecidableEqOffset.certified.code :=
  instDecidableEqOffset.certified.refines

/-- The `Ord` of `Int` on `Offset`: its comparison `instOrdOffset._aux_1` calls `Int.decLt`, then
`Int.decEq`. -/
instance instOrdOffset : Ord Offset := inferInstanceAs (Ord Int)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instOrdOffset._aux_1
#assert_axioms instOrdOffset._aux_1.certified.refines instOrdOffset._aux_1.certified.total

/-- The claim of `instOrdOffset._aux_1`: its Clight function refines its body under the
contracts. -/
theorem instOrdOffset_aux_1_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines instOrdOffset._aux_1.certified.program
      instOrdOffset._aux_1.certified.function instOrdOffset._aux_1.certified.declaration
      instOrdOffset._aux_1.certified.code :=
  instOrdOffset._aux_1.certified.refines

/-- The program of `instOrdOffset._aux_1` is assembled with the LP64 header. -/
example : instOrdOffset._aux_1.certified.input.inlineClosure = false := rfl

#print axioms intEq_contractCallRefines
#print axioms intLt_contractCallRefines
#print axioms intLe_contractCallRefines
#print axioms instDecidableEqOffset_contractCallRefines
#print axioms instOrdOffset_aux_1_contractCallRefines

end CertiLeanTest.Header.IntCompare
