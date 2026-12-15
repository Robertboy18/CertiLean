/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the contract route of the `Int` comparisons

The C of a function that compares `Int`s calls the inline `lean_int_dec_eq`, `lean_int_dec_lt` or
`lean_int_dec_le` of `lean.h` (lean.h:2077-2103, 2124-2128), whose slow paths call the runtime
functions `lean_int_big_eq`, `lean_int_big_lt` and `lean_int_big_le`, and whose order branches on
two scalars call `lean_scalar_to_int` (lean.h:1871-1877) and through it `lean_unbox`: the entries
of the contract registry `Contract.registry`. `certilean` certifies such functions on the
contract route (the fragment `contract`): for `intEq` (`a == b` on `Int`), `intLt` (`a < b`),
`intLe` (`a ≤ b`), the instance `instDecidableEqOffset` (the `DecidableEq` of `Int` on a type
defined as `Int`, whose compiled body is the call of `Int.decEq`, as the `DecidableEq` instances of
`Std.Time` are) and the comparison `instOrdOffset._aux_1` of the `Ord` of `Int` on that type (the
calls of `Int.decLt`, then `Int.decEq`, as the `Ord` instances of `Std.Time` are), the generated
theorem `f.certified.refines` is `EndToEnd.ContractCallRefines` over the generated program,
function, declaration and body: claim level 1 under the contract scope, for the runtime
`EndToEnd.contractRuntime` at every entry world and entry heap, from every call world that
extends the entry world where the ghost `MpzGhost.withWord` reads each MPZ object of the source
heap (`MpzTied`).

The program of a function that calls `Int.decLt` or `Int.decLe` is assembled with the LP64 header
(`Closing.Input.inlineClosure` is `false`, the examples below), whose `lean_unbox` is the external
function that the lowered `lean_scalar_to_int` calls (`Contract.IntSlice`); under the
inline-closure header that `lean_unbox` is the header's internal function
(`Contract.NatComparison.UnboxMember`).
-/
namespace CertiLeanTest.Header.IntCompare

/-- `a == b` on `Int`. -/
def intEq (a b : Int) : Bool := a == b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean intEq

/-- The claim of `intEq`: its Clight function refines its body under the contracts. -/
theorem intEq_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines intEq.certified.program intEq.certified.function
      intEq.certified.declaration intEq.certified.code :=
  intEq.certified.refines

/-- `a < b` on `Int`. -/
def intLt (a b : Int) : Bool := decide (a < b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean intLt

/-- The claim of `intLt`: its Clight function refines its body under the contracts. -/
theorem intLt_contractCallRefines :
    CertiLean.EndToEnd.ContractCallRefines intLt.certified.program intLt.certified.function
      intLt.certified.declaration intLt.certified.code :=
  intLt.certified.refines

/-- The program of `intLt` is assembled with the LP64 header. -/
example : intLt.certified.input.inlineClosure = false := rfl

/-- `a ≤ b` on `Int`. -/
def intLe (a b : Int) : Bool := decide (a ≤ b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean intLe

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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instOrdOffset._aux_1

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
