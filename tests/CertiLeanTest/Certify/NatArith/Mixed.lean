/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for calls of the Nat arithmetic beside `Int` conversions and other tables

`natAbsOf` (`i.natAbs`) calls `Int.natAbs`, whose `lean_nat_abs` has a Clight1 body
(`NatAbsClight`): it converts a negative integer negated by `lean_int_neg`, and a nonnegative one
after one more reference (`lean_inc`), by `lean_int_to_nat`, whose slow path is the contract of
`lean_big_int_to_nat`; the increment needs the counts of the heap, so its claim is
`EndToEnd.CountedNatAbsCallRefines`, under `WithCounts 0` of the tie. It is one example of the
route: every body whose holes call `Int.natAbs` takes it at the LP64 header
(`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked`). `natAbsToInt`
(`Int.ofNat i.natAbs`) calls `Int.ofNat` as well: its claim is the same, by
`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_withInt`, the fresh MPZ object of
`lean_big_size_t_to_int` with the count one.

`modToInt` (`Int.ofNat (n % 10 ^ 9)` with the literal, the shape of
`Std.Time.Nanosecond.instOfNatOrdinal`) calls `Nat.mod` and then `Int.ofNat` on the remainder: its
claim is `EndToEnd.CountedNatArithCallRefines`, by
`Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt`, for every body whose holes call
the Nat arithmetic and `Int.ofNat`. `powToInt` (`Int.ofNat (x ^ y)`) calls `Nat.pow` and then
`Int.ofNat`. The counted route handles the exported operation and the conversion in one body.

`allOnesOf` (`2 ^ n - 1`), `lcmOf` (`m * n / Nat.gcd m n`), `coprimeOf` (`Nat.gcd m n == 1`),
`shlMod` (`(a <<< s) % n`) and `uaddOverflowOf` (`decide (x + y ≥ 2 ^ w)`), the shapes of
`BitVec.allOnes`, `Nat.lcm`, `Nat.instDecidableCoprime`, `Fin.shiftLeft` and
`BitVec.uaddOverflow`, mix the operations of the table of the exported `Nat` runtime functions
(`NatArith.External`) with the Nat arithmetic or the comparisons
of the registry and decrement their temporaries: the contract module route takes them with drops,
the contracts of the table as external calls (`NatExternal.extend`) and the claim
`Closing.Input.CountedDropsNatCallModuleCallRefines`. They are examples of
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, which holds for every
program and every module.
-/

namespace CertiLeanTest.Certify.NatArith

/-- The absolute value of an integer as a natural: its compiled body is the call of
`Int.natAbs`. -/
def natAbsOf (i : Int) : Nat := i.natAbs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natAbsOf

/-- The claim of `natAbsOf`: the body refines under the counts of the heap and the tie, with
`lean_nat_abs`, `lean_int_neg`, `lean_int_to_nat` and `lean_big_int_to_nat`. -/
theorem natAbsOf_countedNatAbsCallRefines :
    CertiLean.EndToEnd.CountedNatAbsCallRefines natAbsOf.certified.program
      natAbsOf.certified.function natAbsOf.certified.declaration natAbsOf.certified.code :=
  natAbsOf.certified.refines

/-- The absolute value of an integer as an integer: its compiled body calls `Int.natAbs` and then
`Int.ofNat` on the natural, as `Int.Internal.Linear.abs` and `Std.Time.Internal.UnitVal.abs`
do. -/
def natAbsToInt (i : Int) : Int := Int.ofNat i.natAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natAbsToInt

/-- The claim of `natAbsToInt`: as for `natAbsOf`, with `lean_nat_to_int` and the contract of
`lean_big_size_t_to_int`, whose fresh MPZ object has the count one. -/
theorem natAbsToInt_countedNatAbsCallRefines :
    CertiLean.EndToEnd.CountedNatAbsCallRefines natAbsToInt.certified.program
      natAbsToInt.certified.function natAbsToInt.certified.declaration natAbsToInt.certified.code :=
  natAbsToInt.certified.refines

/-- The remainder of a natural modulo `10 ^ 9` as an integer: its compiled body calls `Nat.mod` and
then `Int.ofNat` on the remainder, as `Std.Time.Nanosecond.instOfNatOrdinal` does. -/
def modToInt (n : Nat) : Int := Int.ofNat (n % 1000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean modToInt

/-- The claim of `modToInt`: the body refines under the counts of the heap and the tie, with
`lean_nat_mod`, `lean_nat_to_int` and the contract of `lean_big_size_t_to_int`. -/
theorem modToInt_countedNatArithCallRefines :
    CertiLean.EndToEnd.CountedNatArithCallRefines modToInt.certified.program
      modToInt.certified.function modToInt.certified.declaration modToInt.certified.code :=
  modToInt.certified.refines

/-- The conversion to `Int` of a natural power returned by `Nat.pow`. -/
def powToInt (x y : Nat) : Int := Int.ofNat (x ^ y)

/--
error: certilean: G (residual): callee: the array route with the calls of the exported `Nat`
runtime functions: the search with node checks under BodyProfile.natCall leaves 1 hole (witness
arrayCall (hole)): let _x.4 := Int.ofNat _uniq.3
-/
#guard_msgs (drop warning, all) in
certilean_before_passes powToInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powToInt
example := (powToInt.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) false
    CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry)

/-- `2 ^ n - 1`, the shape of `BitVec.allOnes`: its compiled body calls `Nat.pow`, an operation of
the table of the exported `Nat` runtime functions, then `Nat.sub` of the Nat arithmetic of
`lean.h` on the power, which it decrements. -/
def allOnesOf (n : Nat) : Nat := 2 ^ n - 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allOnesOf

/-- The claim of `allOnesOf` at its module `[allOnesOf]`: from arguments that are big numbers at the
parameters that the body drops, its Clight function refines its body under the counts of the heap
and the tie, at the source model with the calls of the table, over the contracts of the Nat
arithmetic and of the table. -/
theorem allOnesOf_countedDropsNatCallModuleCallRefines :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      allOnesOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [allOnesOf.certified.input])
      allOnesOf.certified.function allOnesOf.certified.declaration allOnesOf.certified.code :=
  allOnesOf.certified.refines

/-- The shape of `Nat.lcm`: `Nat.mul` and `Nat.div` of the Nat arithmetic and `Nat.gcd` of the
table, with the product and the divisor decremented. -/
def lcmOf (m n : Nat) : Nat := m * n / Nat.gcd m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lcmOf

/-- The claim of `lcmOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      lcmOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [lcmOf.certified.input])
      lcmOf.certified.function lcmOf.certified.declaration lcmOf.certified.code :=
  lcmOf.certified.refines

/-- The shape of `Nat.instDecidableCoprime`: `Nat.gcd` of the table, then the comparison `Nat.beq`
of the registry on the divisor, which it decrements. -/
def coprimeOf (m n : Nat) : Bool := Nat.gcd m n == 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean coprimeOf

/-- The claim of `coprimeOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      coprimeOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [coprimeOf.certified.input])
      coprimeOf.certified.function coprimeOf.certified.declaration coprimeOf.certified.code :=
  coprimeOf.certified.refines

/-- The shape of `Fin.shiftLeft`: `Nat.shiftLeft` of the table, then `Nat.mod` of the Nat
arithmetic on the shifted number, which it decrements. -/
def shlMod (n a s : Nat) : Nat := (a <<< s) % n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shlMod

/-- The claim of `shlMod`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      shlMod.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [shlMod.certified.input])
      shlMod.certified.function shlMod.certified.declaration shlMod.certified.code :=
  shlMod.certified.refines

/-- The shape of `BitVec.uaddOverflow`: `Nat.add` of the Nat arithmetic and `Nat.pow` of the table,
then the comparison `Nat.decLe` of the registry on both, which it decrements. -/
def uaddOverflowOf (w x y : Nat) : Bool := decide (x + y ≥ 2 ^ w)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean uaddOverflowOf

/-- The claim of `uaddOverflowOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      uaddOverflowOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [uaddOverflowOf.certified.input])
      uaddOverflowOf.certified.function uaddOverflowOf.certified.declaration
      uaddOverflowOf.certified.code :=
  uaddOverflowOf.certified.refines

end CertiLeanTest.Certify.NatArith
