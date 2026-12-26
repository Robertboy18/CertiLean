/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for the contract module route with checked drops, the Nat and the `Int` arithmetic

A module with checked drops whose bodies call both the Nat arithmetic and the `Int` arithmetic,
without tables of statics, takes the claim
`Closing.Input.CountedDropsNatIntArithModuleCallRefines`: a body may drop the result of a call of
another member (`sleL` drops the two integers of its calls of `toIntL`), also below a caller
with scalar parameters (`le8`, the shape of `Int8.decLe._aux_1`). With calls of the table of
the exported `Nat` runtime functions (`Nat.pow`) the claim is
`Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` (`toIntP`, and `BitVec.toInt` and
`BitVec.slt` of the core library, whose body drops the two results of its calls of
`BitVec.toInt`). Each claim here is one example; the theorems behind them hold for every program
and every module the route accepts. `toIntL` alone keeps the claim of the route with tables
(`CountedDropsNatIntArithTablesModuleCallRefines`), and the counted route handles the call of `Int.natAbs` in
`absL`.
-/

namespace CertiLeanTest.Certify.NatIntDrops

/-- The two's complement value of `x` modulo `m`, the shape of `BitVec.toInt` at `m = 2 ^ n`. -/
def toIntL (m x : Nat) : Int := if 2 * x < m then (x : Int) else (x : Int) - (m : Int)

/-- The signed comparison by `toIntL`, the shape of `BitVec.sle`. -/
def sleL (m x y : Nat) : Bool := decide (toIntL m x ≤ toIntL m y)

/-- `toIntL` at the power `2 ^ n`, a call of `Nat.pow` of the table. -/
def toIntP (n x : Nat) : Int :=
  if 2 * x < 2 ^ n then (x : Int) else (x : Int) - ((2 ^ n : Nat) : Int)

/-- The comparison of the absolute value by `toIntL` after a call of `Int.natAbs`. -/
def absL (m x y : Nat) : Bool := decide ((toIntL m x).natAbs ≤ y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toIntL

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sleL

/-- The claim of `sleL` at its module `[sleL, toIntL]`: from big arguments at the parameters that
the bodies drop, its Clight function refines its body under the counts of the heap and the tie,
over the contracts of the Nat and the `Int` arithmetic. -/
theorem sleL_countedDropsNatIntArithModuleCallRefines :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines
      sleL.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [sleL.certified.input, sleL.certified.callee.CertiLeanTest.Certify.NatIntDrops.toIntL.input])
      sleL.certified.function sleL.certified.declaration sleL.certified.code :=
  sleL.certified.refines

/-- The shape of `Int8.decLe._aux_1` at `sleL`: the values of two bytes (`UInt8.toNat`, the table
body of `lean_uint8_to_nat`). Its module `[le8, sleL, toIntL]` has count steps and calls
`Int.ofNat`, and the call route does not take it (`sleL` has no scalar signature), so it stays
under `Config.lp64` for its `Nat` comparison. -/
def le8 (a b : UInt8) : Bool := sleL 256 a.toNat b.toNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean le8

/-- The claim of `le8` at its module `[le8, sleL, toIntL]`: at the scalar entry of `le8`, the
claim of the route from the initial runs (`CountedDropsNatIntArithModuleInitialRuns`). -/
example :
    CertiLean.EndToEnd.ScalarEntry le8.certified.declaration
      (CertiLean.EndToEnd.CountedDropsNatIntArithModuleInitialRuns le8.certified.program
        (List.map CertiLean.EndToEnd.Closing.Input.declaration
          [le8.certified.input, le8.certified.callee.CertiLeanTest.Certify.NatIntDrops.sleL.input,
            le8.certified.callee.CertiLeanTest.Certify.NatIntDrops.toIntL.input])
        le8.certified.function le8.certified.declaration le8.certified.code) :=
  le8.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toIntP

/-- The claim of `toIntP` at its module `[toIntP]`, as for `sleL`, at the source model with the
calls of the table, over the contracts of the table too. -/
theorem toIntP_countedDropsNatCallIntArithModuleCallRefines :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines
      toIntP.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [toIntP.certified.input])
      toIntP.certified.function toIntP.certified.declaration toIntP.certified.code :=
  toIntP.certified.refines

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.NatIntDrops.absL (witness hole, without node checks): let _x.13 := CertiLeanTest.Certify.NatIntDrops.toIntL m.10 x.11; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: drops: a `let` whose local a body drops or passes to a call of the module calls a ground static or a closed term that the body reads (`warmBigLetsModule`)
-/
#guard_msgs (drop warning, all) in
certilean_before_passes absL

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean absL
example := (absL.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith.family.entries ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family.entries))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean BitVec.toInt

/-- The claim of `BitVec.toInt` at its module `[BitVec.toInt]`, as for `toIntP`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines
      BitVec.toInt.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [BitVec.toInt.certified.input])
      BitVec.toInt.certified.function BitVec.toInt.certified.declaration BitVec.toInt.certified.code :=
  BitVec.toInt.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean BitVec.slt

/-- The claim of `BitVec.slt` at its module `[BitVec.slt, BitVec.toInt]`, as for `toIntP`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines
      BitVec.slt.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [BitVec.slt.certified.input, BitVec.slt.certified.callee.BitVec.toInt.input])
      BitVec.slt.certified.function BitVec.slt.certified.declaration BitVec.slt.certified.code :=
  BitVec.slt.certified.refines

end CertiLeanTest.Certify.NatIntDrops
