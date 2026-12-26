/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The module route with the calls of `Int.natAbs` at empty tables

Without the extraction of closed terms (as certify compiles the bodies of the functions of other
modules that it links), the body of `Int.toNat` (`toNatL` below) compares its argument with
`Int.ofNat 0`, releases that number and calls `Int.natAbs`: it reads no ground static and no
closed term. A declaration that calls it, `leToNat` (as `Std.Time.Internal.Bounded.LE.toNat`) or
`subToNat` (`Int.sub`, as `Int.add_of_le`), takes the contract module route with `toNatL` as a
member and both tables empty: `f.certified.refines` is
`EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines` (with `Int.ofNat` and without the
`Int` arithmetic) or `EndToEnd.CountedDropsNatAbsTablesModuleCallRefines` (with `Int.sub`), from
the theorems of `CertiLean/Contract/Rows/Nat/AbsNatArithTables.lean` and
`CertiLean/Contract/Rows/Nat/AbsDropsTables.lean`. These are examples: the route takes every such
module. For `toNatL` alone, `ContractModule.moduleAlone` requires a ground static or a closed
term. The counted route certifies it with both tables empty.
-/

set_option compiler.extract_closed false

namespace CertiLeanTest.Certify.NatAbsEmptyTables

/-- The body of `Int.toNat`: a natural number as itself, a negative number as `0`. -/
def toNatL : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

/-- `toNatL` at its argument, as `Std.Time.Internal.Bounded.LE.toNat`. -/
def leToNat (n : Int) : Nat := toNatL n

/-- `toNatL` at a difference, as `Int.add_of_le`. -/
def subToNat (a b : Int) : Nat := toNatL (b - a)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.NatAbsEmptyTables.toNatL (witness value (hole), without node checks): let intZero.3 := Int.ofNat _uniq.2; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes toNatL

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toNatL
example := (toNatL.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives) false
    (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry ++
      CertiLean.CompCert.V318.Concrete.Runtime.Contract.layerRegistry))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leToNat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subToNat

/-- The claim of `subToNat`, with `Int.sub` beside `Int.natAbs`, over the module of its definition
and `toNatL` at the empty tables. -/
example (value : Lean.Name → CertiLean.Runtime.Value) :
    CertiLean.EndToEnd.CountedDropsNatAbsTablesModuleCallRefines subToNat.certified.program
      [subToNat.certified.input,
        subToNat.certified.callee.CertiLeanTest.Certify.NatAbsEmptyTables.toNatL.input] [] [] value
      (List.map CertiLean.EndToEnd.Closing.Input.declaration
        [subToNat.certified.input,
          subToNat.certified.callee.CertiLeanTest.Certify.NatAbsEmptyTables.toNatL.input])
      subToNat.certified.function subToNat.certified.declaration subToNat.certified.code :=
  subToNat.certified.refines value nofun

/-- The claim of `leToNat`, with `Int.ofNat` and without the `Int` arithmetic, at the empty
tables. -/
example := (leToNat.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines leToNat.certified.program _
    [] [] value _ leToNat.certified.function leToNat.certified.declaration leToNat.certified.code)

end CertiLeanTest.Certify.NatAbsEmptyTables
