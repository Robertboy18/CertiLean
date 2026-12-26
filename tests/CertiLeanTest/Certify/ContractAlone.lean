/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.CheckContract
import CertiLeanTest.Certify.EarlierDecision

/-!
# Single declarations that release `Nat` temporaries on the contract module route

`addMod a b n := (a + b) % n` is the body of `Fin.add`:

```
let _x.4 := Nat.add a b; let _x.5 := Nat.mod _x.4 n; dec _x.4; return _x.5
```

It calls no other definition and not itself, and it releases the result of `Nat.add` (a
nonpersistent `dec` of an owned `Nat`), so it fails `ContractLine.checkCounted [] []`. The contract
module route takes it as the module of its definition alone (`ContractModule.moduleAlone`):
`addMod.certified.refines` is `EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` over
`[addMod]`, from `Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`, the
claim of the route with drops and the Nat arithmetic of `lean.h`. It is one example: the route
takes every single declaration whose body passes `ContractLine.checkCountedWith true [] []` and
whose `let`s pass `countedBigLetsModule` at `bigResultNames`. `isEmptyRange`, a comparison of the
result of `Nat.sub` that it releases, is another.

`isAscii` and the derived `DecidableEq` of an enumeration release `Nat` temporaries too, but the
route selection (`Verdict.routeFlagsWithRoots`) gives them to other routes, which keep them: `isAscii` to
the covered contract route (`EndToEnd.CoveredContractCallRefines`), the instance to the call route
at the dispatcher with its total correctness claim (`computes`).

`ofFinAtLeast`, the body of `Std.Time.Internal.Bounded.LE.ofFin'`, compares its arguments,
passes one of them to `Int.ofNat` and releases the other: the route takes it with
`lean_nat_to_int` in its function map, at the same claim (with an empty selection of Nat
operations).

`reprPlus` stays rejected: it releases the result of `Nat.repr`, a string, which is not a big
number, so its `let` fails `countedBigLetsModule` and the route does not take it.

`ofNatSub` (`Int.ofNat x - b`) and `ofNatAdd` release an `Int` temporary and call the `Int`
arithmetic of `lean.h` whose calls build their results: the route takes each alone at the claim with
the `Int` arithmetic, `EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked`, with
`lean_nat_to_int` and the kinds `Int.sub` or `Int.add` in the function map. So does `intSubLt`
(`decide (a - b < b)` in `Int`), whose `Int.decLt` is a comparison of the contract registry.
`ofNatLt` (`decide (Int.ofNat x < b)`) calls no `Int` arithmetic: the route takes it at the claim
with the Nat arithmetic and `lean_nat_to_int`, as `ofFinAtLeast`. These are examples: the route
takes every single declaration with checked drops whose `Int` calls are `Int.ofNat`, the `Int`
comparisons of the registry and the `Int` arithmetic of `lean.h` (`ContractModule.callsIntOther`).

`ofNatMod` (`Int.ofNat x % b`) and `modMod` (`a % b % a`, without `Int.ofNat`) call `Int.emod`, a
remainder, whose call returns its first argument itself at a zero divisor: the route takes each at
the same claim, the remainder with its program facts (`IntArithRun.SliceCore`). `ofNatAbs`
(`(Int.ofNat x - b).natAbs`) also needs the `Int.natAbs` table. The counted route
combines the arithmetic with that table.

`ContractAlone.Tables` and `ContractAlone.Comparisons` have the declarations of this route that read
ground statics or closed terms.
-/

namespace CertiLean.Tactic.ContractAloneTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.layerRegistry Contract.IntArith.family)

/-- The body of `Fin.add`: the sum of `a` and `b` modulo `n`. -/
def addMod (a b n : Nat) : Nat := (a + b) % n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addMod

/-- The claim of `addMod` at the module of its definition alone, from arguments that are big
numbers. -/
example : EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines addMod.certified.program
    (List.map EndToEnd.Closing.Input.declaration [addMod.certified.input])
    addMod.certified.function addMod.certified.declaration addMod.certified.code :=
  addMod.certified.refines

/-- Whether the range from `start` to `stop` is empty, as `String.Slice.isEmpty`. -/
def isEmptyRange (start stop : Nat) : Bool := stop - start == 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract isEmptyRange

/-- The claim of `isEmptyRange` at the module of its definition alone. -/
example : EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines isEmptyRange.certified.program
    (List.map EndToEnd.Closing.Input.declaration [isEmptyRange.certified.input])
    isEmptyRange.certified.function isEmptyRange.certified.declaration isEmptyRange.certified.code :=
  isEmptyRange.certified.refines

/-- Whether a character is ASCII, as `Std.Http.Internal.Char.isAscii`. -/
def isAscii (c : Char) : Bool := c.toNat < 128

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isAscii

/-- `isAscii` stays on the covered contract route. -/
example : EndToEnd.CoveredContractCallRefines isAscii.certified.program isAscii.certified.function
    isAscii.certified.declaration isAscii.certified.code 0 :=
  isAscii.certified.refines

/-- An enumeration with a derived `DecidableEq`. -/
inductive Hue | red | green | blue | cyan
  deriving DecidableEq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqHue

/-- The instance stays on the call route at the dispatcher, with its total correctness claim. -/
example := @instDecidableEqHue.certified.computes

def chooseComparison (left right : Int) : Hue → Bool
  | .red => decide (left < right)
  | .green => decide (right < left)
  | .blue => true
  | .cyan => false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract chooseComparison

example : EndToEnd.ContractCallRefines chooseComparison.certified.program
    chooseComparison.certified.function chooseComparison.certified.declaration
    chooseComparison.certified.code := chooseComparison.certified.refines

/-- The length of the decimal digits of `n`, plus `n`: it releases a string. -/
def reprPlus (n : Nat) : Nat := (Nat.repr n).length + n

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractAloneTests.reprPlus (witness rc (hole), without node checks): let _x.2 := Nat.reprFast n.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness rc (hole) of the member CertiLean.Tactic.ContractAloneTests.reprPlus has holes under the contract profile with node checks: let _x.2 := Nat.reprFast n.1
-/
#guard_msgs (drop warning, all) in
certilean reprPlus

/-- The larger of `lo` and `fin` as an `Int`, as `Std.Time.Internal.Bounded.LE.ofFin'`. -/
def ofFinAtLeast (lo fin : Nat) : Int := if fin ≥ lo then Int.ofNat fin else Int.ofNat lo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofFinAtLeast

/-- The claim of `ofFinAtLeast` at the module of its definition alone, with `lean_nat_to_int` in
its function map. -/
example : EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines
    ofFinAtLeast.certified.program
    (List.map EndToEnd.Closing.Input.declaration [ofFinAtLeast.certified.input])
    ofFinAtLeast.certified.function ofFinAtLeast.certified.declaration ofFinAtLeast.certified.code :=
  ofFinAtLeast.certified.refines

/-- `Int.ofNat x - b`: the `Int` subtraction of a converted `Nat` and an `Int` parameter. -/
def ofNatSub (x : Nat) (b : Int) : Int := Int.ofNat x - b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNatSub

/-- The claim of `ofNatSub` at the module of its definition alone, with the `Int` arithmetic of
`lean.h`. -/
example : EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines ofNatSub.certified.program
    (List.map EndToEnd.Closing.Input.declaration [ofNatSub.certified.input])
    ofNatSub.certified.function ofNatSub.certified.declaration ofNatSub.certified.code :=
  ofNatSub.certified.refines

/-- `Int.ofNat x + b`. -/
def ofNatAdd (x : Nat) (b : Int) : Int := Int.ofNat x + b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNatAdd

/-- The claim of `ofNatAdd`, the same. -/
example : EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines ofNatAdd.certified.program
    (List.map EndToEnd.Closing.Input.declaration [ofNatAdd.certified.input])
    ofNatAdd.certified.function ofNatAdd.certified.declaration ofNatAdd.certified.code :=
  ofNatAdd.certified.refines

/-- Whether `a - b < b` in `Int`: `Int.sub` and the `Int.decLt` of the contract registry. -/
def intSubLt (a b : Int) : Bool := decide (a - b < b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean intSubLt

/-- The claim of `intSubLt`, with the `Int` arithmetic and the `Int` comparison. -/
example : EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines intSubLt.certified.program
    (List.map EndToEnd.Closing.Input.declaration [intSubLt.certified.input])
    intSubLt.certified.function intSubLt.certified.declaration intSubLt.certified.code :=
  intSubLt.certified.refines

/-- Whether `Int.ofNat x < b`: `Int.ofNat` and `Int.decLt`, no `Int` arithmetic. -/
def ofNatLt (x : Nat) (b : Int) : Bool := decide (Int.ofNat x < b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNatLt

/-- The claim of `ofNatLt`, with `lean_nat_to_int` in its function map and the `Int` comparison. -/
example : EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines ofNatLt.certified.program
    (List.map EndToEnd.Closing.Input.declaration [ofNatLt.certified.input])
    ofNatLt.certified.function ofNatLt.certified.declaration ofNatLt.certified.code :=
  ofNatLt.certified.refines

/-- `Int.ofNat x % b`: `Int.emod`, a remainder, whose call returns its first argument itself at a
zero divisor. -/
def ofNatMod (x : Nat) (b : Int) : Int := Int.ofNat x % b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNatMod

/-- The claim of `ofNatMod`, with the remainder `Int.emod` in its function map. -/
example : EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines ofNatMod.certified.program
    (List.map EndToEnd.Closing.Input.declaration [ofNatMod.certified.input])
    ofNatMod.certified.function ofNatMod.certified.declaration ofNatMod.certified.code :=
  ofNatMod.certified.refines

/-- `a % b % a`: two remainders, the first released after the second. -/
def modMod (a b : Int) : Int := a % b % a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean modMod

/-- The claim of `modMod`, the same. -/
example : EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines modMod.certified.program
    (List.map EndToEnd.Closing.Input.declaration [modMod.certified.input])
    modMod.certified.function modMod.certified.declaration modMod.certified.code :=
  modMod.certified.refines

/-- `(Int.ofNat x - b).natAbs`: `Int.natAbs`, outside the table of the `Int` arithmetic. -/
def ofNatAbs (x : Nat) (b : Int) : Nat := (Int.ofNat x - b).natAbs

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractAloneTests.ofNatAbs (witness hole, without node checks): let _x.3 := Int.ofNat x.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes ofNatAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNatAbs
example := (ofNatAbs.certified.refines :
  ∀ gives, EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives)
    (asked := Contract.registry ++ Contract.layerRegistry ++ Contract.IntArith.family.entries))

end CertiLean.Tactic.ContractAloneTests
