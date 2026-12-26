/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.CheckContract
import Std.Time.Date.Unit.Day
import Std.Time.Duration
import Std.Time.Format.Modifier
import Std.Time.Time.PlainTime
import Std.Time.Time.Unit.Hour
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

`fracClassify`, the body of `Std.Time.Fraction.classify`, releases its argument and returns a
ground static (`some .nano`); `cellPick` releases its argument and returns a closed term through its
once cell, or pairs another one with the argument. The route takes each alone with both tables, the
ground statics `f.certified.module_statics` and the once cells `f.certified.cells` (`fracClassify` has
none): `f.certified.refines` is `EndToEnd.CountedDropsTablesModuleCallRefines` at every value of the
closed terms read, from `Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`.
`dayOfFin`, the body of `Std.Time.Day.Ordinal.ofFin`, releases its argument and reads a closed term
through its once cell, and it calls `Nat.decLe` and `Int.ofNat`: the route takes it alone with
both tables at the claim with the Nat arithmetic,
`EndToEnd.CountedDropsNatArithTablesModuleCallRefines`, from `Closing.Input.CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`, over the
function map `Closing.Input.contractModuleTableFunctionsNat`. `hourOfNat`, the `OfNat` instance
of `Std.Time.Hour.Ordinal`, reads its bounds as closed terms through their once cells and calls
`Int.ofNat`, `Int.sub`, `Int.emod` and `Int.add`, releasing the temporaries: the route takes it
alone with both tables at the claim with the `Int` arithmetic,
`EndToEnd.CountedDropsIntArithTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`, over the
function map `Closing.Input.contractModuleTableFunctionsInt`; so does `dayOfNat`, that of
`Std.Time.Day.Ordinal`. These are examples: the route takes every single declaration with checked
drops that reads ground statics or closed terms, when no `let` whose local the body drops calls a
name of the tables (`warmBigLetsModule`). `hourSub` reads its bounds as closed terms through their
once cells and calls `Int.sub`, of the `Int` arithmetic of `lean.h`, beside `Int.decLt` and
`Int.natAbs`: the route takes it alone with both tables at the claim with the calls of
`lean_nat_abs`, `EndToEnd.CountedDropsNatAbsTablesModuleCallRefines`, over the function map
`Closing.Input.contractModuleTableFunctionsNatAbs` with the `Int` arithmetic selected. This is an
example: the route takes every such single declaration. The counted route takes `pairAbs`,
which releases an argument, reads a closed term through its once cell and calls `Int.ofNat`,
`Int.sub` and `Int.natAbs`.

`durNanos`, the body of `Std.Time.Duration.toNanoseconds`, and `ptSecs`, that of
`Std.Time.PlainTime.toSeconds`, project the `Int` fields of their structure argument, read closed
terms through their once cells, call `Int.mul` and `Int.add` and release the temporaries. A module
that projects a field compiles at the inline-closure header, where the route takes each alone with
both tables at the claim `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`, from the same
theorem `Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked` at the
data runtime layers over `dispatcherBase` and the projection identifiers of the generated main.
These are examples: the route takes every such single declaration at that header.

`addParen`, the body of `Repr.addAppParen`, has no drops: it increments the closed terms that it
reads through their once cells, sets a scalar field and calls `Nat.decLe`. The route takes it alone
with both tables as a body with drops (the theorem holds at every value of `drops`):
`f.certified.refines` is `EndToEnd.CountedDropsTablesModuleCallRefines`. This is an example: the
route takes every single declaration with count steps, without drops and projections, that reads a
closed term through its once cell and whose full applications are comparisons of the contract
registry (`CallResultType.contractNames`), one at least, and of no other function of `Int` than
those comparisons and the `Int` arithmetic of `lean.h` (`ContractModule.callsIntOther`), when it
passes `warmBigLetsModule`. So the route takes `shiftHour`, the body of
`Std.Time.Hour.Ordinal.shiftTo1BasedHour`, which calls `Int.decLt`, at the same claim. `hourAbs`
also calls `Int.natAbs`, whose C function `lean_nat_abs` the lowered unit defines: the route takes
it at the tables with the contracts of the slow path of `Int.natAbs` and of the `Int` arithmetic
(`EndToEnd.CountedDropsNatAbsTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked`), and so it takes
every single declaration whose calls are comparisons of the contract registry and `Int.natAbs`, as
`itoNat`, the body of `Int.toNat`, which has no count step, and `isign`, the body of `Int.sign`,
which decrements the result of `Int.natAbs` (a drop). With the Nat arithmetic of `lean.h` beside
`Int.natAbs` the route takes the tables with the contracts of both
(`EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithNatAbsTablesModuleCallRefines_linked`), as at
`wday`, the body of `Std.Time.Weekday.ofOrdinal`, and `quarterNum`, the body of
`formatQuarterNumber` of `Std.Time.Format.Basic`, whose matches on their bounded `Int` argument
call `Int.natAbs` and the Nat arithmetic of `lean.h`.

`zoneClassify`, the body of `Std.Time.ZoneName.classify`, passes `ContractLine.check`, compares
its `Char` argument by `UInt32.decEq`, a function with a header row, and its `Nat` argument by
`Nat.decEq` and `Nat.decLt`, and returns ground statics (`some .short`, `some .full`). The route
takes it alone at the ground statics: `f.certified.refines` is
`EndToEnd.ContractTablesValueInitialRuns`, from the initial memory and the initial source state,
with no premise. This is an example: the route takes every single declaration that passes
`ContractLine.check`, projects and unboxes no object, reads ground statics and no once cell, and
whose calls are comparisons of the contract registry, one at least, and otherwise functions with a
header row (`Source.rowOf?`). The counted route takes `zoneLength`, which also calls
`String.length`.
-/

namespace CertiLean.Tactic.ContractAloneTests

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
    _ _ _ _ _ (.tables gives))

/-- The classification of a number of fractional digits, as `Std.Time.Fraction.classify`: at
`nat = 9` it releases `nat` and returns the ground static `some .nano`. -/
def fracClassify (nat : Nat) : Option Std.Time.Fraction :=
  if nat < 9 then
    some (.truncated nat)
  else if nat = 9 then
    some (.nano)
  else
    none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fracClassify

/-- `fracClassify` reads one ground static. -/
example : fracClassify.certified.module_statics.length = 1 := rfl

/-- The claim of `fracClassify`: its Clight function refines its body under the counts and the
contracts, from big arguments at the parameters that it drops, from a caller world where its
ground static is placed; it reads no closed term through a once cell, so the premise on the types
of the cells is empty. -/
example (value : Lean.Name → CertiLean.Runtime.Value) :
    EndToEnd.CountedDropsTablesModuleCallRefines fracClassify.certified.program
      [fracClassify.certified.input] fracClassify.certified.module_statics [] value
      (List.map EndToEnd.Closing.Input.declaration [fracClassify.certified.input])
      fracClassify.certified.function fracClassify.certified.declaration fracClassify.certified.code :=
  fracClassify.certified.refines value fun _ member => by simp at member

/-- A pair of a closed `Int` and a `Nat`: at `n = 9` it releases `n` and returns the closed term
`cellPick._closed_2` through its once cell, else it pairs the closed term `cellPick._closed_0`
with `n`. -/
def cellPick (n : Nat) : Int × Nat := if n = 9 then (1, 0) else (2, n)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean cellPick

/-- The table of the once cells of `cellPick` holds the two closed terms that it reads, and it
reads no ground static. -/
example : cellPick.certified.cells.map (·.1) =
    [`CertiLean.Tactic.ContractAloneTests.cellPick._closed_0,
      `CertiLean.Tactic.ContractAloneTests.cellPick._closed_2] ∧
      cellPick.certified.module_statics = [] := ⟨rfl, rfl⟩

/-- The claim of `cellPick`: at every value of the closed terms read that has the IR type of each
cell, its Clight function refines its body under the counts and the contracts, from big arguments
at the parameters that it drops, from a caller world whose once cells are warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ cellPick.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsTablesModuleCallRefines cellPick.certified.program
      [cellPick.certified.input] cellPick.certified.module_statics cellPick.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [cellPick.certified.input])
      cellPick.certified.function cellPick.certified.declaration cellPick.certified.code :=
  cellPick.certified.refines value typed

/-- The ordinal of a day from a `Fin 32`, as `Std.Time.Day.Ordinal.ofFin`: below `1` it releases
its argument and returns the closed term `dayOfFin._closed_0` through its once cell, else it calls
`Int.ofNat`. -/
@[inline]
def dayOfFin (data : Fin 32) : Std.Time.Day.Ordinal :=
  Std.Time.Internal.Bounded.LE.ofFin' data (by decide)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dayOfFin

/-- `dayOfFin` reads one closed term through its once cell and no ground static. -/
example : dayOfFin.certified.cells.length = 1 ∧ dayOfFin.certified.module_statics = [] := ⟨rfl, rfl⟩

/-- The claim of `dayOfFin`: at every value of the closed term read that has the IR type of its
cell, its Clight function refines its body under the counts, the contracts and the Nat arithmetic,
from big arguments at the parameters that it drops, from a caller world whose once cell is warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ dayOfFin.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatArithTablesModuleCallRefines dayOfFin.certified.program
      [dayOfFin.certified.input] dayOfFin.certified.module_statics dayOfFin.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [dayOfFin.certified.input])
      dayOfFin.certified.function dayOfFin.certified.declaration dayOfFin.certified.code :=
  dayOfFin.certified.refines value typed

/-- The power of an `Int8`, as `Int8.pow`: at `0` it releases the exponent and returns the closed
term `1`, else it calls itself at the predecessor and `Int8.mul`. -/
def i8pow (x : Int8) (n : Nat) : Int8 :=
  match n with
  | 0 => 1
  | n + 1 => Int8.mul (i8pow x n) x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean i8pow

/-- The claim of `i8pow`, a member that calls itself, at the route of `dayOfFin`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ i8pow.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatArithTablesModuleCallRefines i8pow.certified.program
      [i8pow.certified.input] i8pow.certified.module_statics i8pow.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [i8pow.certified.input])
      i8pow.certified.function i8pow.certified.declaration i8pow.certified.code :=
  i8pow.certified.refines value typed

/-- The hour ordinal of a `Nat`, as the `OfNat` instance of `Std.Time.Hour.Ordinal`: it reads the
bounds as closed terms through their once cells, calls `Int.ofNat`, `Int.sub`, `Int.emod` and
`Int.add`, and releases its temporaries. -/
def hourOfNat (n : Nat) : Std.Time.Hour.Ordinal :=
  @OfNat.ofNat Std.Time.Hour.Ordinal n inferInstance

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hourOfNat

/-- The claim of `hourOfNat`: at every value of the closed terms read that have the IR types of
their cells, its Clight function refines its body under the counts, the contracts and the `Int`
arithmetic, from big arguments at the parameters that it drops, from a caller world whose once
cells are warm. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ hourOfNat.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsIntArithTablesModuleCallRefines hourOfNat.certified.program
      [hourOfNat.certified.input] hourOfNat.certified.module_statics hourOfNat.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [hourOfNat.certified.input])
      hourOfNat.certified.function hourOfNat.certified.declaration hourOfNat.certified.code :=
  hourOfNat.certified.refines value typed

/-- The day ordinal of a `Nat`, as the `OfNat` instance of `Std.Time.Day.Ordinal`, whose lower
bound is `1`. -/
def dayOfNat (n : Nat) : Std.Time.Day.Ordinal :=
  @OfNat.ofNat Std.Time.Day.Ordinal n inferInstance

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dayOfNat

/-- The claim of `dayOfNat`, at the route of `hourOfNat`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ dayOfNat.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsIntArithTablesModuleCallRefines dayOfNat.certified.program
      [dayOfNat.certified.input] dayOfNat.certified.module_statics dayOfNat.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [dayOfNat.certified.input])
      dayOfNat.certified.function dayOfNat.certified.declaration dayOfNat.certified.code :=
  dayOfNat.certified.refines value typed

/-- The body of `Std.Time.Duration.toNanoseconds`: the seconds times `10 ^ 9` plus the
nanoseconds. -/
def durNanos (d : Std.Time.Duration) : Int :=
  d.second.val * 1000000000 + d.nano.val

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean durNanos

/-- The claim of `durNanos` at the inline-closure header: the route of `hourOfNat` over the data
runtime layers and the projection identifiers of the generated main. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ durNanos.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines durNanos.certified.program
      [durNanos.certified.input] durNanos.certified.module_statics durNanos.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [durNanos.certified.input])
      durNanos.certified.function durNanos.certified.declaration durNanos.certified.code :=
  durNanos.certified.refines value typed

/-- The body of `Std.Time.PlainTime.toSeconds`: the seconds of the hours, the minutes and the
seconds of a time. -/
def ptSecs (t : Std.Time.PlainTime) : Std.Time.Second.Offset :=
  t.hour.toOffset.toSeconds + t.minute.toOffset.toSeconds + t.second.toOffset

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ptSecs

/-- A pair of a closed `Int` and a `Nat`: at `n = 9` it releases `n` and returns a closed term
through its once cell, else it pairs another one with `(Int.ofNat n - b).natAbs`. -/
def pairAbs (n : Nat) (b : Int) : Int × Nat :=
  if n = 9 then (1, 0) else (2, (Int.ofNat n - b).natAbs)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractAloneTests.pairAbs (witness value (hole), without node checks): let _x.11 := Nat.decEq n.8 _uniq.10; the hole calls `Nat.decEq`, a comparison of the contract registry (`CallResultType.contractNames`): the lowered unit defines `lean_nat_dec_eq` (`ToClight.natCompareBodies`), but it has a call run only under the memory-reading invariant (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies that pass `ContractLine.check` (lets of erased values, projections, literals other than strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and `unreachable`s) or, in a body without a header comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, `ContractLine.checkCounted` (the same with increments of any count and scalar setters), which this body does not; the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pairAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairAbs
example := fun gives value typed => (pairAbs.certified.refines gives value typed :
  EndToEnd.HeaderRouteTablesModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ (.tables gives))

/-- A format in parentheses at precedences at or above `max_prec`, as `Repr.addAppParen`: it reads
three closed terms through their once cells and builds the group. -/
def addParen (f : Std.Format) (prec : Nat) : Std.Format :=
  if prec >= max_prec then
    Std.Format.paren f
  else
    f

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addParen

/-- The claim of `addParen`, a body without drops, at the route of `cellPick`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ addParen.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsTablesModuleCallRefines addParen.certified.program
      [addParen.certified.input] addParen.certified.module_statics addParen.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [addParen.certified.input])
      addParen.certified.function addParen.certified.declaration addParen.certified.code :=
  addParen.certified.refines value typed

/-- The hour from `1` to `24` of an ordinal from `0` to `23`, as
`Std.Time.Hour.Ordinal.shiftTo1BasedHour`: it calls `Int.decLt`. -/
def shiftHour (ordinal : Std.Time.Hour.Ordinal) : Std.Time.Internal.Bounded.LE 1 24 :=
  if h : ordinal.val < 1
    then Std.Time.Internal.Bounded.LE.ofNatWrapping 24 (by decide)
    else ordinal.truncateBottom (Int.not_lt.mp h) |>.expandTop (by decide)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shiftHour

/-- The claim of `shiftHour`, a body without drops that calls `Int.decLt`, at the route of
`addParen`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ shiftHour.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsTablesModuleCallRefines shiftHour.certified.program
      [shiftHour.certified.input] shiftHour.certified.module_statics shiftHour.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [shiftHour.certified.input])
      shiftHour.certified.function shiftHour.certified.declaration shiftHour.certified.code :=
  shiftHour.certified.refines value typed

/-- The hour of an ordinal as a natural number, `24` below `1`: it calls `Int.decLt` and
`Int.natAbs`. -/
def hourAbs (ordinal : Std.Time.Hour.Ordinal) : Nat :=
  if ordinal.val < 1 then 24 else ordinal.val.natAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hourAbs

/-- The claim of `hourAbs`, a body without drops that calls `Int.decLt` and `Int.natAbs`, over
the module of its definition alone at its once cells and the calls of `lean_nat_abs`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ hourAbs.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatAbsTablesModuleCallRefines hourAbs.certified.program
      [hourAbs.certified.input] hourAbs.certified.module_statics hourAbs.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [hourAbs.certified.input])
      hourAbs.certified.function hourAbs.certified.declaration hourAbs.certified.code :=
  hourAbs.certified.refines value typed

/-- The body of `Int.toNat`: a natural number as itself, a negative number as `0`. -/
def itoNat : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean itoNat

/-- The body of `Int.sign`: `1` at a positive number, `0` at zero and `-1` at a negative number. -/
def isign : Int → Int
  | .ofNat (_ + 1) => 1
  | .ofNat 0 => 0
  | .negSucc _ => -1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isign

/-- The claim of `isign`, a body that drops the result of `Int.natAbs`, over the module of its
definition alone at its once cells and the calls of `lean_nat_abs`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ isign.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatAbsTablesModuleCallRefines isign.certified.program
      [isign.certified.input] isign.certified.module_statics isign.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [isign.certified.input])
      isign.certified.function isign.certified.declaration isign.certified.code :=
  isign.certified.refines value typed

/-- The distance of an hour ordinal above `b` as a natural number, `24` below `1`: it calls
`Int.sub`, `Int.decLt` and `Int.natAbs`. -/
def hourSub (ordinal : Std.Time.Hour.Ordinal) (b : Int) : Nat :=
  if ordinal.val - b < 1 then 24 else (ordinal.val - b).natAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hourSub

/-- The claim of `hourSub`, a body that calls `Int.sub` beside `Int.natAbs`, over the module of its
definition alone at its once cells, the `Int` arithmetic and the calls of `lean_nat_abs`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ hourSub.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatAbsTablesModuleCallRefines hourSub.certified.program
      [hourSub.certified.input] hourSub.certified.module_statics hourSub.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [hourSub.certified.input])
      hourSub.certified.function hourSub.certified.declaration hourSub.certified.code :=
  hourSub.certified.refines value typed

/-- `Std.Time.Weekday.ofOrdinal`: the day of the week of its number, from `1` (Monday) to `7`. -/
def wday : Std.Time.Weekday.Ordinal → Std.Time.Weekday
  | 1 => .monday
  | 2 => .tuesday
  | 3 => .wednesday
  | 4 => .thursday
  | 5 => .friday
  | 6 => .saturday
  | 7 => .sunday

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wday

/-- The claim of `wday`, a body that calls `Int.natAbs` and the Nat arithmetic of `lean.h`, over
the module of its definition alone at its ground statics and the calls of `lean_nat_abs`. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ wday.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines wday.certified.program
      [wday.certified.input] wday.certified.module_statics wday.certified.cells value
      (List.map EndToEnd.Closing.Input.declaration [wday.certified.input])
      wday.certified.function wday.certified.declaration wday.certified.code :=
  wday.certified.refines value typed

/-- The body of `formatQuarterNumber` of `Std.Time.Format.Basic`: the digit of a quarter. -/
def quarterNum : Std.Time.Month.Quarter → String
  | ⟨1, _⟩ => "1"
  | ⟨2, _⟩ => "2"
  | ⟨3, _⟩ => "3"
  | ⟨4, _⟩ => "4"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean quarterNum

/-- `Std.Time.ZoneName.classify`: the zone name of a pattern letter and its count. -/
def zoneClassify (letter : Char) (num : Nat) : Option Std.Time.ZoneName :=
  if letter = 'z' then
    if num < 4 then some .short else if num = 4 then some .full else none
  else if letter = 'v' then
    if num = 1 then some .short else if num = 4 then some .full else none
  else
    none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zoneClassify

/-- The claim of `zoneClassify` over the module of its definition alone, at its ground statics and
no once cell, from the initial memory and the initial source state. -/
example := (zoneClassify.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns zoneClassify.certified.program _
    zoneClassify.certified.module_statics _ _ zoneClassify.certified.function _ _)

/-- A zone name by the length of a string: it calls `String.length`. -/
def zoneLength (s : String) : Option Std.Time.ZoneName :=
  if s.length < 4 then some .short else none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractAloneTests.zoneLength (witness hole): let _x.5 := String.length s.4; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLean.Tactic.ContractAloneTests.zoneLength.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ zoneLength.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady zoneLength.certified.input.programCertificate zoneLength.certified.program (EndToEnd.dispatcher zoneLength.certified.program) EndToEnd.dispatcherIds [zoneLength.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [zoneLength.certified.declaration])) zoneLength.certified.input.functions (zoneLength.certified.ready.callee zoneLength.certified.program (EndToEnd.dispatcher zoneLength.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes zoneLength

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zoneLength
example := fun gives value typed => (zoneLength.certified.refines gives value typed :
  EndToEnd.HeaderRouteTablesModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ _ _ _ _ (.tables gives))

end CertiLean.Tactic.ContractAloneTests
