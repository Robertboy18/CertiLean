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
# Single declarations that read closed terms on the contract module route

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
name of the tables (`warmBigLetsModule`).

The counted route takes `pairAbs`, which releases an argument, reads a closed term through its once
cell and calls `Int.ofNat`, `Int.sub` and `Int.natAbs`.

`durNanos`, the body of `Std.Time.Duration.toNanoseconds`, and `ptSecs`, that of
`Std.Time.PlainTime.toSeconds`, project the `Int` fields of their structure argument, read closed
terms through their once cells, call `Int.mul` and `Int.add` and release the temporaries. A module
that projects a field compiles at the inline-closure header, where the route takes each alone with
both tables at the claim `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`, from the same
theorem `Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked` at the
data runtime layers over `dispatcherBase` and the projection identifiers of the generated main.
These are examples: the route takes every such single declaration at that header.
-/

namespace CertiLean.Tactic.ContractAloneTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.layerRegistry Contract.IntArith.family)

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
    _ _ _ _ _ _ _ _ _ (.tables gives)
    (asked := Contract.registry ++ Contract.layerRegistry ++ Contract.IntArith.family.entries))

end CertiLean.Tactic.ContractAloneTests
