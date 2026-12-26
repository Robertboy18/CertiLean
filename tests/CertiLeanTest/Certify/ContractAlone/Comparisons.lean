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
# Comparisons and absolute values beside closed terms on the contract module route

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

`hourSub` reads its bounds as closed terms through their once cells and calls `Int.sub`, of the
`Int` arithmetic of `lean.h`, beside `Int.decLt` and `Int.natAbs`: the route takes it alone with
both tables at the claim with the calls of `lean_nat_abs`,
`EndToEnd.CountedDropsNatAbsTablesModuleCallRefines`, over the function map
`Closing.Input.contractModuleTableFunctionsNatAbs` with the `Int` arithmetic selected. This is an
example: the route takes every such single declaration.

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

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry)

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
    _ _ _ _ _ _ _ _ _ (.tables gives) (asked := Contract.registry))

-- The once cells of these functions are filled by initializers whose run in the source ends. The claims with this run and
-- those about the heap after it stay when another step also has a claim after the initializers.
/-- info: #assert_axioms: checked 10, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms hourAbs.certified.initializer_runs hourAbs.certified.refines_built_cells
  itoNat.certified.initializer_runs itoNat.certified.refines_built_cells
  hourSub.certified.initializer_runs hourSub.certified.refines_built_cells
  wday.certified.initializer_runs wday.certified.refines_built_cells
  quarterNum.certified.initializer_runs quarterNum.certified.refines_built_cells

end CertiLean.Tactic.ContractAloneTests
