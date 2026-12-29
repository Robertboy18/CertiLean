/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A field, then the `Int` arithmetic or a comparison with a closed integer

Many functions of Lean 4.35's `Std.Time` project a field of a structure and then divide or
multiply it by a closed integer, such as `Std.Time.Duration.toDays` (the seconds of a duration,
then `Int.tdiv` by `86400`): the compiler extracts the integer literal as a closed term, which the
body reads through its once cell (`lean_obj_once`, lean.h:3821-3826). The projection needs the
inline-closure header (`lean_ctor_get` and the header's `lean_unbox`), where `certilean`
decides such a body on the contract route at once reads
(`Tactic.Certify.ContractOnce`): `f.certified.body_ready` is certified at the table
`f.certified.cells` under `BodyProfile.headerIntArith`, and `f.certified.refines` states
`EndToEnd.HeaderIntArithOnceCallRefines`, compiler IR → C refinement under the contract scope with the contracts of
`Contract.IntArith.family` and the premise `OnceStatics.Warm` of the caller world, by
`Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked`, which holds for every body,
every base runtime with the adapted `lean_is_scalar` and every table of once cells.

`startDays` (`s.start.tdiv 86400`, the shape of `Duration.toDays`) and `stopBig`
(`s.stop * 10 ^ 20`) are certified so. The call route certifies the initializer of the closed term
`86400` of `startDays`, so its principal claim is `f.certified.refines_initial_closed`
(`EndToEnd.ContractOnceClosedCellRuns`, with no premise): the run from the initial memory with the
value of the closed term stored in its cell, paired with the run of the initializer. `startMod` (`s.start % 86400`, `Int.emod`) calls a
remainder, which these routes take only with drops: the contract module route takes it with count
steps and drops at both tables, `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`.

A body that compares a field with a closed term calls a comparison of the contract registry
instead: `f.certified.body_ready` is certified under `BodyProfile.headerContract`, and
`f.certified.refines` states `EndToEnd.HeaderContractOnceCallRefines`, by
`Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`. `natBelow` (`Nat.decLt` with
`2 ^ 70`), `startIsBig` (`Int.decEq` with a closed integer) and `startBelow` (`Int.decLt`, whose
`lean_scalar_to_int` calls the header's internal `lean_unbox`,
`Contract.NatComparison.UnboxMember.internal`) are certified so.

A body that projects or unboxes a field and reads a closed integer takes the once route with counts
at the same header, with or without a nonpersistent increment: `f.certified.body_ready` is certified
under `BodyProfile.headerContractOver` at the data runtime of the generated-main projection
identifiers, and `f.certified.refines` states `EndToEnd.WarmCountedRefinesAt` at that runtime, compiler IR → C refinement
under the premises `StaticValues.PlacedAt` (of no static), `OnceStatics.Warm` and `CountsReady 0` of
the caller world, by `Closing.Input.CalleeEntryReady.onceCellsCountedRefines`, which holds for every
body, runtime, table of statics and table of once cells. `firstAndBig` (a pair of the first field
and `2 * 10 ^ 20`) is certified so. `wordZeroBig` (a boxed `UInt32` field, unboxed and compared with
zero, then `10 ^ 20` or `0`, with no increment) is certified so too, and so is `flagZeroBig` (the
same at a boxed `Bool` field, whose `UInt8` unbox the body validator takes as
`BodyReadyWith.unboxNarrow`).
-/

namespace OnceField

/-- Two integers as the fields of a structure. -/
structure Span where
  /-- The first integer. -/
  start : Int
  /-- The second integer. -/
  stop : Int

/-- The first field, then a truncated quotient by a closed integer. -/
def startDays (s : Span) : Int := s.start.tdiv 86400

/-- The second field, then a product with a closed integer. -/
def stopBig (s : Span) : Int := s.stop * 100000000000000000000

/-- The first field, then a remainder by a closed integer (`Int.emod`). -/
def startMod (s : Span) : Int := s.start % 86400

/-- The first field, then a comparison with a closed integer. -/
def startBelow (s : Span) : Bool := s.start < 100000000000000000000

/-- The first field, then an equality with a closed integer. -/
def startIsBig (s : Span) : Bool := s.start == 100000000000000000000

/-- Two naturals as the fields of a structure. -/
structure NatSpan where
  /-- The first natural. -/
  start : Nat
  /-- The second natural. -/
  stop : Nat

/-- The first field, then a comparison with a closed natural. -/
def natBelow (s : NatSpan) : Bool := s.start < 2 ^ 70

/-- Three integers as the fields of a structure. -/
structure Tri where
  /-- The first integer. -/
  first : Int
  /-- The second integer. -/
  second : Int
  /-- The third integer. -/
  third : Int

/-- The first field, and a closed integer. -/
def firstAndBig (t : Tri) : Int × Int := (t.first, 200000000000000000000)

/-- A boxed `UInt32` field compared with zero, then a closed integer. -/
def wordZeroBig (t : UInt32 × Nat) : Int := if t.1 = 0 then 100000000000000000000 else 0

/-- A boxed `Bool` field, then a closed integer. -/
def flagZeroBig (t : Bool × Nat) : Int := if t.1 then 100000000000000000000 else 0

end OnceField

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.startDays

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms OnceField.startDays.certified.refines OnceField.startDays.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.stopBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.startMod

open Lean in
-- The claim of `startMod` is the one of both tables with drops and the `Int` arithmetic at the
-- inline-closure header.
#guard_msgs in
run_meta do
  let info ← getConstInfo `OnceField.startMod.certified.refines
  unless info.type.getForallBody.getAppFn.constName? ==
      some ``CertiLean.EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines do
    throwError "unexpected claim of startMod: {info.type}"

open Lean in
-- The claims of `startDays` and `stopBig` are `EndToEnd.HeaderIntArithOnceCallRefines` at every
-- map of values of the cells.
#guard_msgs in
run_meta do
  for f in [`OnceField.startDays, `OnceField.stopBig] do
    let info ← getConstInfo (f ++ `certified ++ `refines)
    unless info.type.getForallBody.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.HeaderIntArithOnceCallRefines do
      throwError "unexpected claim of {f}: {info.type}"

open Lean in
-- The principal claim of `startDays` is `EndToEnd.ContractOnceClosedCellRuns`
-- (`ContractCells.add` at the module of the declaration alone): the run from the initial memory
-- with `86400` stored in the once cell, paired with the run of its initializer. The closed term
-- of `stopBig` is a big integer, whose initializer the call route does not take: no such claim.
#guard_msgs in
run_meta do
  let some info := (← getEnv).find? `OnceField.startDays.certified.refines_initial_closed
    | throwError "no claim from the initial memory at startDays"
  unless info.type.getAppFn.constName? ==
      some ``CertiLean.EndToEnd.ContractOnceClosedCellRuns do
    throwError "unexpected claim from the initial memory at startDays: {info.type}"
  if (← getEnv).contains `OnceField.stopBig.certified.refines_initial_closed then
    throwError "a claim from the initial memory at the big integer of stopBig"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.firstAndBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.wordZeroBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.flagZeroBig

open Lean in
-- The claims of `firstAndBig`, `wordZeroBig` and `flagZeroBig` are `EndToEnd.WarmCountedRefinesAt`
-- at the data runtime over the dispatcher base, at every map of values of the cells.
#guard_msgs in
run_meta do
  for f in [`OnceField.firstAndBig, `OnceField.wordZeroBig, `OnceField.flagZeroBig] do
    let info ← getConstInfo (f ++ `certified ++ `refines)
    let claim := info.type.getForallBody
    unless claim.getAppFn.constName? == some ``CertiLean.EndToEnd.WarmCountedRefinesAt &&
        claim.getAppArgs[1]!.getAppFn.constName? ==
          some ``CertiLean.CompCert.V318.Concrete.Runtime.DataRuntime do
      throwError "unexpected claim of {f}: {info.type}"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.natBelow

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.startIsBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceField.startBelow

open Lean in
-- The claims of `natBelow`, `startIsBig` and `startBelow` are
-- `EndToEnd.HeaderContractOnceCallRefines` at every map of values of the cells.
#guard_msgs in
run_meta do
  for f in [`OnceField.natBelow, `OnceField.startIsBig, `OnceField.startBelow] do
    let info ← getConstInfo (f ++ `certified ++ `refines)
    unless info.type.getForallBody.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.HeaderContractOnceCallRefines do
      throwError "unexpected claim of {f}: {info.type}"
