/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# The contract module route at ground statics, from the initial memory

Two functions that compare `Nat` arguments with literals and return closed constructor objects, as
the corpus rows `Std.Http.Version.ofNumber?` and `Std.Time.Weekday.ofNat?` do. `certilean`
takes each on the contract module route at the ground statics that their bodies read, with no once
cell, and claims the run from the initial memory of the program and the initial source state of
the world where each static holds its constructor object, with no premise about the caller world
(`EndToEnd.ContractTablesValueInitialRuns`, from
`EndToEnd.Closing.Input.contractTablesValueInitialRuns_of_refines`, after the kernel's checks
`Closing.Input.groundReadCheck`, `Closing.Input.groundValueCheck` and
`Closing.Input.tableObjectsCheck` of the statics):

* `versionOf?`, the text of `Std.Http.Version.ofNumber?`: the closed terms `some .v10`, ...,
  `some .v30` of an enumeration;
* `dayOf?`, the text of `Std.Time.Weekday.ofNat?`: seven closed terms `some .monday`, ....

`nestedOf?` returns `some (some 1)`, a constructor static whose field is the address of another
static, not a boxed scalar. The table of its statics holds the closed term of `some 1` too, which
the body does not read but the field names, and its claim is the one from the initial memory as
well: the world gives that closed term an address, and the object of `some (some 1)` holds that
address as its field.

The claim is a call refinement from that world, not the startup of the whole program: every
terminating source run of the body from typed arguments gives a Clight run of the call from
argument values related to them (`EndToEnd.ContractTablesCallRefinesFrom`).

These functions are examples: the claim is the library theorem for every module of the route with
no once cell whose statics pass the three checks, in any program.
-/

namespace CertiLeanTest.Certify.ContractTablesInitial

/-- Four versions, an enumeration: a `UInt8` scalar in the impure LCNF. -/
inductive Version where
  | v10
  | v11
  | v20
  | v30

/-- The version of a major and a minor number, with the text of `Std.Http.Version.ofNumber?`. -/
def versionOf? : Nat → Nat → Option Version
  | 1, 0 => some .v10
  | 1, 1 => some .v11
  | 2, 0 => some .v20
  | 3, 0 => some .v30
  | _, _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean versionOf?

-- The claim of `versionOf?`: the contract module route at its constructor statics, from the
-- initial memory of the program and the initial source state with the objects of the statics.
example := (versionOf?.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns versionOf?.certified.program _
    versionOf?.certified.module_statics _ _ versionOf?.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `versionOf?`.
open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``versionOf?.certified.refines,
    CertiLeanCertify.claimScope env ``versionOf?.certified.refines)

/-- The days of the week, an enumeration. -/
inductive Day where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday

/-- The day of a number, with the text of `Std.Time.Weekday.ofNat?`. -/
def dayOf? : Nat → Option Day
  | 1 => some .monday
  | 2 => some .tuesday
  | 3 => some .wednesday
  | 4 => some .thursday
  | 5 => some .friday
  | 6 => some .saturday
  | 7 => some .sunday
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dayOf?

-- The claim of `dayOf?`, from the initial memory and the initial source state.
example := (dayOf?.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns dayOf?.certified.program _
    dayOf?.certified.module_statics _ _ dayOf?.certified.function _ _)

open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``dayOf?.certified.refines,
    CertiLeanCertify.claimScope env ``dayOf?.certified.refines)

/-- A nested option: the closed term `some (some 1)`, whose field is the address of the closed
term `some 1`. -/
def nestedOf? : Nat → Option (Option Nat)
  | 1 => some (some 1)
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestedOf?

-- The claim of `nestedOf?`, from the initial memory and the initial source state, at the table
-- of the closed terms `some (some 1)` and `some 1`.
example := (nestedOf?.certified.refines :
  CertiLean.EndToEnd.ContractTablesValueInitialRuns nestedOf?.certified.program _
    nestedOf?.certified.module_statics _ _ nestedOf?.certified.function _ _)

open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed big-number contracts, from the initial memory and the initial source state; in a model that permits every outcome of each number contract")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``nestedOf?.certified.refines,
    CertiLeanCertify.claimScope env ``nestedOf?.certified.refines)

end CertiLeanTest.Certify.ContractTablesInitial
