/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Kernel
import CertiLeanCertify.Claim

/-!
# The warm module route at string and constructor statics, from the initial memory

Two modules of two functions each, the second calling the first, whose first function allocates a
pair with a closed term: `certilean` takes each on the warm module route
(`Tactic.Certify.WarmModule`), at the ground statics that the members read and no once cell, and claims the run from the initial memory of the program and the initial source
state of the world where each static holds its string or its constructor object, with no premise
about the caller world (`EndToEnd.Closing.WarmModuleValueInitialRuns`, from
`EndToEnd.Closing.WarmModuleCallRefinesAt.valueInitialRuns`, after the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` of the statics and
`Closing.Input.tableObjectsCheck` of the members):

* `callsPairWord`, a call of `pairWord`, whose body pairs its argument with the closed string
  `"word yes"`, a string static;
* `callsPairNested`, a call of `pairNested`, whose body pairs its argument with the closed term
  `some (some 1)`, a constructor static whose field is the address of the closed term `some 1`.
  The table of the statics of the module holds that closed term too, which no body reads but the
  field names (`Statics.closeReads`): the world gives it an address, and the object of
  `some (some 1)` holds that address as its field.

The claim is a call refinement from that world, not the startup of the whole program: every
terminating source run of the body from typed arguments gives a Clight run of the call from
argument values related to them (`EndToEnd.Closing.WarmModuleCallRefinesFrom`).

These functions are examples: the claim is the library theorem for every module of the route with
no once cell whose statics pass the three checks, in any program and runtime interface.
-/

namespace CertiLeanTest.Certify.WarmModuleInitial

/-- A pair of an integer and a closed string. Not inlined. -/
@[noinline] def pairWord (n : Int) : Int × String := (n, "word yes")

/-- A call of `pairWord`. -/
def callsPairWord (n : Int) : Int × String := pairWord n

/-- A pair of an integer and the nested option `some (some 1)`. Not inlined. -/
@[noinline] def pairNested (n : Int) : Int × Option (Option Nat) := (n, some (some 1))

/-- A call of `pairNested`. -/
def callsPairNested (n : Int) : Int × Option (Option Nat) := pairNested n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean callsPairWord

/-- The table of the statics of the module of `callsPairWord`: the closed string of `pairWord`. -/
example : callsPairWord.certified.tables_statics.map (·.1) =
    [`CertiLeanTest.Certify.WarmModuleInitial.pairWord._closed_0] := rfl

/-- The claim of `callsPairWord` is the run from the initial memory of the warm module route, at
the string of its static. -/
example := (callsPairWord.certified.refines :
  CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns callsPairWord.certified.program _ _
    callsPairWord.certified.tables_statics
    [(`CertiLeanTest.Certify.WarmModuleInitial.pairWord._closed_0, "word yes")] _
    callsPairWord.certified.function _ _)

/-- info: (some #[], "EndToEnd.dispatcher, from the initial memory and the initial source state") -/
#guard_msgs in
open Lean in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``callsPairWord.certified.refines,
    CertiLeanCertify.claimScope env ``callsPairWord.certified.refines)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean callsPairNested

/-- The table of the statics of the module of `callsPairNested`: the closed term
`some (some 1)` that `pairNested` reads and the closed term `some 1` of its field. -/
example : callsPairNested.certified.tables_statics.map (·.1) =
    [`CertiLeanTest.Certify.WarmModuleInitial.pairNested._closed_1,
      `CertiLeanTest.Certify.WarmModuleInitial.pairNested._closed_0] := rfl

/-- The claim of `callsPairNested` is the run from the initial memory of the warm module route,
with no string static. -/
example := (callsPairNested.certified.refines :
  CertiLean.EndToEnd.Closing.WarmModuleValueInitialRuns callsPairNested.certified.program _ _
    callsPairNested.certified.tables_statics [] _ callsPairNested.certified.function _ _)

/-- info: (some #[], "EndToEnd.dispatcher, from the initial memory and the initial source state") -/
#guard_msgs in
open Lean in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``callsPairNested.certified.refines,
    CertiLeanCertify.claimScope env ``callsPairNested.certified.refines)

end CertiLeanTest.Certify.WarmModuleInitial
