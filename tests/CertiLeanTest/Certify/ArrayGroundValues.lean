/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Kernel
import CertiLeanCertify.Claim

/-!
# The array route at string and constructor statics

Two functions that compare a `String` argument with closed strings and return closed constructor
objects, as the corpus rows `Std.Http.Version.ofString?` and `Std.Http.Method.ofString?` do. The
ground statics of each are strings and flat constructor objects (each field a boxed scalar), so not
all of their declarations denote strings. `certilean` takes each on the array route and
claims the run from the initial memory of the program and the initial source state of the world
where each static holds its string or its constructor object, with no premise about the caller
world (`EndToEnd.ArrayGroundValueInitialRuns`, from
`EndToEnd.Closing.Input.groundValueInitialRuns_of_refines`, after the kernel's checks
`Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` of the statics):

* `versionOf?`, the text of `Std.Http.Version.ofString?`: four closed strings and the closed terms
  `some .v10`, ..., `some .v30` of an enumeration;
* `portOf?`: one closed string and the closed term `some 80`.

`nestedOf?` returns `some (some 1)`, a constructor static whose field is the address of another
static, not a boxed scalar (`EndToEnd.constructorStatic?` reads it as the tag `1` and the address
of the closed term of `some 1`, `nestedOf?_statics`). The table of its statics holds the closed
term of `some 1` too, which the body does not read but the field names, and its claim is the one
from the initial memory as well: the world gives that closed term an address, and the object of
`some (some 1)` holds that address as its field.

The claim is a call refinement from that world, not the startup of the whole program: every
terminating source run of the body from typed arguments gives a Clight run of the call from
argument values related to them (`EndToEnd.ArrayGroundCallRefinesFrom`).

These functions are examples: the claim is the library theorem for every body of the route whose
statics pass the two checks, in any program.
-/

namespace CertiLeanTest.Certify.ArrayGroundValues

/-- Four versions, an enumeration: a `UInt8` scalar in the impure LCNF. -/
inductive Version where
  | v10
  | v11
  | v20
  | v30

/-- The version of a text, with the text of `Std.Http.Version.ofString?`. -/
def versionOf? : String → Option Version
  | "HTTP/1.0" => some .v10
  | "HTTP/1.1" => some .v11
  | "HTTP/2.0" => some .v20
  | "HTTP/3.0" => some .v30
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean versionOf?

-- The claim of `versionOf?`: the array route at its string and constructor statics, from the
-- initial memory of the program and the initial source state with the objects of the statics.
example := (versionOf?.certified.refines :
  CertiLean.EndToEnd.ArrayGroundValueInitialRuns versionOf?.certified.program _
    versionOf?.certified.statics _ versionOf?.certified.function _ _)

-- The premises and the runtime scope that the report states for the claim of `versionOf?`.
open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``versionOf?.certified.refines,
    CertiLeanCertify.claimScope env ``versionOf?.certified.refines)

/-- The port of a scheme: one closed string and the closed term `some 80`. -/
def portOf? (scheme : String) : Option Nat := if scheme == "http" then some 80 else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean portOf?

-- The claim of `portOf?`, from the initial memory and the initial source state.
example := (portOf?.certified.refines :
  CertiLean.EndToEnd.ArrayGroundValueInitialRuns portOf?.certified.program _
    portOf?.certified.statics _ portOf?.certified.function _ _)

open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``portOf?.certified.refines,
    CertiLeanCertify.claimScope env ``portOf?.certified.refines)

/-- A nested option: the closed term `some (some 1)`, whose field is the address of the closed
term `some 1`. -/
def nestedOf? (key : String) : Option (Option Nat) := if key == "a" then some (some 1) else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestedOf?

/-- The constructor statics of the recorded declarations of `nestedOf?`: `some 1` (tag `1`, the
boxed scalar `1`) and `some (some 1)` (tag `1`, the address of the closed term of `some 1`). -/
theorem nestedOf?_statics :
    nestedOf?.certified.record.internalized.declarations.toList.filterMap
        CertiLean.EndToEnd.constructorStatic? =
      [(1, [.scalar 1]),
        (1, [.static `CertiLeanTest.Certify.ArrayGroundValues.nestedOf?._closed_1])] := by
  kernel_rfl

-- At every source address of the closed terms, the object of the constructor static `some 1`
-- of `nestedOf?` is the object of its constructor literal.
example (address : Lean.Name → CertiLean.CompCert.V318.Concrete.Runtime.SourceAddress) :
    CertiLean.EndToEnd.constructorStaticObject address 1 [.scalar 1] =
      CertiLean.EndToEnd.constructorLiteralObject 1 [1] :=
  CertiLean.EndToEnd.constructorStaticObject_scalar address 1 [1]

-- A constructor static whose fields are boxed scalars, as `some 1`, is a constructor literal.
example (static : Lean.Compiler.LCNF.Decl .impure)
    (found : CertiLean.EndToEnd.constructorStatic? static = some (1, [.scalar 1])) :
    CertiLean.EndToEnd.constructorLiteral? static = some (1, [1]) :=
  CertiLean.EndToEnd.constructorLiteral?_eq_some.mpr found

-- The table of the statics of `nestedOf?` holds the closed term `some 1`, which the body does not
-- read and the field of `some (some 1)` names.
example : (nestedOf?.certified.statics.map Prod.fst).contains
    `CertiLeanTest.Certify.ArrayGroundValues.nestedOf?._closed_1 = true := by
  kernel_rfl

-- The claim of `nestedOf?`, from the initial memory and the initial source state.
example := (nestedOf?.certified.refines :
  CertiLean.EndToEnd.ArrayGroundValueInitialRuns nestedOf?.certified.program _
    nestedOf?.certified.statics _ nestedOf?.certified.function _ _)

open Lean in
/--
info: (some #[],
  "EndToEnd.dispatcher with the assumed Array, String and Thunk contracts, under the array tie, and the string and thunk ties where a String or Thunk extern is defined, at in-place pushes only, from the initial memory and the initial source state")
-/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``nestedOf?.certified.refines,
    CertiLeanCertify.claimScope env ``nestedOf?.certified.refines)

end CertiLeanTest.Certify.ArrayGroundValues
