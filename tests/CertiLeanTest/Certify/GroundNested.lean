/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Base.Kernel
import CertiLeanCertify.Claim

/-!
# The ground route at nested constructor statics, from the initial memory

`pickOptions` cases on a `Bool` and returns the closed term `some (some 1)` or `some (some 2)`:
each is a constructor static whose field is the address of another closed term (`some 1`,
`some 2`), which no body reads but the field names. The table `pickOptions.certified.statics` of
the ground route holds those closed terms too (`Verdict.closedReads`), and `certilean`
claims the run from the initial memory of the program and the initial source state of the world
where each static holds its constructor object, with no premise about the caller world
(`EndToEnd.GroundValueConstructorInitialRuns`, by
`EndToEnd.Closing.Input.CalleeEntryReady.groundValueConstructorInitialRuns`, after the kernel's
checks `Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck` of the statics).

`constOptions` returns the closed term `some (some 3)` whatever its argument. The compiler moves
the body of a function that uses none of its parameters into an auxiliary declaration
`constOptions._redArg` (arity reduction), and the body of `constOptions` reads the closed term
`constOptions._closed_0`, a call of that auxiliary that the module initializer runs: a once cell,
not a ground static. The once route takes it (`EndToEnd.OnceCallRefines` under `OnceStatics.Warm`),
so the ground claim of a body that reads a static and returns it
(`EndToEnd.GroundValueReadInitialRuns`) is not the claim of this function.

`readOptions` reads the declaration `nestedOptions` and returns it, a body that reads a static
and returns it (`EndToEnd.readReturn?`). The compiler extracts the closed terms of `nestedOptions`
into `nestedOptions._closed_0` and `nestedOptions._closed_1`, and the body of `nestedOptions` reads
`nestedOptions._closed_1` and returns it. So `nestedOptions` is neither a string static nor a
constructor static (`EndToEnd.constructorStatic?`), its table fails
`Closing.Input.groundValueCheck`, and the claim of `readOptions` is the ground claim at the initial
memory from every caller world that places the statics (`EndToEnd.GroundInitialRefines`), not the
run of `EndToEnd.GroundValueReadInitialRuns`.

`pickOptions` is an example: its claim is the library theorem for every body of the ground route
whose statics pass the two checks, in any program.
-/

namespace CertiLeanTest.Certify.GroundNested

/-- A nested option of a `Bool`: two closed terms whose fields are closed terms. -/
def pickOptions (b : Bool) : Option (Option Nat) :=
  if b then some (some 1) else some (some 2)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickOptions
#assert_axioms pickOptions.certified.refines pickOptions.certified.total

/-- The table of the ground statics of `pickOptions`: the two closed terms its body reads and the
two closed terms of their fields. -/
example : pickOptions.certified.statics.length = 4 := rfl

/-- The claim of `pickOptions` is the run from the initial memory of the ground route at the
constructor objects of its statics, with no string static. -/
example := (pickOptions.certified.refines :
  CertiLean.EndToEnd.GroundValueConstructorInitialRuns pickOptions.certified.program
    pickOptions.certified.record.internalized.declarations.toList pickOptions.certified.statics []
    pickOptions.certified.function pickOptions.certified.declaration pickOptions.certified.code)

/-- info: (some #[], "EndToEnd.dispatcher at the initial memory") -/
#guard_msgs in
open Lean in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``pickOptions.certified.refines,
    CertiLeanCertify.claimScope env ``pickOptions.certified.refines)

/-- A nested option closed term, whatever the argument. -/
def constOptions (_n : Nat) : Option (Option Nat) := some (some 3)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean constOptions

-- The claim of `constOptions`, whose body reads the once cell of a call, is that of the once
-- route, under `OnceStatics.Warm` of the caller world.
/-- info: (some #["OnceStatics.Warm caller"], "EndToEnd.dispatcher") -/
#guard_msgs in
open Lean in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``constOptions.certified.refines,
    CertiLeanCertify.claimScope env ``constOptions.certified.refines)

/-- A nested option closed term, as a declaration of its own. -/
def nestedOptions : Option (Option Nat) := some (some 5)

/-- `nestedOptions`, whatever the argument. -/
def readOptions (_n : Nat) : Option (Option Nat) := nestedOptions

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readOptions
#assert_axioms readOptions.certified.refines readOptions.certified.total

/-- The body of `readOptions` reads `nestedOptions` and returns it. -/
example : CertiLean.EndToEnd.readReturn? readOptions.certified.code = some ``nestedOptions := rfl

/-- The table of the ground statics of `readOptions` is `nestedOptions` alone: it is not a
constructor static, so no field of it names a closed term. -/
example : readOptions.certified.statics.length = 1 := rfl

/-- The claim of `readOptions` is the ground claim at the initial memory from every caller world
that places its statics. -/
example := (readOptions.certified.refines :
  CertiLean.EndToEnd.GroundInitialRefines readOptions.certified.program readOptions.certified.statics
    readOptions.certified.function readOptions.certified.declaration readOptions.certified.code)

/-- info: (some #[], "EndToEnd.dispatcher at the initial memory") -/
#guard_msgs in
open Lean in
#eval show CoreM _ from do
  let env ← getEnv
  return (CertiLeanCertify.claimPremises env ``readOptions.certified.refines,
    CertiLeanCertify.claimScope env ``readOptions.certified.refines)

end CertiLeanTest.Certify.GroundNested

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- `GroundValueConstructorInitialRuns.groundValueReadInitialRuns` at a member of the table with
its identifier: the theorem takes a table that has some entry of the name, and the member is one
(`List.any_eq_true`). -/
example {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (runs : GroundValueConstructorInitialRuns program declarations pointers strings function
      declaration code)
    {name : Name} (returns : readReturn? code = some name) {identifier : Clight.Ident}
    (member : (name, identifier) ∈ pointers) :
    GroundValueReadInitialRuns program declarations pointers strings function declaration code :=
  runs.groundValueReadInitialRuns returns
    (List.any_eq_true.mpr ⟨(name, identifier), member, decide_eq_true rfl⟩)

end CertiLean.EndToEnd
