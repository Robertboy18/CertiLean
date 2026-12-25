/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The once read beside nonpersistent increments

A body that reads a closed term through its once cell (`lean_obj_once`), maybe ground statics
through their globals, and also increments an owned argument (`inc x`, not persistent) is
certified by the once route at `counted = true` (`BodyModule.validateAt`): its claim is
`EndToEnd.WarmCountedRefines`, compiler IR → C refinement under the premises that the statics read are placed
(`StaticValues.PlacedAt`), that the once cells read are warm (`OnceStatics.Warm`) and that the
caller's memory holds the count of each object of the source heap (`CountsReady 0`), by
`Closing.Input.CalleeEntryReady.onceCellsCountedRefines`. The theorem covers every body that the
validator takes at `counted = true` with once reads and ground statics or header calls; the
functions here are examples of it. `twiceBig` returns its argument twice beside a closed integer
and is certified; `tripleBig` also reads the ground static of a closed list and is certified.
`addTwice` also calls `Int32.add`, a function of `lean.h` with a header row: certify states
`links`, certifies the body at the function map of the links and states the same claim by the
same theorem at the links, whose linked calls are counted runs
(`Closing.Input.CalleeEntryReady.countedCallsRefine_warmLinks`). `bothBig` calls `Int32.add` and
reads a ground static beside its once cells and is certified by the same theorem at both the
statics and the links. `staticTwice` reads a ground
static and no closed term through a once cell, which the once route does not take. It stores the
read whole in a constructor field, a use of the read, so the covered read route takes it with the
read owned (`checkPersistentReads`): it is certified with the claim of owned reads,
`ReadCallRefines`.
-/

namespace CertiLean.Tactic.OnceCountedTests

/-- The argument twice and a closed integer: the body increments `n` and reads the closed term of
the literal through its once cell. -/
def twiceBig (n : Nat) : Nat × Nat × Int := (n, n, 200000000000000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twiceBig

/-- `refines` of `twiceBig` is `WarmCountedRefines` at every value of the once cells. -/
example :=
  (twiceBig.certified.refines :
    ∀ _, _ → EndToEnd.WarmCountedRefines twiceBig.certified.program _ _
      twiceBig.certified.function twiceBig.certified.declaration twiceBig.certified.code)

/-- The argument twice and a sum of `Int32`s: the body reads the closed term of `15 : Int32`
through its once cell, calls `Int32.add` and increments `y`. -/
def addTwice (x : Int32) (y : Int) : Int × Int × Int32 := (y, y, x + 15)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addTwice

/-- `refines` of `addTwice` is `WarmCountedRefines` at every value of the once cells. -/
example :=
  (addTwice.certified.refines :
    ∀ _, _ → EndToEnd.WarmCountedRefines addTwice.certified.program _ _
      addTwice.certified.function addTwice.certified.declaration addTwice.certified.code)

open Lean in
run_meta do
  -- The body of `addTwice` is certified at the function map of its header links.
  let f := `CertiLean.Tactic.OnceCountedTests.addTwice.certified
  let some bodyReady := (← getEnv).find? (f ++ `body_ready) | throwError "no {f ++ `body_ready}"
  unless bodyReady.type.getUsedConstants.contains (f ++ `links) do
    throwError "the body of addTwice is not certified at the function map of its links"

/-- The argument, a list of the argument and a literal, and a closed integer: the body increments
`n`, reads the closed tail `[7]` through its ground static and the closed integer through its once
cell. -/
def tripleBig (n : Nat) : Nat × List Nat × Int := (n, [n, 7], 100000000000000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tripleBig

/-- `refines` of `tripleBig` is `WarmCountedRefines` at every value of both tables. -/
example :=
  (tripleBig.certified.refines :
    ∀ _, _ → EndToEnd.WarmCountedRefines tripleBig.certified.program _ _
      tripleBig.certified.function tripleBig.certified.declaration tripleBig.certified.code)

/-- A constant with a ground static, as `Array.replicate 3 7`. -/
def sevens : Array Nat := Array.replicate 3 7

/-- A ground static and the argument twice: the body reads `sevens` through its static and
increments `n`, and reads no closed term through a once cell, so the once route does not take it.
The covered read route takes it with the read owned. -/
def staticTwice (n : Nat) : Array Nat × Nat × Nat := (sevens, n, n)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean staticTwice

-- `staticTwice` has the claim of owned reads.
run_meta do
  unless ((← Lean.getConstInfo ``staticTwice.certified.refines).type.find?
      (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines)).isSome do
    throwError "staticTwice.certified.refines is not stated in ReadCallRefines"

/-- The sum of an `Int32` and `15`, the argument, a list of the argument and a literal, and a
closed integer: the body calls a header link, reads a ground static and the once cells, and
increments `n`. -/
def bothBig (x : Int32) (n : Nat) : Int32 × Nat × List Nat × Int :=
  (x + 15, n, [n, 7], 100000000000000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bothBig

/-- `refines` of `bothBig` is `WarmCountedRefines` at every value of both tables. -/
example :=
  (bothBig.certified.refines :
    ∀ _, _ → EndToEnd.WarmCountedRefines bothBig.certified.program _ _
      bothBig.certified.function bothBig.certified.declaration bothBig.certified.code)

end CertiLean.Tactic.OnceCountedTests
