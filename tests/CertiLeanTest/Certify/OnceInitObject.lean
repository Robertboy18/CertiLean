/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The initializer of an object once cell built from constructors

`withBig x` is `(x, (3000000000, 1))`: the compiler extracts the pair `(3000000000, 1)` into the
closed term `withBig._closed_0`, whose body is two `Nat` literals and a constructor application.
The literal `3000000000` is over `2 ^ 31`, so the closed term is not a simple ground value and the
body of `withBig` reads it through its object once cell (`lean_obj_once`) before the constructor
application of the result. certify states the cold claim `refines_cold` of the read
(`OnceCellsCallRefines` under the premise `ObjectInitRefines` of the initializer), and, since the
body of the closed term is built from constructors only (`EndToEnd.constructorsCheck`), the
declarations of its initializer (`Tactic.Certify.Once.objectInitRefines`): `CallRefines` of it on
the line route, `init_refines`, the premise `ObjectInitRefines` at the source runs
`EndToEnd.ClosedInitRun` of its body, and `refines_cold_closed`, the cold claim with that premise
discharged, and `refines_initial_closed`, that claim from the initial memory of the program with
no premise (`OnceObjectInitialRefines`), the principal claim. The examples check the statements of
`init_refines`, `refines_cold_closed` and `refines_initial_closed`; that
`withString`, whose closed term reads the closed term of a string, gets no `refines_cold_closed`,
no `refines_initial_closed` and no `refines_initial_nested`;
`constructorsCheck` on a body it rejects, a string literal; and `constructorsCheck` on a call of a
function in its list of cells, which it takes, and of one outside it, which it rejects.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceInitObject

/-- A pair of `x` and the closed pair `(3000000000, 1)`. -/
def withBig (x : Nat) : Nat × (Nat × Nat) := (x, (3000000000, 1))

/-- A pair of `x` and the closed pair `("a", 3000000000)`. -/
def withString (x : Nat) : Nat × (String × Nat) := (x, ("a", 3000000000))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withBig

/-- The initializer of the once cell of `withBig._closed_0` refines the source runs of its body
(`ObjectInitRefines` at `ClosedInitRun`). -/
example : ObjectInitRefines withBig.certified.init._closed_0.certified.input.program
    withBig.certified.init._closed_0.certified.input.function
    (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
      withBig.certified.init._closed_0.certified.input.code) ImpureType.object :=
  withBig.certified.init._closed_0.certified.init_refines

/- `refines_cold_closed` of `withBig` is `OnceCellsCallRefines` under the three premises on
the stored value of `_closed_0` (the map of names to values, its type, an object): the premises on
the initializer are discharged. -/
run_meta do
  let info ← getConstInfo ``withBig.certified.refines_cold_closed
  Meta.forallTelescope info.type fun xs body => do
    unless xs.size == 3 && body.isAppOf ``OnceCellsCallRefines do
      throwError "unexpected statement of refines_cold_closed: {info.type}"

/-- `refines_initial_closed` of `withBig`, its principal claim, has no premise: the cold claim
from the initial memory of the program at every stored object (`OnceObjectInitialRefines`), at the
cell of `_closed_0` (for some slot and cell identifiers), the IR type `object` of its read and the
source runs of its initializer. -/
example : ∃ slot cell, OnceObjectInitialRefines withBig.certified.program
    (`CertiLeanTest.Certify.OnceInitObject.withBig._closed_0, slot, cell) ImpureType.object
    (onceInitsAt `CertiLeanTest.Certify.OnceInitObject.withBig._closed_0
      (ClosedInitRun withBig.certified.init._closed_0.certified.input.declaration
        withBig.certified.init._closed_0.certified.input.code))
    withBig.certified.function withBig.certified.declaration withBig.certified.code :=
  ⟨_, _, withBig.certified.refines_initial_closed⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withString

/- The closed term of `withString` reads the closed term of `"a"`, which `constructorsCheck`
rejects: certify states its cold claim `refines_cold`, no `refines_cold_closed` and, since that
closed term is no constructor application over small `Int` closed terms, no
`refines_initial_nested`. -/
run_meta do
  let env ← getEnv
  unless env.contains ``withString.certified.refines_cold do
    throwError "no cold claim at the object once read of withString"
  let closed := `CertiLeanTest.Certify.OnceInitObject.withString.certified.refines_cold_closed
  if env.contains closed then
    throwError "a refines_cold_closed claim at the closed term of withString"
  let initial := `CertiLeanTest.Certify.OnceInitObject.withString.certified.refines_initial_closed
  if env.contains initial then
    throwError "a refines_initial_closed claim at the closed term of withString"
  let nested := `CertiLeanTest.Certify.OnceInitObject.withString.certified.refines_initial_nested
  if env.contains nested then
    throwError "a refines_initial_nested claim at the closed term of withString"

/-- `constructorsCheck` takes a `Nat` literal returned from its `let`. -/
example : constructorsCheck [] []
    (.let { fvarId := ⟨`x⟩, binderName := `x, type := ImpureType.object,
            value := .lit (.nat 1) } (.return ⟨`x⟩)) = true := rfl

/-- `constructorsCheck` rejects a string literal, which allocates a string object. -/
example : constructorsCheck [] []
    (.let { fvarId := ⟨`x⟩, binderName := `x, type := ImpureType.object,
            value := .lit (.str "a") } (.return ⟨`x⟩)) = false := rfl

/-- `constructorsCheck` takes a call without arguments of a function in its list `cells`. -/
example : constructorsCheck [`c] []
    (.let { fvarId := ⟨`x⟩, binderName := `x, type := ImpureType.object,
            value := .fap `c #[] } (.return ⟨`x⟩)) = true := rfl

/-- `constructorsCheck` rejects a call of a function that is not in its list `cells`. -/
example : constructorsCheck [`c] []
    (.let { fvarId := ⟨`x⟩, binderName := `x, type := ImpureType.object,
            value := .fap `d #[] } (.return ⟨`x⟩)) = false := rfl

end CertiLeanTest.Certify.OnceInitObject
