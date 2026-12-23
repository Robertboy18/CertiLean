/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Header.Blockers

/-!
# Tests of the increments and decrements in `certify --blockers`

The walk of `CertiLeanCertify.Blockers.blockers?` gives the class `rc` to a nonpersistent
decrement and to a nonpersistent increment that adds more than `0x10000`, and no class to a
nonpersistent increment that adds at most `0x10000`, which the counted route takes on the module
route (`BodyModule.checkAt` at `counted = true`, `BodyReadyWith.inc`). The bodies are
compiled at their definitions (`compiler.postponeCompile false`); the `export` attribute turns off
borrow inference, so the owned lists of `dropList` and `pairDrop` are dropped with `dec`.

- `pairOf`, whose body is `inc x` and a constructor, has no blocker. With the count of its
  increment replaced by `1` or `0x10000` it has none; with `0x10001` its increment has the class
  `rc`.
- `dropList`, whose body drops its list by one reference, has no blocker: the contract module route
  takes the decrement of an owned object of any kind. With the decrement by two, or with a known
  layout, it has the class `rc`.
- `pairDrop` has the increment of `pairOf` and the decrement of `dropList`, and no blocker.
- `applyDrop` has the decrement of `dropList` and an application of its closure parameter: the
  decrement has the class `rc`, for no route takes both.

`checkAt_rc_inc_nonpersistent` states the node check that the rule follows, for every body: at
`counted = true`, `BodyModule.checkAt` takes a nonpersistent increment exactly when the profile has
the counts and the increment adds at most `0x10000`.

The checks are `#guard_msgs` of `#eval`s, evaluated when this module is elaborated.
-/

namespace CertiLeanTest.Header.BlockersCounts

open Lean Lean.Compiler.LCNF CertiLeanCertify.Blockers CertiLeanTest.Header.Blockers

set_option compiler.postponeCompile false in
/-- A pair of one list twice. -/
def pairOf (x : List Nat) : List Nat × List Nat := (x, x)

set_option compiler.postponeCompile false in
/-- A byte, with an owned list that the body drops. -/
@[export certilean_test_blockers_drop_list]
def dropList (_l : List Nat) (x : UInt32) : UInt32 := x

set_option compiler.postponeCompile false in
/-- A pair of one list twice, with a second owned list that the body drops. -/
@[export certilean_test_blockers_pair_drop]
def pairDrop (x : List Nat) (_l : List Nat) : List Nat × List Nat := (x, x)

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``pairOf

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``dropList

/-- info: some [] -/
#guard_msgs in
#eval blockersOf ``pairDrop

set_option compiler.postponeCompile false in
/-- An application of a closure, with an owned list that the body drops. -/
@[export certilean_test_blockers_apply_drop]
def applyDrop (f : List Nat → List Nat) (_l x : List Nat) : List Nat := f x

/-- info: some [("rc", "dec _l (by 1, not persistent)")] -/
#guard_msgs in
#eval show CoreM (Option (List (String × String))) from do
  let env ← getEnv
  return (blockers? (Scope.of env env (Compiler.LCNF.impureExt.getState env)) ``applyDrop).map
    (·.toList.map fun blocker => (blocker.kind.text, blocker.node))

/-- An impure body whose first node is an increment, with the count of that increment replaced by
`count`; any other body unchanged. -/
def withIncCount (count : Nat) : Code .impure → Code .impure
  | .inc fvarId _ check persistent next _ => .inc fvarId count check persistent next
  | code => code

/-- The classes and texts of the blockers of `pairOf` (`blockers?`) when its increment adds
`count`. -/
def pairOfAt (count : Nat) : CoreM (Option (List (String × String))) := do
  let env ← getEnv
  let declarations := Compiler.LCNF.impureExt.getState env
  let some declaration := declarations.find? ``pairOf | return none
  let .code code := declaration.value | return none
  let scope := Scope.of env env
    (declarations.insert ``pairOf { declaration with value := .code (withIncCount count code) })
  return (blockers? scope ``pairOf).map
    (·.toList.map fun blocker => (blocker.kind.text, blocker.node))

/-- info: some [] -/
#guard_msgs in
#eval pairOfAt 1

/-- info: some [] -/
#guard_msgs in
#eval pairOfAt 0x10000

/-- info: some [("rc", "inc x (by 65537, not persistent)")] -/
#guard_msgs in
#eval pairOfAt 0x10001

/-- The classes and texts of the blockers of `dropList` when its decrement has the count `count` and
the known layout `objects`. -/
def dropListAt (count : Nat) (objects : Option Nat) :
    CoreM (Option (List (String × String))) := do
  let env ← getEnv
  let declarations := Compiler.LCNF.impureExt.getState env
  let some declaration := declarations.find? ``dropList | return none
  let .code (.dec fvarId _ check persistent _ next _) := declaration.value | return none
  let scope := Scope.of env env (declarations.insert ``dropList
    { declaration with value := .code (.dec fvarId count check persistent objects next) })
  return (blockers? scope ``dropList).map
    (·.toList.map fun blocker => (blocker.kind.text, blocker.node))

/-- info: some [] -/
#guard_msgs in
#eval dropListAt 1 none

/-- info: some [("rc", "dec _l (by 2, not persistent)")] -/
#guard_msgs in
#eval dropListAt 2 none

/-- info: some [("rc", "dec _l (by 1, not persistent)")] -/
#guard_msgs in
#eval dropListAt 1 (some 2)

section

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
  CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

/-- At `counted = true`, `BodyModule.checkAt` takes a nonpersistent increment exactly when the
profile has the counts of the ownership header (`BodyProfile.counts`), the increment adds at most
`0x10000` and the rest of the body passes: the rule of the walk for an increment. -/
theorem checkAt_rc_inc_nonpersistent {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (next : BodyWitness) (objectId : FVarId)
    (count : Nat) (check : Bool) (rest : Code .impure) :
    module.checkAt profile P callee true (.rc next) (.inc objectId count check false rest) =
      (profile.counts.isSome && decide (count ≤ 0x10000) &&
        module.checkAt profile P callee true next rest) := by
  simp [BodyModule.checkAt, BodyModule.checkAtWith, BodyModule.checkBody]

end

end CertiLeanTest.Header.BlockersCounts
