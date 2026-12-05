/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Ownership.Check

/-!
# The name conditions of the `isShared` switch

`ResetSwitch.namesFresh` in `resetSwitch`: every variable `u` that the fast arm projects differs
from `x`, from `c` and from every variable in scope, every variable `z` that the slow arm
increments differs from `c` and from `x`, and `c` is not a variable in scope. The declarations
release the field of `x` in the fast arm (`let u := oproj[0] x; dec u; jmp j x c`), under
`cases x | C`, with the slow arm
`dec x; jmp j ◾ c` and a `resetjp` that stores the owned parameter `y` in both arms of its
reuse switch.

* `releasedFresh` (`u` fresh): accepted (`releasedFresh_accepted`).
* `releasedIntoCheck` (`u` is `c`), `releasedIntoOrigin` (`u` is `x`) and `releasedOverLive`
  (`u` is the live projection `z`): rejected with `Rule.isSharedShape`; all three were accepted
  before the check.
* `maskedIntoCheck` (`z` is `c`): the shape of `reuseSelf` (`tests/LeanCodegenTest/Ownership/
  Check.lean`, accepted) with the projection `z` and the result `c` of `isShared x` both
  `_uniq.13`. `maskedIntoCheck_switch`: the switch is read off and its incremented variable is
  its `c`; `maskedIntoCheck_rejected`: rejected with `Rule.isSharedShape`.
* `checkInScope` (`c` is the borrowed parameter `_uniq.13`): rejected with `Rule.isSharedShape`
  (`checkInScope_rejected`); before the check the walk rejected it with `Rule.entryDomain`.
  `checkInState_not_namesFresh`: `ResetSwitch.namesFresh` fails when `c` is a variable of the
  state.
* `maskedOrigin` (`z` is `x`): rejected with `Rule.isSharedShape` (`maskedOrigin_rejected`),
  as before the check, where the reading of the projections rejected it.
  `maskedOriginSwitch_not_namesFresh`: `ResetSwitch.namesFresh` fails on such a switch in every
  state.
-/

namespace LeanCodegenTest.Ownership.ResetNames

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Source.Ownership
open LeanCodegenTest.Ownership

/-- The fast arm `let u := oproj[0] x; dec u; jmp j x c` with `u = _uniq.index`, `x = _uniq.1`,
`j = _uniq.10` and `c = _uniq.13`. -/
def releaseArm (index : Nat) : Code .impure :=
  .let { fvarId := uniqFVarId index, binderName := `u, type := obj,
         value := .oproj 0 (uniqFVarId 1) }
    (.dec (uniqFVarId index) 1 true false none
      (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)]))

/-- The slow arm `dec x; jmp j ◾ c`. -/
def releaseSlow : Code .impure :=
  .dec (uniqFVarId 1) 1 true false none (.jmp (uniqFVarId 10) #[.erased, .fvar (uniqFVarId 13)])

/-- The reuse switch that stores `y = _uniq.4`: `false => oset t[0] := y; jmp r t` and
`true => let a := ctor C[y]; jmp r a`. -/
def storeBody : Code .impure :=
  reuseWith
    (.oset (uniqFVarId 11) 0 (.fvar (uniqFVarId 4)) (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)]))
    (reuseAlloc #[.fvar (uniqFVarId 4)])

/-- `resetWith` on `x` and the owned `y`, under `cases x | C`, with the fast arm
`releaseArm index`, the slow arm `releaseSlow` and the `resetjp` body `storeBody`. -/
def released (name : Name) (index : Nat) : Decl .impure :=
  mapBody (underCases (ctorInfo `C 0 1))
    (resetWith name [param 4 obj false] storeBody (releaseArm index) releaseSlow)

/-- The fast arm projects into the fresh `u = _uniq.3`. -/
def releasedFresh : Decl .impure := released `releasedFresh 3

/-- `checkDecl` accepts `releasedFresh` with the searched witness. -/
theorem releasedFresh_accepted : ruleOfDecl releasedFresh = none := by decide +kernel

/-- The fast arm projects into `c = _uniq.13`, so the jump passes the field as the flag. -/
def releasedIntoCheck : Decl .impure := released `releasedIntoCheck 13

/-- The search walk rejects `releasedIntoCheck` with `Rule.isSharedShape`. -/
theorem releasedIntoCheck_rejected :
    rejectionIn [releasedIntoCheck] releasedIntoCheck = some .isSharedShape := by
  decide +kernel

/-- The fast arm projects into `x = _uniq.1`, so the jump passes the field as the token. -/
def releasedIntoOrigin : Decl .impure := released `releasedIntoOrigin 1

/-- The search walk rejects `releasedIntoOrigin` with `Rule.isSharedShape`. -/
theorem releasedIntoOrigin_rejected :
    rejectionIn [releasedIntoOrigin] releasedIntoOrigin = some .isSharedShape := by
  decide +kernel

/-- The fast arm projects into the live projection `z = _uniq.2`. -/
def releasedOverLive : Decl .impure := released `releasedOverLive 2

/-- The search walk rejects `releasedOverLive` with `Rule.isSharedShape`. -/
theorem releasedOverLive_rejected :
    rejectionIn [releasedOverLive] releasedOverLive = some .isSharedShape := by
  decide +kernel

/-- The `resetjp` `j (t f)` of `maskedIntoCheck`, with the body `reuseWith (jmp r t)
(let a := ctor C[z]; jmp r a)` on `z = _uniq.13`. -/
def maskedJoin : FunDecl .impure :=
  .mk (uniqFVarId 10) `j #[param 11 tobj false, param 12 u8 false] tobj
    (reuseWith (.jmp (uniqFVarId 20) #[.fvar (uniqFVarId 11)])
      (reuseAlloc #[.fvar (uniqFVarId 13)]))

/-- `let c := isShared x; cases c | false => jmp j x c | true => inc c; dec x; jmp j ◾ c` with
`c = _uniq.13`: the slow arm increments `c`. -/
def maskedNext : Code .impure :=
  .let isSharedCheck (boolCases (uniqFVarId 13)
    (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])
    (.inc (uniqFVarId 13) 1 true false
      (.dec (uniqFVarId 1) 1 true false none
        (.jmp (uniqFVarId 10) #[.erased, .fvar (uniqFVarId 13)]))))

/-- `cases x | C => let z := oproj[0] x; jp j (t f) := maskedJoin.value; maskedNext` with
`z = _uniq.13`, the name of `c`. -/
def maskedIntoCheck : Decl .impure :=
  mapBody (underCases (ctorInfo `C 0 1))
    (decl `maskedIntoCheck [param 1 obj false]
      (.let { projection with fvarId := uniqFVarId 13 } (.jp maskedJoin maskedNext)))

/-- `resetSwitchOf?` reads the switch off `maskedIntoCheck`: it increments only `_uniq.13`,
which is its `c`. -/
theorem maskedIntoCheck_switch :
    (resetSwitchOf? 8 maskedJoin maskedNext).map
        (fun sw => (sw.masked.map (·.name), sw.check.name)) =
      some ([(uniqFVarId 13).name], (uniqFVarId 13).name) := by
  decide +kernel

/-- The search walk rejects `maskedIntoCheck` with `Rule.isSharedShape`. -/
theorem maskedIntoCheck_rejected :
    rejectionIn [maskedIntoCheck] maskedIntoCheck = some .isSharedShape := by
  decide +kernel

/-- `resetWith` on `x` and the owned `y` with `c = _uniq.13` also the name of the borrowed
parameter `_uniq.13`, under `cases x | C`, with the arms of `releasedFresh`. -/
def checkInScope : Decl .impure :=
  mapBody (underCases (ctorInfo `C 0 1))
    (resetWith `checkInScope [param 4 obj false, param 13 obj true] storeBody (releaseArm 3)
      releaseSlow)

/-- The search walk rejects `checkInScope` with `Rule.isSharedShape`. -/
theorem checkInScope_rejected :
    rejectionIn [checkInScope] checkInScope = some .isSharedShape := by
  decide +kernel

/-- `resetWith` on `x` and the owned `y`, under `cases x | C`, with the fast arm `jmp j x c` and
the slow arm `inc x; dec x; jmp j ◾ c`, which increments `x`. -/
def maskedOrigin : Decl .impure :=
  mapBody (underCases (ctorInfo `C 0 1))
    (resetWith `maskedOrigin [param 4 obj false] storeBody
      (.jmp (uniqFVarId 10) #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 13)])
      (.inc (uniqFVarId 1) 1 true false releaseSlow))

/-- The search walk rejects `maskedOrigin` with `Rule.isSharedShape`. -/
theorem maskedOrigin_rejected :
    rejectionIn [maskedOrigin] maskedOrigin = some .isSharedShape := by
  decide +kernel

/-- A switch whose slow arm increments `x = _uniq.1`, the variables of `maskedOrigin`. -/
def maskedOriginSwitch : ResetSwitch :=
  { token := uniqFVarId 11, flag := uniqFVarId 12, check := uniqFVarId 13,
    origin := uniqFVarId 1, released := [], masked := [uniqFVarId 1] }

/-- `ResetSwitch.namesFresh` fails on `maskedOriginSwitch` in every state. -/
theorem maskedOriginSwitch_not_namesFresh (state : State) :
    maskedOriginSwitch.namesFresh state = false := by
  simp [ResetSwitch.namesFresh, maskedOriginSwitch]

/-- A switch with no projections whose `c = _uniq.13` is a variable of the checker state. -/
theorem checkInState_not_namesFresh :
    ({ token := uniqFVarId 11, flag := uniqFVarId 12, check := uniqFVarId 13,
        origin := uniqFVarId 1, released := [], masked := [] } : ResetSwitch).namesFresh
      [(uniqFVarId 13, { kind := .borrowed [] 0 })] = false := by
  decide

end LeanCodegenTest.Ownership.ResetNames
