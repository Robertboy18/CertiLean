/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The join route's claim from cold or warm once cells

On the join route with once reads, `certilean` states `f.certified.refines` from the caller
worlds whose once cells are warm (`EndToEnd.OnceCallRefines`). At a body whose once reads are
scalar once reads at its head, after the join points it declares first, if any, and before the
other join points and the calls, it also states `f.certified.refines_cold`
(`Closing.Input.CalleeEntryReady.joinOncesColdRefine_profile`), from every caller world whose
cells are cold or warm (`EndToEnd.OnceColdCallRefines`), under the premise
`EndToEnd.OnceInitRefines` on the initializer of each read, and `f.certified.refines_initial`, the
same claim from the initial memory of the program (`EndToEnd.OnceInitialRefines`).

* `pickJ` is a `@[noinline]` function from `Bool` to `Char`, so Lean's compiler does not fold
  `pickJ true`: `coldJoin` reads the closed term through `lean_uint32_once` at the head of its body,
  before its join point, which reads the value too, and its arms call `UInt32.add` and
  `UInt32.sub`. Certify states `refines_cold`, with one premise `GeneratedValueType` and one premise
  `OnceInitRefines`, and `refines_initial` (`coldReads`).
* `jumpFirst` adds `1` after the join instead of the value: Lean's compiler declares the join
  point, which does not read the value, before the once read. Certify states `refines_cold` with
  the same premises, the join declared before the read (`coldReads`).
* `readInJoin` reads the closed term `pickN 7` only inside its join point, after the branch: the
  read is not at the head of the body, so certify states `refines` from warm cells and no
  `refines_cold` (`warmOnly`).
-/

namespace JoinPointCold

/-- `'a'` or `'b'`, kept as a call by `@[noinline]`. -/
@[noinline] def pickJ (b : Bool) : Char := if b then 'a' else 'b'

/-- The closed term `pickJ true` read first, then a join point that adds it to the sum or
difference with it. -/
def coldJoin (a b : Bool) (n : UInt32) : UInt32 :=
  let c := (pickJ true).val
  (if a && b then n + c else n - c) + c

/-- The closed term `pickJ true` read after the declaration of the join point that adds `1`. -/
def jumpFirst (a b : Bool) (n : UInt32) : UInt32 :=
  let c := (pickJ true).val
  (if a && b then n + c else n - c) + 1

/-- `'a'` or `'b'`, kept as a call by `@[noinline]`. -/
@[noinline] def pickN (k : Nat) : Char := if k == 7 then 'a' else 'b'

/-- The closed term `pickN 7` read inside the join point that adds it after the branch. -/
def readInJoin (a b : Bool) (n : UInt32) : UInt32 :=
  (if a && b then n + 1 else n - 1) + (pickN 7).val

end JoinPointCold

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean JoinPointCold.coldJoin

/-- `coldReads name`: certify's `refines_cold` of `name` is the claim `OnceColdCallRefines` with
one premise `GeneratedValueType` and one premise `OnceInitRefines`, and its `refines_initial` is
the claim `OnceInitialRefines` from the initial memory of the program. -/
def JoinPointCold.coldReads (name : Lean.Name) : Lean.Meta.MetaM Unit := do
  let info ← Lean.getConstInfo (name ++ `certified.refines_cold)
  Lean.Meta.forallTelescope info.type fun premises claim => do
    let mut typed : Nat := 0
    let mut initRefines : Nat := 0
    for premise in premises do
      let type ← Lean.Meta.inferType premise
      if type.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType then
        typed := typed + 1
      if type.isAppOf ``CertiLean.EndToEnd.OnceInitRefines then initRefines := initRefines + 1
    unless typed == 1 && initRefines == 1 do
      throwError "refines_cold of {name} has {typed} premises GeneratedValueType and \
        {initRefines} premises OnceInitRefines, not 1 each"
    unless claim.isAppOf ``CertiLean.EndToEnd.OnceColdCallRefines do
      throwError "refines_cold of {name} states {claim}"
  let initial ← Lean.getConstInfo (name ++ `certified.refines_initial)
  unless initial.type.getForallBody.getAppFn.constName? ==
      some ``CertiLean.EndToEnd.OnceInitialRefines do
    throwError "refines_initial of {name} is not an OnceInitialRefines claim"

run_meta JoinPointCold.coldReads `JoinPointCold.coldJoin

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean JoinPointCold.jumpFirst

run_meta JoinPointCold.coldReads `JoinPointCold.jumpFirst

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean JoinPointCold.readInJoin

/-- `warmOnly name`: certify states `refines` of `name` and no `refines_cold`. -/
def JoinPointCold.warmOnly (name : Lean.Name) : Lean.Meta.MetaM Unit := do
  let env ← Lean.getEnv
  unless env.contains (name ++ `certified.refines) do throwError "{name} has no refines"
  if env.contains (name ++ `certified.refines_cold) then throwError "{name} has refines_cold"

run_meta JoinPointCold.warmOnly `JoinPointCold.readInJoin
