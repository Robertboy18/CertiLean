/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Kernel

/-!
# Tests for the heartbeat counts of synchronous kernel checks

`addDecl` starts each check from a kernel step count of zero with `Elab.async` off too, while pure
kernel calls in a row share one count: at `maxHeartbeats 20`, three checks of `big 240 = 240` in a
row pass through `addDecl`, the second of two through `Kernel.Environment.addDecl` runs out, and
one of `big 400 = 400` runs out through `addDecl`, with an error that `isKernelLimit` takes for a
kernel limit, unlike the type mismatch of `big 10 = 11`.

A synchronous `addDecl` adds the allocations of its check to the elaboration's count
(`IO.getNumHeartbeats`); `addDeclSync` adds them to `allHeartbeats` only. Inside
`withOwnHeartbeats` the elaboration's limit holds from the count used before it: allocations past
the limit inside stop it, fewer do not, and allocations that pass it only with those before stop
it too; after it the elaboration's count is the one before it. Examples of the mechanism, not a
result for every check.

The kernel stops a check at its steps, not at its allocations: one that runs out of the
`1000 * 100` steps of `maxHeartbeats 100` on `big 2000 = 2000` allocates two to three small objects
a step, and one that runs out of `1000 * 400` on the sum of the lists of 3,000 structures (`cells`)
four to five, fewer than `kernelHeartbeatsPerStep`, the allocations a step that `kernelStepLimit`
allows a check under a limit.

No check starts at a spent limit, which is a count at the limit and not only past it
(`limitSpent`): `Core.checkMaxHeartbeats` accepts the count at the limit. With one heartbeat left a
check starts, with at least 1,000 steps (`kernelStepLimit`); with none left it does not run
(`withinLimit`, `startsAt`).
-/

set_option Elab.async false

namespace CertiLean.Tactic.HeartbeatsTests

open Lean CertiLean.EndToEnd

/-- `n`, by recursion: the kernel unfolds `big n` `n` times. -/
def big : Nat → Nat
  | 0 => 0
  | n + 1 => big n + 1

/-- The theorem `name : big n = n`, by `Eq.refl`. -/
def bigTheorem (name : Name) (n : Nat) : Declaration :=
  let nat := mkConst ``Nat
  .thmDecl {
    name, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (.app (mkConst ``big) (mkNatLit n)) (mkNatLit n)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n) }

/-- Whether `addDecl` checks `bigTheorem name n` at `maxHeartbeats 20`, synchronously. -/
def checks (name : Name) (n : Nat) : CoreM Bool := do
  try
    withOptions (fun o => Elab.async.set (maxHeartbeats.set o 20) false)
      (addDecl (bigTheorem name n))
    return true
  catch _ => return false

/-- Whether `addDecl` fails on `name : big n = m` (`bigTheorem name n` with `m` on the right) at
`maxHeartbeats 20` with one of the kernel's limits (`isKernelLimit`). -/
def limitError (name : Name) (n m : Nat) : CoreM Bool := do
  let .thmDecl value := bigTheorem name n | return false
  try
    withOptions (fun o => Elab.async.set (maxHeartbeats.set o 20) false)
      (addDecl (.thmDecl { value with type := .app value.type.appFn! (mkNatLit m) }))
    return false
  catch error => isKernelLimit error

/-- Whether the kernel checks `bigTheorem name n` in `env` at `maxHeartbeats 20`. -/
def kernelChecks (env : Kernel.Environment) (name : Name) (n : Nat) : Bool :=
  Kernel.Environment.addDecl env (maxRecDepth.set (maxHeartbeats.set {} 20) 100000)
    (bigTheorem name n) matches .ok _

run_meta do
  let results := [← checks `core₁ 240, ← checks `core₂ 240, ← checks `core₃ 240]
  unless results == [true, true, true] do
    throwError "three checks through addDecl in a row: {results}"
  if ← checks `core₄ 400 then throwError "big 400 fits in maxHeartbeats 20"
  unless ← limitError `core₅ 400 400 do throwError "the kernel's timeout is not a kernel limit"
  if ← limitError `core₆ 10 11 then throwError "a type mismatch is a kernel limit"
  let env := (← getEnv).toKernelEnv
  let results := [kernelChecks env `pure₁ 240, kernelChecks env `pure₂ 240]
  unless results == [true, false] do
    throwError "two pure kernel checks in a row: {results}"

/-- The heartbeats that `x` adds to the elaboration's count and to `allHeartbeats`. -/
def added (x : CoreM Unit) : CoreM (Nat × Nat) := do
  let count ← IO.getNumHeartbeats
  let all ← allHeartbeats
  x
  return ((← IO.getNumHeartbeats) - count, (← allHeartbeats) - all)

run_meta do
  let (count, all) ← added (addDecl (bigTheorem `plain 2000))
  unless count ≥ 100000 && all ≥ 100000 do
    throwError "a synchronous addDecl adds {count} to the count, {all} in all"
  let (count, all) ← added (addDeclSync (bigTheorem `sync 2000))
  unless count < 1000 && all ≥ 100000 do
    throwError "addDeclSync adds {count} to the count, {all} in all"

/-- `x` at a limit of 50000 heartbeats from now, and whether it stops at the limit. -/
def stops (x : CoreM Unit) : CoreM Bool := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := 50000 })
    (tryCatchRuntimeEx (x *> pure false) fun error => pure error.isMaxHeartbeat)

/-- Allocate `k` list cells, then check the elaboration's limit. -/
def allocate (k : Nat) : CoreM Unit := do
  unless (List.range k).length == k do throwError "List.range {k}"
  Core.checkMaxHeartbeats "allocate"

run_meta do
  let own (k : Nat) : CoreM Unit := discard <| withOwnHeartbeats (allocate k)
  let results := [← stops (own 200000), ← stops (own 20000), ← stops (allocate 40000 *> own 20000)]
  unless results == [true, false, true] do
    throwError "the limit inside withOwnHeartbeats: {results}"
  let (count, all) ← added (own 200000)
  unless count < 1000 && all ≥ 200000 do
    throwError "withOwnHeartbeats adds {count} to the count, {all} in all"

/-- A key and a list. -/
structure Cell where
  key : Nat
  val : List Nat

/-- The sum of the lengths of the lists of `n` cells. -/
def cells (n : Nat) : Nat :=
  ((List.range n).map fun k => Cell.mk k [k, k + 1]).foldl (fun a c => a + c.val.length) 0

/-- The allocations of a synchronous `addDecl` of `decl` at `maxHeartbeats k`, if the kernel runs
out of its `1000 * k` steps (`isKernelLimit`). -/
def stoppedAllocations (decl : Declaration) (k : Nat) : CoreM (Option Nat) := do
  let before ← IO.getNumHeartbeats
  let stopped ← try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o k) false) (addDecl decl)
      pure false
    catch error => isKernelLimit error
  let after ← IO.getNumHeartbeats
  return if stopped then some (after - before) else none

run_meta do
  let some used ← stoppedAllocations (bigTheorem `bigSteps 2000) 100
    | throwError "big 2000 fits in maxHeartbeats 100"
  unless 2 * 100000 ≤ used && used < kernelHeartbeatsPerStep * 100000 do
    throwError "100000 steps of big 2000 allocate {used}"
  let .thmDecl value := bigTheorem `cellSteps 6000 | throwError "bigTheorem"
  let nat := mkConst ``Nat
  let type := mkApp3 (mkConst ``Eq [1]) nat (.app (mkConst ``cells) (mkNatLit 3000)) (mkNatLit 6000)
  let some used ← stoppedAllocations (.thmDecl { value with type }) 400
    | throwError "cells 3000 fits in maxHeartbeats 400"
  unless 4 * 400000 ≤ used && used < kernelHeartbeatsPerStep * 400000 do
    throwError "400000 steps of cells 3000 allocate {used}"

/-- A context at a limit of `limit` heartbeats counted from 5. -/
def limitedTo (limit : Nat) : Core.Context :=
  { fileName := "", fileMap := default, initHeartbeats := 5, maxHeartbeats := limit }

/-- info: [false, true, true, false] -/
#guard_msgs in
#eval [limitSpent 104 (limitedTo 100), limitSpent 105 (limitedTo 100),
  limitSpent 106 (limitedTo 100), limitSpent 1000 (limitedTo 0)]

/-- info: [1, 1, 2] -/
#guard_msgs in
#eval [kernelStepLimit 104 (limitedTo 100), kernelStepLimit 5 (limitedTo 11999),
  kernelStepLimit 5 (limitedTo 12000)]

/-- Whether `withinLimit` runs a check that starts when `spent` of a limit of a million is spent,
and whether the check of the limit stops it. -/
def startsAt (spent : Nat) : CoreM (Bool × Bool) := do
  let started ← IO.mkRef false
  let count ← IO.getNumHeartbeats
  let limit := 1000000
  let stopped ← tryCatchRuntimeEx
    (withReader ({ · with initHeartbeats := count, maxHeartbeats := limit }) do
      discard <| withinLimit (count + spent) (started.set true)
      return false)
    fun error => return error.isMaxHeartbeat
  return (← started.get, stopped)

/-- info: [(true, false), (false, true), (false, true)] -/
#guard_msgs in
#eval return [← startsAt 999999, ← startsAt 1000000, ← startsAt 1000001]

end CertiLean.Tactic.HeartbeatsTests
