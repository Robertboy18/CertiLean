/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.BoundedHeartbeats
import CertiLean.Tactic.Kernel
import CertiLeanCertify.Context

/-!
# The steps of a publication retry share one allowance

`certify` runs each step of the linked retry of a publication in its own `Context.run`, all with
the start of the retry (`Context.start`), so that together they spend at most the allowance of the
retry: twice `--linked-heartbeats`, or what is left of `--publication-budget` when that is less.

`outcomes` runs one action after another, each spending some thousands of heartbeats, under one
allowance of 10 thousand. Shared, the first spends 6 thousand, the second is stopped after about
4 of its 6, and the third does not start; the errors of the last two are runtime exceptions
(`runtimeException?`), which the retry takes as a limit reached: the function keeps its first
verdict. Not shared, each action has the whole allowance and all three run.

`secondAttempt` runs, in one `Context.run` under an allowance of 10 thousand, an attempt that the
limit stops and then a second attempt without the heartbeats of the first (`skipHeartbeats`), as a
decision tries another form after a failed one. `freshAttempt` spends 6 thousand and then runs an
attempt of 6 thousand counted from its own start (`withFreshHeartbeats`), as `tryFresh` does.
Shared, the action runs under `certified.sharedHeartbeats`: the second attempt counts the
heartbeats of the first, the fresh attempt has the 4 thousand left, and both are stopped. Not
shared, each has the whole allowance and runs.

The kernel's synchronous checks count toward these allowances too: under a limit of `Context.run`
(`certified.checkHeartbeats`) and under `certified.sharedHeartbeats` they have no count of their
own. `checked n` is such a check of `n` thousand heartbeats, through `withOwnHeartbeats` as
`addDeclSync`'s, with the check of the limit that the elaboration after it makes. `runChecks` runs
checks in turn: in a `Context.run` under 10 thousand, three of 4 thousand are stopped at the third,
shared or not, and under 20 thousand they cost 12 thousand (`allHeartbeats`), counted once; in an
elaboration with no `Context.run` (`underLimit`, as `certified_decide` under the file's
`maxHeartbeats`) each check has a count of its own and all three run. Actions whose checks spend
6 thousand each share the allowance of a retry as `spend` does (`outcomes` with `step := checked`).
`failedCheck` runs an attempt whose check spends 6 thousand and that is then rejected and dropped,
and a second attempt of 6 thousand: shared, the second counts the heartbeats of the dropped
attempt's check and is stopped. kernel_eval's split fallback counts the dropped parts the same way
(`skipHeartbeats`). A check checks the limit after it too: `lastCheck` is a check with no check of
the limit after it, and the second of two of 6 thousand is stopped all the same.

The kernel stops a check at its steps, which allocate three to five small objects each
(`CertiLeanTest/Tactic/Heartbeats.lean`), so the steps of a check have a sixth of what is left of
the allowance (`kernelStepLimit`): `kernelCheck` spends some thousands and then checks
`big n = n`, with `, over` when the action spent more than the allowance. `big 240 = 240` takes
the kernel between 10 and 20 thousand steps: under an allowance of 1000 thousand it is checked,
and with 995 thousand spent it stops at the kernel's limit, shared or not; with no allowance
(`certified_decide`'s case) it has the option's 200000. `big 2000 = 2000` takes more than 100
thousand steps: under an allowance of 200 thousand it stops at the kernel's limit within the
allowance. A check does not start once the allowance is spent: with 12 thousand of 10 spent and no
check of the limit (`unchecked`), the check of `big 10 = 10` is stopped before it starts.

An optional attempt of a decision, such as a closed claim, runs under a share of what is left of the
allowance, counted from its start (`boundedHeartbeats`). `boundedAttempt` spends some thousands
that no check reads, as the allocations of a kernel check can pass the limit before the next check
reads it, and then runs an attempt of `second` thousand under such a share. With the allowance
spent, or a share that rounds to zero, the attempt has a limit of one heartbeat and is stopped at its
first check, shared or not, where a limit of zero would be no limit in Lean; with 8 thousand left,
half of them let an attempt of 3 thousand run.

`readsExt` reads the syntax of the conv tactic `ext`, a once cell of `Init.Conv` whose publication
order reads `Lean.binderIdent` of `Init.Notation`, so `certify` retries it with that constant
linked. `lake exe certify --timings --publication-budget 1 CertiLeanTest.Certify.PublicationBudget`
gives the retry an allowance of one thousand heartbeats, which its first step spends: the standard
error gets `certify: CertiLeanTest.PublicationBudget.readsExt linked retry reached a limit`, and
the function keeps the claim of its first decision.
-/

namespace CertiLeanTest.PublicationBudget

open Lean Elab CertiLeanCertify
open CertiLean.Tactic.Certify (boundedHeartbeats skipHeartbeats withFreshHeartbeats)
open CertiLean.EndToEnd (addDeclSync allHeartbeats isKernelLimit withOwnHeartbeats)

/-- Spends `n` thousand heartbeats, checking the limit after each thousand. -/
def spend (n : Nat) : Term.TermElabM Unit := do
  for _ in [0:n] do
    IO.addHeartbeats 1000
    Core.checkMaxHeartbeats "spend"

/-- A kernel check of `n` thousand heartbeats with a count of its own, as `addDeclSync` gives it
(`withOwnHeartbeats`), and the check of the limit that the elaboration after it makes. -/
def checked (n : Nat) : Term.TermElabM Unit := do
  discard <| withOwnHeartbeats (IO.addHeartbeats (n * 1000) : Term.TermElabM Unit)
  Core.checkMaxHeartbeats "checked"

/-- The outcome of each of `amounts` in turn, in thousands of heartbeats spent (by `step`) in a
`Context.run` of its own under the allowance `allowance` thousand, shared from one start when
`shared`: `ran`, `stopped` (a runtime exception after it started) or `not started`. -/
def outcomes (allowance : Nat) (amounts : List Nat) (shared : Bool)
    (step : Nat → Term.TermElabM Unit := spend) : IO (List String) := do
  let env ← mkEmptyEnvironment
  let start ← IO.getNumHeartbeats
  let context : Context := {
    fileName := ""
    fileMap := FileMap.ofString ""
    options := {}
    maxHeartbeats := allowance * 1000
    start := if shared then some start else none }
  amounts.mapM fun n => do
    try
      let _ ← context.run env (step n)
      return "ran"
    catch error =>
      return match runtimeException? error with
        | some reason => if reason.endsWith "are spent" then "not started" else "stopped"
        | none => s!"error {error}"

/-- info: ["ran", "stopped", "not started"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] true

/-- info: ["ran", "ran", "ran"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] false

/-- info: ["ran", "stopped", "not started"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] true (step := checked)

/-- info: ["ran", "ran", "ran"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] false (step := checked)

/-- A kernel check of `n` thousand heartbeats as `checked`, with no check of the limit after it. -/
def lastCheck (n : Nat) : Term.TermElabM Unit :=
  discard <| withOwnHeartbeats (IO.addHeartbeats (n * 1000) : Term.TermElabM Unit)

/-- info: ["ran", "stopped", "not started"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] true (step := lastCheck)

/-- info: ["ran", "ran", "ran"] -/
#guard_msgs in
#eval outcomes 10 [6, 6, 1] false (step := lastCheck)

/-- `action` in one `Context.run` on `env` under the allowance `allowance` thousand, shared from its
start when `shared`. -/
def runIn (env : Environment) (allowance : Nat) (shared : Bool) (action : Term.TermElabM String) :
    IO String := do
  let start ← IO.getNumHeartbeats
  let context : Context := {
    fileName := ""
    fileMap := FileMap.ofString ""
    options := {}
    maxHeartbeats := allowance * 1000
    start := if shared then some start else none }
  return (← context.run env action).1

/-- `runIn` on an empty environment. -/
def runUnder (allowance : Nat) (shared : Bool) (action : Term.TermElabM String) : IO String := do
  runIn (← mkEmptyEnvironment) allowance shared action

/-- Under `runUnder allowance shared`, an attempt that spends `first` thousand heartbeats and, when
a limit stops it, an attempt that spends `second` thousand without the heartbeats of the first
(`skipHeartbeats`): the outcome of the attempt that ran last. -/
def secondAttempt (allowance first second : Nat) (shared : Bool) : IO String :=
  runUnder allowance shared do
    let started ← IO.getNumHeartbeats
    tryCatchRuntimeEx (do spend first; return "first ran") fun _ => do
      let skipped := (← IO.getNumHeartbeats) - started
      tryCatchRuntimeEx
        (do withTheReader Core.Context (skipHeartbeats skipped) (spend second); return "second ran")
        fun _ => return "second stopped"

/-- info: "second stopped" -/
#guard_msgs in
#eval secondAttempt 10 12 6 true

/-- info: "second ran" -/
#guard_msgs in
#eval secondAttempt 10 12 6 false

/-- Under `runUnder allowance shared`, `first` thousand heartbeats spent and then an attempt that
spends `second` thousand counted from its own start (`withFreshHeartbeats`): its outcome. -/
def freshAttempt (allowance first second : Nat) (shared : Bool) : IO String :=
  runUnder allowance shared do
    spend first
    tryCatchRuntimeEx (do withFreshHeartbeats (spend second); return "fresh ran")
      fun _ => return "fresh stopped"

/-- info: "fresh stopped" -/
#guard_msgs in
#eval freshAttempt 10 6 6 true

/-- info: "fresh ran" -/
#guard_msgs in
#eval freshAttempt 10 6 6 false

/-- The checks of `amounts` thousand heartbeats in turn (`checked`): how many ran before the limit
stopped one, or the thousands of heartbeats of all (`allHeartbeats`). -/
def runChecks (amounts : List Nat) : Term.TermElabM String := do
  let ran ← IO.mkRef 0
  let start ← allHeartbeats
  tryCatchRuntimeEx
    (do
      for n in amounts do
        checked n
        ran.modify (· + 1)
      return s!"{← ran.get} ran in {((← allHeartbeats) - start) / 1000} thousand")
    fun _ => do return s!"stopped after {← ran.get}"

/-- `action` under the limit `allowance` thousand counted from its start, with no `Context.run`. -/
def underLimit (allowance : Nat) (action : Term.TermElabM String) : Term.TermElabM String :=
  withTheReader Core.Context ({ · with maxHeartbeats := allowance * 1000 })
    (withCurrHeartbeats action)

/-- info: "stopped after 2" -/
#guard_msgs in
#eval runUnder 10 true (runChecks [4, 4, 4])

/-- info: "stopped after 2" -/
#guard_msgs in
#eval runUnder 10 false (runChecks [4, 4, 4])

/-- info: "3 ran in 12 thousand" -/
#guard_msgs in
#eval runUnder 20 true (runChecks [4, 4, 4])

/-- info: "3 ran in 12 thousand" -/
#guard_msgs in
#eval underLimit 10 (runChecks [4, 4, 4])

/-- Under `runUnder allowance shared`, an attempt whose check spends `first` thousand heartbeats
and that is then rejected and dropped, and an attempt that spends `second` thousand without the
heartbeats of the first (`skipHeartbeats`): the outcome of the second. -/
def failedCheck (allowance first second : Nat) (shared : Bool) : IO String :=
  runUnder allowance shared do
    let started ← IO.getNumHeartbeats
    let env ← getEnv
    try
      checked first
      throwError "the attempt is rejected"
    catch _ => setEnv env
    let skipped := (← IO.getNumHeartbeats) - started
    tryCatchRuntimeEx
      (do withTheReader Core.Context (skipHeartbeats skipped) (spend second); return "second ran")
      fun _ => return "second stopped"

/-- info: "second stopped" -/
#guard_msgs in
#eval failedCheck 10 6 6 true

/-- info: "second ran" -/
#guard_msgs in
#eval failedCheck 10 6 6 false

/-- Under `runUnder allowance shared`, `first` thousand heartbeats spent with no check of the limit
and then an attempt that spends `second` thousand under the share `share` of what is left
(`boundedHeartbeats`): its outcome. -/
def boundedAttempt (allowance first second : Nat) (shared : Bool) (share : Nat → Nat := (· / 2)) :
    IO String :=
  runUnder allowance shared do
    IO.addHeartbeats (first * 1000)
    let bounded := boundedHeartbeats (← IO.getNumHeartbeats) share
    tryCatchRuntimeEx
      (do withTheReader Core.Context bounded (spend second); return "bounded ran")
      fun _ => return "bounded stopped"

/-- info: "bounded stopped" -/
#guard_msgs in
#eval boundedAttempt 10 12 1 true

/-- info: "bounded stopped" -/
#guard_msgs in
#eval boundedAttempt 10 12 1 false

/-- info: "bounded stopped" -/
#guard_msgs in
#eval boundedAttempt 10 0 1 true (share := (· / 20000))

/-- info: "bounded ran" -/
#guard_msgs in
#eval boundedAttempt 10 2 3 true

/-- `n`, by recursion: the kernel unfolds `big n` `n` times. -/
def big : Nat → Nat
  | 0 => 0
  | n + 1 => big n + 1

/-- Under `runIn` on this file's environment, `first` thousand heartbeats spent (with no check of
the limit when `unchecked`) and then the kernel's check of `big n = n` (`addDeclSync`): `checked`,
`kernel limit` (`isKernelLimit`) or `stopped` (a runtime exception), with `, over` when the action
spent more than the allowance, if it has one. -/
def kernelCheck (allowance first : Nat) (shared : Bool) (n : Nat := 240) (unchecked := false) :
    MetaM String := do
  let nat := mkConst ``Nat
  let decl := .thmDecl {
    name := `bigCheck, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat (.app (mkConst ``big) (mkNatLit n)) (mkNatLit n)
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit n) }
  runIn (← getEnv) allowance shared do
    let start ← IO.getNumHeartbeats
    let outcome (result : String) : Term.TermElabM String := do
      let over := allowance != 0 && (← IO.getNumHeartbeats) - start > allowance * 1000
      return if over then result ++ ", over" else result
    if unchecked then IO.addHeartbeats (first * 1000) else spend first
    tryCatchRuntimeEx
      (do
        try addDeclSync decl; outcome "checked"
        catch error => if ← isKernelLimit error then outcome "kernel limit" else throw error)
      fun _ => outcome "stopped"

/-- info: "checked" -/
#guard_msgs in
#eval kernelCheck 1000 0 true

/-- info: "kernel limit" -/
#guard_msgs in
#eval kernelCheck 1000 995 true

/-- info: "kernel limit" -/
#guard_msgs in
#eval kernelCheck 1000 995 false

/-- info: "checked" -/
#guard_msgs in
#eval kernelCheck 0 995 false

/-- info: "kernel limit" -/
#guard_msgs in
#eval kernelCheck 200 0 true (n := 2000)

/-- info: "kernel limit" -/
#guard_msgs in
#eval kernelCheck 200 0 false (n := 2000)

/-- info: "stopped, over" -/
#guard_msgs in
#eval kernelCheck 10 12 true (n := 10) (unchecked := true)

/-- A syntax node around the syntax of the conv tactic `ext`. -/
def readsExt : ParserDescr :=
  ParserDescr.node `readsExt 1022 Lean.Parser.Tactic.Conv.ext

end CertiLeanTest.PublicationBudget
