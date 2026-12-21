/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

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

`readsExt` reads the syntax of the conv tactic `ext`, a once cell of `Init.Conv` whose publication
order reads `Lean.binderIdent` of `Init.Notation`, so `certify` retries it with that constant
linked. `lake exe certify --timings --publication-budget 1 CertiLeanTest.Certify.PublicationBudget`
gives the retry an allowance of one thousand heartbeats, which its first step spends: the standard
error gets `certify: CertiLeanTest.PublicationBudget.readsExt linked retry reached a limit`, and
the function keeps the claim of its first decision.
-/

namespace CertiLeanTest.PublicationBudget

open Lean Elab CertiLeanCertify
open CertiLean.Tactic.Certify (skipHeartbeats withFreshHeartbeats)

/-- Spends `n` thousand heartbeats, checking the limit after each thousand. -/
def spend (n : Nat) : Term.TermElabM Unit := do
  for _ in [0:n] do
    IO.addHeartbeats 1000
    Core.checkMaxHeartbeats "spend"

/-- The outcome of each of `amounts` in turn, in thousands of heartbeats spent in a `Context.run`
of its own under the allowance `allowance` thousand, shared from one start when `shared`: `ran`,
`stopped` (a runtime exception after it started) or `not started`. -/
def outcomes (allowance : Nat) (amounts : List Nat) (shared : Bool) : IO (List String) := do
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
      let _ ← context.run env (spend n)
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

/-- `action` in one `Context.run` under the allowance `allowance` thousand, shared from its start
when `shared`. -/
def runUnder (allowance : Nat) (shared : Bool) (action : Term.TermElabM String) : IO String := do
  let env ← mkEmptyEnvironment
  let start ← IO.getNumHeartbeats
  let context : Context := {
    fileName := ""
    fileMap := FileMap.ofString ""
    options := {}
    maxHeartbeats := allowance * 1000
    start := if shared then some start else none }
  return (← context.run env action).1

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

/-- A syntax node around the syntax of the conv tactic `ext`. -/
def readsExt : ParserDescr :=
  ParserDescr.node `readsExt 1022 Lean.Parser.Tactic.Conv.ext

end CertiLeanTest.PublicationBudget
