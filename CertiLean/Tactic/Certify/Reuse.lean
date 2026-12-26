/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.CheckedDecl
import CertiLean.ToClight.Identifier

/-!
# One kernel check of `evaluation_eq` per environment and options

`checkOnce name equationName type term doc` evaluates `term` and has the kernel check
`equationName : term = name` (`addValueUsing`), unless the same call (`reusingChecks`) made that
check before from the same environment under the same options. Then it sets the environment that the
earlier check gave and checks nothing, at 0 heartbeats. The key is everything that the check reads:
the environment object (pointer equality), the arguments of `checkOnce` and the whole effective
`Options`, so another environment, name, type, term or option checks again. A check that fails is not
kept, and neither is a check made under `debug.skipKernelTC = true`, which the kernel did not check.
The claim, the declarations and the trust are those of the earlier check; only the work changes.
`checkEvaluation` uses `checkOnceUsing` to propose the evaluation it already computed. Only the checked
equation is reused, so the method of computing a candidate need not enter the key.

`restoreReusingChecks s` restores `s` and keeps the checks made from the environment of `s`
reusable: `Meta.SavedState.restore` can give another object for that environment (see there).

`reusingChecks x` runs `x` as one call. The checks belong to the call and not to the process: Lean
elaborates the theorems of a file on several threads, and with one memo for all of them the checks of
one theorem would push out those of another. When the call ends, its checks are forgotten, with the
environments that they keep alive. Outside of a call nothing is kept, and every check is made.

Pointer equality says that an environment is the object of an entry because the memo keeps the
environments it holds alive, so no other object can have their addresses.
-/

namespace CertiLean.Tactic.Certify

open Lean Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd (addValueUsing evalQuoted)

/-- What `checkOnce` checks, and the options it checks it under. -/
private structure Check where
  name : Name
  equationName : Name
  type : Expr
  term : Expr
  doc : String
  options : Options
  deriving BEq

/-- A check that `checkOnce` kept: the environment it was made from (`checkedEnvironment`) and the
environment after it. -/
private structure Kept where
  source : Environment
  check : Check
  after : Environment

/-- `entries` with `entry` pushed, the last 8. -/
private def keep (entries : Array α) (entry : α) : Array α :=
  let entries := entries.push entry
  entries.extract (entries.size - 8) entries.size

/-- What a call keeps: the last 8 checks of `checkOnce`, and the last 8 environments that
`restoreReusingChecks` restored, each with the environment of the state it restored. The latest is the
last of each. -/
private structure Memo where
  checks : Array Kept := #[]
  restored : Array (Environment × Environment) := #[]

/-- The memo of the call that runs on each thread (`IO.getTID`). -/
private initialize memos : IO.Ref (Std.HashMap UInt64 Memo) ← IO.mkRef {}

/-- The memo of the call on this thread, empty outside of a call. -/
private def memo : BaseIO Memo := return (← memos.get).getD (← IO.getTID) {}

/-- Change the memo of the call on this thread. Outside of a call there is none, and nothing is
kept. -/
private def modifyMemo (f : Memo → Memo) : BaseIO Unit := do
  let thread ← IO.getTID
  memos.modify (·.modify thread f)

/-- Start a call on this thread, unless one runs on it: the thread of the new call. -/
private def startCall? : BaseIO (Option UInt64) := do
  let thread ← IO.getTID
  if (← memos.get).contains thread then return none
  memos.modify (·.insert thread {})
  return some thread

/-- Run `x` as one call: `checkOnce` reuses the checks that `x` made, and they are forgotten when `x`
ends or fails. A call inside `x` is a part of it. -/
def reusingChecks {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] {α : Type}
    (x : m α) : m α := do
  let some thread ← startCall? | x
  try x finally (memos.modify (·.erase thread) : BaseIO Unit)

/-- Restore `s` (`Term.SavedState.restore`), keeping for `checkOnce` the checks made from the
environment of `s`. `Meta.SavedState.restore` gives that environment itself, or, when a computation
since `s` started a recording of dependencies, another object that differs from it only in
`recordingConstGen`, raised to the start of that recording: a counter of the elaborator's caches,
which the kernel does not read. -/
def restoreReusingChecks (s : Term.SavedState) : TermElabM Unit := do
  s.restore
  let restored ← getEnv
  modifyMemo fun memo => { memo with restored := keep memo.restored (restored, s.«meta».core.env) }

/-- The environment that a check from `env` is made from: the environment of the state that
`restoreReusingChecks` restored as `env`, or `env`. -/
private def checkedEnvironment (env : Environment) : IO Environment :=
  return ((← memo).restored.findSome? fun (restored, saved) =>
    if unsafe ptrEq restored env then some saved else none).getD env

/-- On a cache miss use `propose` to quote the value of `term`, add it as the noncomputable
`name : type` with docstring `doc`, and have the kernel check `equationName : term = name`,
with the source identifiers of the value quoted as constants (`Quote.quoteSourceIdentifiers`).
Return the heartbeats in thousands and the milliseconds of the check. When the call kept the same
check from this environment (`checkedEnvironment`) under these options, set the environment after it, with the
`recordingConstGen` of the current one when that is larger (the counter is never lowered), and
return `(0, 0)`. The check is kept when it succeeds and `debug.skipKernelTC` is false. -/
def checkOnceUsing (propose : Expr → MetaM (Except String Expr))
    (name equationName : Name) (type term : Expr) (doc : String) :
    TermElabM (Nat × Nat) := do
  let before ← getEnv
  let source ← checkedEnvironment before
  let check : Check := { name, equationName, type, term, doc, options := ← getOptions }
  let kept? := (← memo).checks.findSome? fun (kept : Kept) =>
    if unsafe ptrEq kept.source source && kept.check == check then some kept.after else none
  if let some after := kept? then
    setEnv (after.raiseRecordingConstGen before.recordingConstGen)
    trace[CertiLean.kernel] "{equationName} is the check made from this environment under these \
      options before (0 heartbeats)"
    return (0, 0)
  let (_, heartbeats, milliseconds) ← naming equationName <|
    addValueUsing propose 0 none name equationName type term (some doc) false fun literal =>
      -- Each occurrence of a Clight identifier quotes all its bits. Share the identical
      -- subtrees before decoding them so Expr.replace visits each identifier once.
      CertiLean.Tactic.Quote.quoteSourceIdentifiers (_root_.ShareCommon.shareCommon' literal)
  unless debug.skipKernelTC.get check.options do
    let after ← getEnv
    modifyMemo fun memo => { memo with checks := keep memo.checks { source, check, after } }
  return (heartbeats, milliseconds)

/-- Check the equation once, using the interpreter to propose its value on a cache miss. -/
def checkOnce (name equationName : Name) (type term : Expr) (doc : String) :
    TermElabM (Nat × Nat) :=
  checkOnceUsing evalQuoted name equationName type term doc

end CertiLean.Tactic.Certify
