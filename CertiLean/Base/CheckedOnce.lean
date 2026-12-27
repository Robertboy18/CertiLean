/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Heartbeats.Basic

/-!
# One kernel check per declaration and constants

A decision tries several routes, each from the state before the first one, and certify decides a function
again with linked functions or at the last passes. These attempts begin with the same declarations. In one
call (`reusingChecks`) the kernel checks each of them once.

`checkedOnce step again add` runs `add`, which adds what `step` says to the environment, unless the same call
did that before from the same constants under the same options. Then it sets the environment that the earlier
one gave, checks nothing and returns `again`. The key is everything that the kernel reads and everything that
the new declarations say: the constants of the environment (pointer equality of their map,
`Environment.constants`), the step (`CheckedStep`) and the effective `Options` without the limits of heartbeats,
so another constant, name, type, value or option checks again. A limit only decides whether a check comes to its
end, and a kept one has: an attempt with a limit of its own (`withOwnAccount`) takes the check that the
decision made under another. A step that fails is not kept, and neither is one under
`debug.skipKernelTC = true`, which the kernel did not check. The claims, the declarations and the trust are those
of the earlier check; only the work changes.

A reused step gives the map of constants of the earlier one, so the next step finds the same object again,
and a run of equal steps from one environment is reused as a whole, up to the first step that differs.

The rest of the environment is not in the key. Lean's compiler and the search for instances write their caches
into the environment, which gives another environment with the same map of constants, and so do the marks and
the docstrings that a caller adds after a step. What the current environment has beside its constants and the
earlier one lacks is lost. In certify that is only these caches and the start that `Assumed.mark` notes for the
replay of a claim; without the note the replay starts at an earlier environment and checks more. A caller that
keeps something else in the environment sets it before the first step or after each one. A proof that may not use
the auxiliary lemmas of the file (`withoutFileLemmas`) hides them around the whole call, or for one lemma that is
no step. An added constant gives another map, also when the constant is dropped and added again by other means.

`reusingChecks x` runs `x` as one call. The steps belong to the call and not to the process: Lean
elaborates the theorems of a file on several threads, and the steps of one theorem are of no use to another.
When the call ends, its steps are forgotten, with the environments that they keep alive. Outside of a
call nothing is kept, and every check is made.

Pointer equality says that a map of constants is the one of an entry because the memo keeps the maps it
holds alive, so no other object can have their addresses.
-/

public section

namespace CertiLean.Tactic.Certify

open Lean

/-- What a step adds to the constants of the environment. -/
inductive CheckedStep where
  /-- A declaration that the kernel checks. -/
  | declaration (decl : Declaration)
  /-- A declaration that the kernel checks and Lean compiles. -/
  | compiled (decl : Declaration)
  /-- The definition `name : type` of the value of `term`, with the docstring `doc`, and the theorem
  `equation : term = name`. -/
  | evaluation (name equation : Name) (type term : Expr) (doc : String)
  deriving BEq

/-- The names of the constants that a step adds. -/
def CheckedStep.names : CheckedStep → List Name
  | declaration decl | compiled decl => decl.getNames
  | evaluation _ equation _ _ _ => [equation]

/-- `options` without the limits of heartbeats. -/
private def withoutLimits (options : Options) : Options :=
  [maxHeartbeats.name, certified.checkHeartbeats.name, certified.sharedHeartbeats.name].foldl
    Options.erase options

/-- A step that succeeded: the constants it was made from, its options without the limits, and the environment
after it. -/
private structure Kept where
  source : ConstMap
  step : CheckedStep
  options : Options
  after : Environment

/-- The steps that the call on each thread (`IO.getTID`) keeps. -/
private initialize memos : IO.Ref (Std.HashMap UInt64 (Array Kept)) ← IO.mkRef {}

/-- Start a call on this thread, unless one runs on it: the thread of the new call. -/
private def startCall? : BaseIO (Option UInt64) := do
  let thread ← IO.getTID
  if (← memos.get).contains thread then return none
  memos.modify (·.insert thread #[])
  return some thread

/-- Run `x` as one call: `checkedOnce` reuses the steps that `x` made, and they are forgotten when `x`
ends or fails. A call inside `x` is a part of it. -/
def reusingChecks {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] {α : Type}
    (x : m α) : m α := do
  let some thread ← startCall? | x
  try x finally (memos.modify (·.erase thread) : BaseIO Unit)

/-- The environment after `step` when the call `kept` made it from the constants `source` under `options`. -/
private def after? (kept : Array Kept) (source : ConstMap) (options : Options) (step : CheckedStep) :
    Option Environment :=
  kept.findSome? fun (k : Kept) =>
    if unsafe ptrEq k.source source && k.options == options && k.step == step then some k.after else none

/-- Run `add`, which adds what `step` says to the environment. When this call kept the same step from these
constants under these options, whatever its limit was, set the environment after it instead, with the
`recordingConstGen` of the current one when that is larger (a counter of the elaborator's caches, which a
restored state keeps and which is never lowered), and return `again`. The step is kept when `add` succeeds
and `debug.skipKernelTC` is false. -/
def checkedOnce {m : Type → Type} {α : Type} [Monad m] [MonadLiftT CoreM m] (step : CheckedStep)
    (again : α) (add : m α) : m α := do
  let thread ← (IO.getTID : CoreM UInt64)
  let some kept := (← (memos.get : CoreM _)).get? thread | add
  let before ← (getEnv : CoreM Environment)
  let source := before.constants
  let options := withoutLimits (← (getOptions : CoreM Options))
  if let some after := after? kept source options step then
    (do setEnv (after.raiseRecordingConstGen before.recordingConstGen)
        trace[CertiLean.kernel] "{step.names} is the check made from these constants under these \
          options before (0 heartbeats)" : CoreM Unit)
    return again
  let result ← add
  unless debug.skipKernelTC.get options do
    let after ← (getEnv : CoreM Environment)
    (memos.modify (·.modify thread (·.push { source, step, options, after })) : CoreM Unit)
  return result

end CertiLean.Tactic.Certify
