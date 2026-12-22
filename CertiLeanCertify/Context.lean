/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Heartbeats

/-!
# The elaboration context of `lake exe certify`

`sourceOf` finds the source file of a module, `enableInitializers` lets the next import run the
imported modules' initializers, and `Context.run` runs an elaboration action on an environment in a
fresh context, under a limit of heartbeats of its own or one that several actions share, passing on
a runtime exception of the action as an error that `runtimeException?` recognizes. These are
programs of the binary, not theorems: nothing here is proved.
-/

open Lean Elab

namespace CertiLeanCertify

/-- Find the source file of `module` under the first matching root. -/
def sourceOf (module : Name) (roots : List System.FilePath := [".", "tests"]) :
    IO (Option System.FilePath) := do
  let relative := System.mkFilePath (module.components.map toString) |>.addExtension "lean"
  for root in roots do
    if ← (root / relative).pathExists then return some (root / relative)
  return none

/-- Allow the next import to run the imported modules' initializers; each import disallows it. -/
def enableInitializers : IO Unit :=
  unsafe enableInitializersExecution

/-- The source file of the elaborations, its line map and the options. -/
structure Context where
  fileName : String
  fileMap : FileMap
  options : Options
  /-- The limit of heartbeats of each action that `Context.run` runs, as `Core.Context.maxHeartbeats`
  (in heartbeats, not thousands); 0 is no limit. -/
  maxHeartbeats : Nat := 0
  /-- When set, the count of `IO.getNumHeartbeats` from which every action that `Context.run` runs
  counts its heartbeats, instead of its own start: the actions share the one allowance
  `maxHeartbeats`, and so do the attempts of a decision within an action
  (`certified.sharedHeartbeats`) and the kernel's checks. -/
  start : Option Nat := none

/-- The first words of the error by which `Context.run` passes on a runtime exception of its action
(the limit `maxRecDepth` or `maxHeartbeats` reached, `Exception.isRuntime`), which `try`/`catch` in
`CoreM` and `MetaM` does not catch, so that the caller tells it from the other errors
(`runtimeException?`). -/
def runtimeExceptionMark : String := "runtime exception: "

/-- The message of the runtime exception that `Context.run` passed on as `error`, or `none` when
`error` is not one. -/
def runtimeException? (error : IO.Error) : Option String :=
  match error with
  | .userError text => (text.dropPrefix? runtimeExceptionMark).map (·.toString)
  | _ => none

/-- Run `action` on `env` in a fresh elaboration context, under the limit of heartbeats
`context.maxHeartbeats`, counted from `context.start` when it is set (and then under
`certified.sharedHeartbeats`, so that a failed attempt of a decision counts toward the limit of the
next one); the result and the new environment. Under a limit the kernel's checks count toward it
(`certified.checkHeartbeats`), as the elaboration's allocations do, and none has more for its
steps (the option `maxHeartbeats`) than what is left of the limit when `action` starts; those of
`EndToEnd.withOwnHeartbeats` do not start once the limit is spent, have a share of what is left when
they start (`EndToEnd.kernelStepLimit`), and are followed by a check of the limit.
A runtime exception of `action` (`Exception.isRuntime`) is the error `runtimeExceptionMark` followed
by its message (`runtimeException?`), every other exception the error of its message. With
`context.start`, an action that would start with no heartbeats left does not run and is that error
too. -/
def Context.run {α : Type} (context : Context) (env : Environment)
    (action : Term.TermElabM α) : IO (α × Environment) := do
  if let some start := context.start then
    if context.maxHeartbeats != 0 && (← IO.getNumHeartbeats) - start ≥ context.maxHeartbeats then
      throw <| IO.userError s!"{runtimeExceptionMark}the {context.maxHeartbeats / 1000} thousand \
        heartbeats shared since {start} are spent"
  let shared : Term.TermElabM α := match context.start with
    | some start => withTheReader Core.Context ({ · with initHeartbeats := start }) action
    | none => action
  let guarded : Term.TermElabM (Except String α) :=
    tryCatchRuntimeEx (.ok <$> shared) fun error => do
      if error.isRuntime then return .error (← error.toMessageData.toString) else throw error
  let now ← IO.getNumHeartbeats
  let spent := match context.start with
    | some start => now - start
    | none => 0
  let options := if context.maxHeartbeats != 0 then
      let kernel := Lean.maxHeartbeats.get context.options
      let limit := max 1 ((context.maxHeartbeats - spent) / 1000)
      let options := CertiLean.Tactic.Certify.certified.checkHeartbeats.set context.options true
      Lean.maxHeartbeats.set options (if kernel == 0 then limit else min kernel limit)
    else context.options
  let options := if context.start.isSome then
      CertiLean.Tactic.Certify.certified.sharedHeartbeats.set options true
    else options
  let (value, state) ← (guarded.run' {} {} |>.run' {} {}).toIO
    { fileName := context.fileName, fileMap := context.fileMap, options,
      maxHeartbeats := context.maxHeartbeats } { env }
  match value with
  | .ok value => return (value, state.env)
  | .error message => throw <| IO.userError (runtimeExceptionMark ++ message)

end CertiLeanCertify
