/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

/-!
# The elaboration context of `lake exe certify`

`sourceOf` finds the source file of a module, `enableInitializers` lets the next import run the
imported modules' initializers, and `Context.run` runs an elaboration action on an environment in a
fresh context, passing on a runtime exception of the action as an error that `runtimeException?`
recognizes. These are programs of the binary, not theorems: nothing here is proved.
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
`context.maxHeartbeats`; the result and the new environment. A
runtime exception of `action` (`Exception.isRuntime`) is the error `runtimeExceptionMark` followed
by its message (`runtimeException?`), every other exception the error of its message. -/
def Context.run {α : Type} (context : Context) (env : Environment)
    (action : Term.TermElabM α) : IO (α × Environment) := do
  let guarded : Term.TermElabM (Except String α) :=
    tryCatchRuntimeEx (.ok <$> action) fun error => do
      if error.isRuntime then return .error (← error.toMessageData.toString) else throw error
  let (value, state) ← (guarded.run' {} {} |>.run' {} {}).toIO
    { fileName := context.fileName, fileMap := context.fileMap, options := context.options,
      maxHeartbeats := context.maxHeartbeats } { env }
  match value with
  | .ok value => return (value, state.env)
  | .error message => throw <| IO.userError (runtimeExceptionMark ++ message)

end CertiLeanCertify
