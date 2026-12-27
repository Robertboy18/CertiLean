/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.CheckedDecl

/-!
# The elaboration context of `lake exe certify`

`sourceOf` finds the source file of a module, `enableInitializers` lets the next import run the
imported modules' initializers, and `Context.run` runs an elaboration action on an environment in a
fresh context, under a limit of heartbeats of its own or one that several actions share, passing on
a runtime exception of the action as an error that `runtimeException?` recognizes. These are
programs of the binary, not theorems: nothing here is proved.
-/

public meta section

open Lean Elab

namespace CertiLeanCertify

open CertiLean.Tactic.Certify (stoppedAtOption)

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
  /-- The options of each action. `maxHeartbeats` is the ceiling of one kernel check, in thousands
  of its steps (`Arguments.kernelHeartbeats`). It does not grow with the limit of an action. -/
  options : Options
  /-- The limit of heartbeats of each action that `Context.run` runs, as `Core.Context.maxHeartbeats`
  (in heartbeats, not thousands); 0 is no limit. -/
  maxHeartbeats : Nat := 0
  /-- When set, the count of `IO.getNumHeartbeats` from which every action that `Context.run` runs
  counts its heartbeats, instead of its own start: the actions share the one allowance
  `maxHeartbeats`, and so do the attempts of a decision within an action
  (`certified.sharedHeartbeats`) and the kernel's checks. -/
  start : Option Nat := none
  /-- When set, the certification of a large recording gets more than `maxHeartbeats`, by its size
  and at most this many heartbeats (`Context.forSize`). -/
  most? : Option Nat := none

/-- The first words of the error by which `Context.run` passes on a runtime exception of its action
(the limit `maxRecDepth` or `maxHeartbeats` reached, `Exception.isRuntime`), which `try`/`catch` in
`CoreM` and `MetaM` does not catch, so that the caller tells it from the other errors
(`runtimeException?`). -/
def runtimeExceptionMark : String := "runtime exception: "

/-- The first words of that error when it was a limit of heartbeats (`Certify.timedOut`), in place
of `runtimeExceptionMark`. -/
def timeoutMark : String := "timeout: "

/-- Whether `error` is a limit of heartbeats that `Context.run` passed on. -/
def isTimeout : IO.Error → Bool
  | .userError text => text.startsWith timeoutMark
  | _ => false

/-- The message of the limit that `Context.run` passed on as `error`, or `none` when `error` is not
one. -/
def runtimeException? (error : IO.Error) : Option String :=
  match error with
  | .userError text =>
      ((text.dropPrefix? timeoutMark) <|> text.dropPrefix? runtimeExceptionMark).map (·.toString)
  | _ => none

/-- The ceiling of one kernel check in `context`, in thousands of its steps, 0 for none: the option
`maxHeartbeats`, which `--kernel-heartbeats` sets. -/
def Context.ceiling (context : Context) : Nat := Lean.maxHeartbeats.get context.options

/-- `text` with the argument that sets the ceiling of one kernel check (`Context.ceiling`) where it says
that a check stopped there (`Certify.stoppedAtOption`). A check can have had fewer steps under the limit
of its action. Its text says so and stays: a larger ceiling would not help. The message of a check that
certify does not name (`Certify.naming`) has no number, and is about the ceiling when the action has no
limit. -/
def Context.nameCeiling (context : Context) (text : String) : IO String := do
  if context.ceiling == 0 then return text
  let named := stoppedAtOption context.ceiling "--kernel-heartbeats"
  let text := text.replace (stoppedAtOption context.ceiling) named
  if context.maxHeartbeats != 0 then return text
  let stopped ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
  let first :: rest := text.splitOn stopped | return text
  return stopped.intercalate
    (first :: rest.map fun rest => if rest.startsWith " after " then rest else named ++ rest)

/-- Run `action` on `env` in a fresh elaboration context, under the limit of heartbeats
`context.maxHeartbeats`, counted from `context.start` when it is set (and then under
`certified.sharedHeartbeats`, so that a failed attempt of a decision counts toward the limit of the
next one); the result and the new environment. Under a limit the kernel's checks count toward it
(`certified.checkHeartbeats`), as the elaboration's allocations do, and none has more for its steps
(the option `maxHeartbeats`) than what is left of the limit when `action` starts; those of
`EndToEnd.withOwnHeartbeats` do not start once the limit is spent, have a share of what is left when
they start (`EndToEnd.kernelStepLimit`), and are followed by a check of the limit. A limit of
heartbeats that stops `action` (`Certify.timedOut`) is the error `timeoutMark` followed by its
message (`Context.nameCeiling`), any other runtime exception (`Exception.isRuntime`) that of
`runtimeExceptionMark` (`runtimeException?` reads both), and every other exception the error of its
message. With `context.start`, an action that would start with no heartbeats left does not run and
is the error of a limit of heartbeats too. -/
def Context.run {α : Type} (context : Context) (env : Environment)
    (action : Term.TermElabM α) : IO (α × Environment) := do
  if let some start := context.start then
    if context.maxHeartbeats != 0 && (← IO.getNumHeartbeats) - start ≥ context.maxHeartbeats then
      throw <| IO.userError s!"{timeoutMark}the {context.maxHeartbeats / 1000} thousand \
        heartbeats shared since {start} are spent"
  let shared : Term.TermElabM α := match context.start with
    | some start => withTheReader Core.Context ({ · with initHeartbeats := start }) action
    | none => action
  let guarded : Term.TermElabM (Except String α) :=
    tryCatchRuntimeEx (.ok <$> shared) fun error => do
      let mark ← if CertiLean.Tactic.Certify.timedOut error then pure timeoutMark
        else if error.isRuntime then pure runtimeExceptionMark else throw error
      return .error (mark ++ (← context.nameCeiling (← error.toMessageData.toString)))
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
  | .error message => throw <| IO.userError message

/-- The context in which certify compares a certificate that a retry in `context` finished with the
one before. The retry can have spent its allowance, since the limit is checked after the work, and
its certificate counts all the same. So the comparison has the limit of the retry from its own start:
`limit` when the size of the recording gave more (`Context.forSize`), else that of `context`. -/
def Context.comparing (context : Context) (limit : Nat) : Context :=
  { context with maxHeartbeats := max context.maxHeartbeats limit, start := none }

end CertiLeanCertify
