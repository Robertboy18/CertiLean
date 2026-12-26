/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.CheckedDecl

/-!
# Checking stored constants again, with a ceiling for each check

`Lean.Kernel.Environment.replay` has the kernel check constants again from the declarations that
give them, each with no limit of steps. `replayWithin` does the same with at most `ceiling` thousand
steps for each check, as every other check of certify's has (`--kernel-heartbeats`), because the
memory of the kernel follows its largest check. The order and the comparisons are those of Lean's
`replay`: a constant comes after those it uses, an inductive type with its whole mutual block, and
the constructors and recursors are compared with those that the kernel makes for the types.

certify rejects a function when a check fails here, so a verdict rests on this module too.
-/

open Lean

namespace CertiLeanCertify

open CertiLean.Tactic.Certify (stoppedAtOption)

/-- The largest ceiling, in thousands of steps. The kernel has its limit in a `USize`, where a larger one
could become 0, which is no limit. -/
def largestCeiling : Nat := USize.size / 1000

/-- Why `replayWithin` ended without an environment. -/
structure ReplayFailure where
  reason : String
  /-- Whether a check stopped at the ceiling. A larger one can help then. -/
  timedOut : Bool := false
  deriving Repr, DecidableEq

/-- The failure as the reports state it for the constant `what`: a check that stopped at the ceiling
says nothing about its proof. -/
def ReplayFailure.text (failure : ReplayFailure) (what : String) : String :=
  s!"the kernel {if failure.timedOut then "does not finish the check of" else "rejects"} {what}: \
    {failure.reason}"

/-- How far `replayWithin` is. -/
private structure Replay where
  /-- The environment with the constants checked so far. -/
  env : Kernel.Environment
  /-- The constants that are not visited yet. -/
  remaining : Std.HashMap Name ConstantInfo
  /-- Those that are visited and not added, because the constants they use come first. -/
  pending : NameSet := {}

private abbrev ReplayM := StateRefT Replay (EIO ReplayFailure)

/-- Let the kernel count its steps from zero on this thread. Pure calls of the kernel on one thread
share one count (`Base/Heartbeats.lean`). A task that waits for a promise runs on the thread that
resolves it and resets the count when it starts. -/
private def restartSteps : BaseIO Unit := do
  let promise ← IO.Promise.new (α := Unit)
  let waiting := promise.result?.map (sync := true) fun _ => ()
  promise.resolve ()
  IO.wait waiting

/-- Have the kernel check `decl` with at most `ceiling` thousand steps (at most `largestCeiling`), 0 for no
ceiling, and add it. Each check has a count of its own (`restartSteps`). -/
private def addWithin (ceiling : Nat) (decl : Declaration) : ReplayM Unit := do
  restartSteps
  match (← get).env.addDeclCore (1000 * ceiling).toUSize 0 decl none with
  | .ok env => modify ({ · with env })
  | .error error =>
      let text ← (error.toMessageData {}).toString
      if error matches .deterministicTimeout then
        throw { reason := text ++ stoppedAtOption ceiling "--kernel-heartbeats", timedOut := true }
      throw { reason := text }

/-- Check the constant `name` of `constants` after those it uses, unless it is visited already. An
inductive type takes its mutual block with it. Constructors and recursors are only visited. -/
private partial def visit (ceiling : Nat) (constants : Std.HashMap Name ConstantInfo)
    (name : Name) : ReplayM Unit := do
  let some info := (← get).remaining[name]? | return
  modify fun replay => { replay with
    remaining := replay.remaining.erase name, pending := replay.pending.insert name }
  let visitUsed (info : ConstantInfo) : ReplayM Unit := do
    for used in info.getUsedConstantsAsSet do visit ceiling constants used
  visitUsed info
  -- The mutual block of another type may have had it.
  unless (← get).pending.contains name do return
  let find (name : Name) : ReplayM ConstantInfo := do
    let some info := constants[name]? | throw { reason := s!"no constant {name}" }
    return info
  try
    match info with
    | .defnInfo value => addWithin ceiling (.defnDecl value)
    | .thmInfo value =>
        -- A module can hold a theorem that one of its imports has too, as Lean allows.
        let known := match (← get).env.find? name with
          | some (.thmInfo old) => old.levelParams == value.levelParams && old.type == value.type &&
              old.all == value.all
          | _ => false
        unless known do addWithin ceiling (.thmDecl value)
    | .axiomInfo value => addWithin ceiling (.axiomDecl value)
    | .opaqueInfo value => addWithin ceiling (.opaqueDecl value)
    | .inductInfo value =>
        let block ← value.all.mapM fun member => do
          let type ← find member
          let .inductInfo induct := type | throw { reason := s!"{member} is not an inductive type" }
          return (type, ← induct.ctors.mapM find)
        modify fun replay => value.all.foldl (init := replay) fun replay member => { replay with
          remaining := replay.remaining.erase member, pending := replay.pending.erase member }
        for (type, ctors) in block do
          visitUsed type
          ctors.forM visitUsed
        let types := block.map fun (type, ctors) =>
          { name := type.name, type := type.type
            ctors := ctors.map fun ctor => { name := ctor.name, type := ctor.type } }
        addWithin ceiling (.inductDecl value.levelParams value.numParams types false)
    | .quotInfo _ =>
        -- The types of `Quot.lift` and `Quot.ind` name `Eq`.
        visit ceiling constants ``Eq
        addWithin ceiling .quotDecl
    | .ctorInfo _ | .recInfo _ => pure ()
  catch failure =>
    throw { failure with reason := s!"while replaying declaration '{name}':\n{failure.reason}" }
  modify fun replay => { replay with pending := replay.pending.erase name }

/-- `env` with the constants `constants`, each checked again by the kernel from the declaration that
gives it, with at most `ceiling` thousand steps (0 for no ceiling), or why a check failed. Unsafe
and partial constants are left out, as in `Lean.Kernel.Environment.replay`. -/
def replayWithin (ceiling : Nat) (constants : Std.HashMap Name ConstantInfo)
    (env : Kernel.Environment) : BaseIO (Except ReplayFailure Kernel.Environment) := do
  let safe := constants.filter fun _ info => !info.isUnsafe && !info.isPartial
  let all : ReplayM Unit := do
    -- The kernel unfolds a string literal to these two, which the terms do not name.
    for name in [``String.ofList, ``Char.ofNat] ++ safe.keys do visit ceiling constants name
    let env := (← get).env
    for (name, info) in safe do
      let same := match info, env.find? name with
        | .ctorInfo stored, some (.ctorInfo made) => stored == made
        | .recInfo stored, some (.recInfo made) => stored == made
        | .ctorInfo _, _ | .recInfo _, _ => false
        | _, _ => true
      unless same do throw { reason := s!"{name} is not what the kernel makes for its type" }
  (return (← all.run { env, remaining := safe }).2.env : EIO ReplayFailure _).toBaseIO

end CertiLeanCertify
