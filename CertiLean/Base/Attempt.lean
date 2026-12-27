/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean

/-!
# Attempts that are dropped

A decision tries optional work (a stronger claim, another route) and goes on without it when it
fails. Neither the declarations nor the messages of a dropped attempt may stay: `addDecl` can leave
a rejected theorem as an axiom, and an elaboration can log an error instead of throwing it.
`attemptOr x dropped` runs `x`, and when `x` is dropped, restores the state from before it
(`Before.restore`) and gives `dropped`. An interrupt is never caught.

`Before.restore` sets back:
* the environment and the messages;
* in `MetaM` and `TermElabM`, the metavariables with the postponed constraints, and the state of
  the term elaborator (pending elaboration problems among it).

It empties the caches of `CoreM` and `MetaM`, as `setEnv` does: an answer cached in the attempt can
speak of a declaration that is gone, or of another one of its name.

It keeps the traces, which say what the attempt did, the heartbeats spent, the name generator, so
that no name of the attempt is given again, in `TermElabM` the info trees, and every `IO.Ref`. A
value that outlives the attempt must not contain metavariables made in it.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify

open Lean

/-- The state before an attempt: the environment, and the state `σ` that the monad backtracks. -/
structure Before (σ : Type) where
  env : Environment
  state : σ

variable {σ : Type} {m : Type → Type} [Monad m] [MonadBacktrack σ m] [MonadEnv m]

/-- The current state. -/
def Before.now : m (Before σ) :=
  return { env := ← getEnv, state := ← saveState }

/-- Set the state back to `before` (see the module docstring). `restoreState` keeps the caches of
`MetaM`, which `setEnv` empties. -/
def Before.restore (before : Before σ) : m Unit := do
  restoreState before.state
  setEnv before.env

/-- The value of `x`. When `x` throws, the state is that before `x` (`Before.restore`), and the
value is that of `dropped` at the exception; an interrupt propagates, and so does a limit of
heartbeats or recursion unless `limits`. A value of `x` that `keep` refuses (a rejection returned
as a value) is returned, with the state from before `x` too. -/
def attemptOr {α : Type} [MonadControlT CoreM m] (x : m α) (dropped : Exception → m α)
    (keep : α → Bool := fun _ => true) (limits : Bool := true) : m α := do
  let before ← Before.now
  let value ← controlAt CoreM fun runInBase => do
    let handler (error : Exception) := runInBase do
      before.restore
      dropped error
    if limits then tryCatchRuntimeEx (runInBase x) handler
    else tryCatch (runInBase x) handler
  unless keep value do before.restore
  return value

/-- `attemptOr` with the value `none` for an attempt that throws, after `note` at the exception (a
trace). -/
def attempt? {α : Type} [MonadControlT CoreM m] (x : m α)
    (note : Exception → m Unit := fun _ => pure ()) (limits : Bool := true) : m (Option α) :=
  attemptOr (some <$> x) (fun error => do note error; return none) (limits := limits)

end CertiLean.Tactic.Certify
