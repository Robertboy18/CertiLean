/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean

/-!
# The heartbeats of the attempts of a decision

When an attempt of a decision fails and the decision tries another form, the next form counts its
heartbeats without those of the failed attempt (`skipHeartbeats`), so that it has the limit of the
decision for itself; an attempt whose success should not depend on the steps before it counts its
heartbeats from its own start (`withFreshHeartbeats`), under a limit of its own (`capHeartbeats`).
Under `certified.sharedHeartbeats` the limit of every attempt is what is left of the one limit
`maxHeartbeats` counted from `initHeartbeats`: the next form counts the heartbeats of the failed
one, and an attempt counted from its own start has at most what is left. An attempt stops at the
first check of its limit past it, so it can spend more, by no fixed bound
(`Base/Heartbeats.lean`).

Under `certified.sharedHeartbeats`, and under `certified.checkHeartbeats`, which `certify` sets for
each action it runs under a limit, the kernel's synchronous checks count toward the limit as well
(`checksCount`): they have no heartbeat count of their own (`EndToEnd.withOwnHeartbeats`), so that
one limit bounds the checks, those of the failed attempts included, with the rest of the work.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify

open Lean

register_option certified.sharedHeartbeats : Bool := {
  defValue := false
  descr := "count the heartbeats of a failed attempt of a decision toward the limit of the next \
    attempt, so that all the attempts share one limit of heartbeats"
}

register_option certified.checkHeartbeats : Bool := {
  defValue := false
  descr := "count the heartbeats of the kernel's synchronous checks toward the limit of \
    heartbeats, as Lean counts a check on the elaboration's thread, instead of giving each check a \
    count of its own; certified.sharedHeartbeats counts them too"
}

/-- Whether the kernel's synchronous checks count toward the limit of heartbeats under `options`
(`certified.checkHeartbeats` or `certified.sharedHeartbeats`), instead of having a count of their
own (`EndToEnd.withOwnHeartbeats`). -/
def checksCount (options : Options) : Bool :=
  certified.checkHeartbeats.get options || certified.sharedHeartbeats.get options

/-- `context` with the `skipped` heartbeats of a failed attempt not counted toward its limit, or
`context` itself under `certified.sharedHeartbeats`. -/
def skipHeartbeats (skipped : Nat) (context : Core.Context) : Core.Context :=
  if certified.sharedHeartbeats.get context.options then context
  else { context with initHeartbeats := context.initHeartbeats + skipped }

/-- `x` within the limit of the elaboration, which does not count the heartbeats spent since `start`, a
count of `IO.getNumHeartbeats` (`skipHeartbeats`). -/
def withoutHeartbeatsSince {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadWithReaderOf Core.Context m] (start : Nat) (x : m α) : m α := do
  let skipped := (← (IO.getNumHeartbeats : BaseIO Nat)) - start
  withTheReader Core.Context (skipHeartbeats skipped) x

/-- `context` with its heartbeats counted from `now`, the count of `IO.getNumHeartbeats`: under
`certified.sharedHeartbeats` and a limit, with the limit of what is left of it (at least one
heartbeat, so that a spent limit stops the next check), else with the whole limit. -/
def freshHeartbeats (now : Nat) (context : Core.Context) : Core.Context :=
  if certified.sharedHeartbeats.get context.options && context.maxHeartbeats != 0 then
    { context with
      initHeartbeats := now
      maxHeartbeats := max 1 (context.maxHeartbeats - (now - context.initHeartbeats)) }
  else { context with initHeartbeats := now }

/-- `x` with its heartbeats counted from its own start, as `withCurrHeartbeats`, within what is left
of the limit under `certified.sharedHeartbeats` (`freshHeartbeats`). -/
def withFreshHeartbeats {m : Type → Type} {α : Type} [Monad m] [MonadControlT CoreM m] (x : m α) :
    m α :=
  controlAt CoreM fun runInBase => do
    let now ← IO.getNumHeartbeats
    withReader (freshHeartbeats now) (runInBase x)

/-- `context` with the limit `limit`, or under `certified.sharedHeartbeats` and a limit, with the
smaller of `limit` and that limit. -/
def capHeartbeats (limit : Nat) (context : Core.Context) : Core.Context :=
  let shared := certified.sharedHeartbeats.get context.options && context.maxHeartbeats != 0
  { context with maxHeartbeats := if shared then min limit context.maxHeartbeats else limit }

end CertiLean.Tactic.Certify
