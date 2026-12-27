/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Heartbeats

/-!
# A step with a heartbeat account of its own

An optional step after a decision must change neither its verdict nor its cost. `withOwnAccount limit
x` runs such a step `x` under a limit of its own, counted from its start, and then sets the heartbeat
counts of the thread back to those before it: neither a limit of the decision (`maxHeartbeats`, the
allowance of a linked retry of `certify`) nor its cost (`EndToEnd.allHeartbeats`) counts the step. It
returns the heartbeats of `x`, for the caller to report apart, and adds them to
`ownAccountHeartbeats`, where the work around `x` finds them when it ends in a rejection or an
error.

The attempts of the step and the kernel's checks share its limit (`certified.sharedHeartbeats`), which
is never above the limit that the step starts under (`ownLimit`). One kernel check of the step has no
more steps than one of the work around it (the option `maxHeartbeats`), because the memory of the
kernel follows its largest check. As every limit of heartbeats, the limit of the step is checked where
the elaboration checks it and after each check of certify's, so a step can pass it, by no fixed bound
(`Base/Heartbeats.lean`).
-/

public section

namespace CertiLean.Tactic.Certify

open Lean CertiLean.EndToEnd

/-- The limit of a step that has the limit `limit` of its own and starts under the limit `outer`, both
in heartbeats, where 0 is no limit: the smaller of the two. -/
def ownLimit (limit outer : Nat) : Nat :=
  if limit == 0 then outer else if outer == 0 then limit else min limit outer

/-- The heartbeats of the steps on an account of their own (`withOwnAccount`) that ended so far in
this process. A step that fails counts, and so does one whose verdict is rejected or dropped after
it. -/
initialize ownAccountHeartbeats : IO.Ref Nat ← IO.mkRef 0

/-- `withOwnAccount` in `CoreM`. -/
private def coreOwnAccount {α : Type} (limit : Nat) (x : CoreM α) : CoreM (α × Nat) := do
  let start ← IO.getNumHeartbeats
  let own ← ownHeartbeatsSoFar
  let tid ← IO.getTID
  let limit := ownLimit limit (← read).maxHeartbeats
  -- The limit is also the one of the steps of a kernel check that Lean makes itself, where the
  -- option that is set does not give it fewer.
  let options (options : Options) : Options :=
    let options := certified.sharedHeartbeats.set options true
    if limit == 0 then options else
      maxHeartbeats.set options (ownLimit (max 1 (limit / 1000)) (maxHeartbeats.get options))
  let used ← IO.mkRef 0
  let a ← try
      withOptions options <|
        withReader ({ · with initHeartbeats := start, maxHeartbeats := limit }) x
    finally
      let spent := (← allHeartbeats) - (start + own)
      used.set spent
      ownAccountHeartbeats.modify (· + spent)
      ownHeartbeats.modify (·.insert tid own)
      IO.setNumHeartbeats start
  return (a, ← used.get)

/-- `x` and its heartbeats, on an account of its own: `x` runs under the smaller of `limit`, in
heartbeats (0 is no limit), and the limit of the context (`ownLimit`), counted from the start of `x`,
which its attempts and the kernel's checks share (`certified.sharedHeartbeats`). The option
`maxHeartbeats`, the most steps of one kernel check, only gets smaller. After `x`, failed or not, the
count of the thread (`IO.getNumHeartbeats`) and that of its checks with a count of their own
(`EndToEnd.ownHeartbeats`) are those before it, so no limit and no cost of the work around `x` counts
it. The heartbeats returned are those of `allHeartbeats`, with the checks and the attempts of `x` that
fail; `ownAccountHeartbeats` counts them, also when `x` throws. -/
def withOwnAccount {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadControlT CoreM m] (limit : Nat) (x : m α) : m (α × Nat) := do
  let count ← IO.mkRef 0
  let a ← controlAt CoreM fun runInBase => do
    let (a, n) ← coreOwnAccount limit (runInBase x)
    count.set n
    return a
  return (a, ← (count.get : BaseIO Nat))

end CertiLean.Tactic.Certify
