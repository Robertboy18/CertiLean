/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Heartbeats.Basic

/-!
# Heartbeat counts of the kernel's synchronous checks

Lean counts two things against `maxHeartbeats`.
* The heartbeat count of the thread (`IO.getNumHeartbeats`), the number of small allocations,
  against which the elaboration checks its limit (`Core.checkMaxHeartbeats`, from the count at
  the start of the command, `Core.Context.initHeartbeats`).
* The kernel's step count, which the kernel compares with `maxHeartbeats` times 1000 and which is
  per thread too. A task resets it when it starts. `addDecl` starts each check from zero, even
  with `Elab.async` off: it resolves promises of the environment (`Environment.addConstAsync`)
  whose dependent tasks run on the thread, which resets the count. Pure kernel calls in a row
  (`Kernel.Environment.addDecl`, `Kernel.isDefEq`, `Kernel.whnf`) share one count, which
  `restartSteps` sets back to zero.

So each declaration that `addDecl` checks gets the whole limit for the kernel's steps. But a
synchronous check (`Elab.async` off), which runs on the elaboration's thread, adds its allocations
to the elaboration's count, unlike a check that Lean runs asynchronously, in a task of its own.
`withOwnHeartbeats` gives a synchronous check a count of its own in the same thread, so that its
allocations count neither toward the elaboration's limit nor in the elaboration's count; the checks
that Lean runs while it elaborates a term (the auxiliary lemma of `decide +kernel` with `Elab.async`
off) and pure kernel calls stay the elaboration's work.

Costs count the allocations of both (`allHeartbeats`, `withAllHeartbeats`), those of failed checks
included, so that a cost counts the same work whether or not a check has a count of its own.

Under `certified.sharedHeartbeats` or `certified.checkHeartbeats` (`Tactic.Certify.checksCount`),
which `certify` sets for the actions it runs under a limit, a check has no count of its own: its
allocations count toward the limit, as in Lean, so that the limit bounds the checks with the rest.
The kernel stops a check at its steps, not at its allocations, and its reductions allocate about two
to 6.5 small objects a step on the checks measured. A check has a sixth of what is left of the limit
for its steps (`kernelStepLimit`), at least 1,000 steps, not the whole option `maxHeartbeats`. No
check starts once the limit is spent (`limitSpent`), and one whose allocations passed it stops the work after
it, as the elaboration's next check of the limit would.

This gives no fixed bound on what the work spends over the limit. A check can allocate more than
`kernelHeartbeatsPerStep` a step, and has its 1,000 steps when less is left. Lean's own
realizations of constants (`realizeConst`) are outside the limit: Lean resets the heartbeat count
after each and checks its declarations again in the kernel with no limit.
-/

public section

namespace CertiLean.EndToEnd

open Lean

/-- Let the kernel count its steps from zero on this thread. Pure calls of the kernel on one thread share one count. A
task that waits for a promise runs on the thread that resolves it and resets the count when it starts. -/
def restartSteps : BaseIO Unit := do
  let promise ← IO.Promise.new (α := Unit)
  let waiting := promise.result?.map (sync := true) fun _ => ()
  promise.resolve ()
  IO.wait waiting

/-- The allocations of the checks with a count of their own (`withOwnHeartbeats`) of each thread,
by thread (`IO.getTID`): work that the thread's count does not see. -/
initialize ownHeartbeats : IO.Ref (Std.HashMap UInt64 Nat) ← IO.mkRef {}

/-- The allocations of the checks of the current thread with a count of their own
(`withOwnHeartbeats`) so far, which its count does not see. -/
def ownHeartbeatsSoFar : BaseIO Nat := do
  return (← ownHeartbeats.get).getD (← IO.getTID) 0

/-- The allocations of the current thread with those of its checks with a count of their own
(`withOwnHeartbeats`), for costs; the elaboration's limit reads the first only. -/
def allHeartbeats : BaseIO Nat := do
  return (← IO.getNumHeartbeats) + (← ownHeartbeatsSoFar)

/-- `x` and its allocations (`allHeartbeats`), those of its checks with a count of their own
included. -/
def withAllHeartbeats [Monad m] [MonadLiftT BaseIO m] (x : m α) : m (α × Nat) := do
  let start ← allHeartbeats
  let a ← x
  return (a, (← allHeartbeats) - start)

/-- The small allocations that a check may make for each of its steps under a limit of heartbeats
(`kernelStepLimit`). The kernel counts its steps, not its allocations: in Lean 4.37.0 it allocates
about three a step to unfold a recursion and up to five to fold a list of 3,000 structures
(`tests/CertiLeanTest/Tactic/Heartbeats.lean`), and more as the terms that it instantiates grow. The
largest rate measured is 6.5, so most checks stay under this number and some do not. -/
def kernelHeartbeatsPerStep : Nat := 6

/-- The kernel's limit of steps, in the thousands of the option `maxHeartbeats`, for a check that
starts at the count `now` under the limit of `context`: what is left of that limit over
`kernelHeartbeatsPerStep`, at least one thousand steps however little is left, and at most the
option's limit when it has one. A check that allocates at most `kernelHeartbeatsPerStep` a step
stays within what is left when that is at least `1000 * kernelHeartbeatsPerStep`. -/
def kernelStepLimit (now : Nat) (context : Core.Context) : Nat :=
  let left := max 1
    ((context.maxHeartbeats - (now - context.initHeartbeats)) / (1000 * kernelHeartbeatsPerStep))
  let option := maxHeartbeats.get context.options
  if option == 0 then left else min option left

/-- Whether the limit of `context` is spent at the count `now`: the heartbeats since its start are
at least the limit. `Core.checkMaxHeartbeats` stops only past the limit, so a check could start with
nothing left. -/
def limitSpent (now : Nat) (context : Core.Context) : Bool :=
  context.maxHeartbeats != 0 && now - context.initHeartbeats ≥ context.maxHeartbeats

/-- `x`, a kernel check that starts at the count `before` and whose allocations count toward the
limit, and its allocations. The kernel does not check the limit of the allocations: under a limit,
`x` does not run once it is spent (`limitSpent`), has `kernelStepLimit` for its steps, and is
followed by a check of the limit. -/
def withinLimit {α : Type} (before : Nat) (x : CoreM α) : CoreM (α × Nat) := do
  let context ← read
  if context.maxHeartbeats == 0 then
    let a ← x
    return (a, (← IO.getNumHeartbeats) - before)
  if limitSpent before context then
    Core.throwMaxHeartbeat (.mkSimple "kernel check") `maxHeartbeats context.maxHeartbeats
  let a ← withOptions (maxHeartbeats.set · (kernelStepLimit before context)) x
  Core.checkMaxHeartbeats "kernel check"
  return (a, (← IO.getNumHeartbeats) - before)

/-- `withOwnHeartbeats` in `CoreM`. -/
private def coreOwnHeartbeats (x : CoreM α) : CoreM (α × Nat) := do
  let before ← IO.getNumHeartbeats
  let context ← read
  if CertiLean.Tactic.Certify.checksCount context.options then return ← withinLimit before x
  let used := before - context.initHeartbeats
  let own ← IO.mkRef 0
  let a ← try
      IO.setNumHeartbeats used
      withReader (fun context => { context with initHeartbeats := 0 }) x
    finally
      let count := (← IO.getNumHeartbeats) - used
      own.set count
      IO.setNumHeartbeats before
      let tid ← IO.getTID
      ownHeartbeats.modify fun counts => counts.insert tid (counts.getD tid 0 + count)
  return (a, ← own.get)

/--
`x`, which checks declarations in the kernel synchronously, with a heartbeat count of its own, as
Lean gives each check that it runs asynchronously the count of a task of its own: the allocations
of `x` count neither toward the elaboration's limit nor in its count (`IO.getNumHeartbeats`, and so
`withHeartbeats`), but in `allHeartbeats`, failed or not. The count of `x` starts at the
elaboration's count so far, as that of a task of Lean's starts (`Core.wrapAsync`), so that a
check of the limit by elaboration code in `x` sees the count it would see outside `x`. The kernel's
step count is not touched: `addDecl` starts each check from zero (see the module docstring).
Returns the allocations of `x` too. Under `certified.sharedHeartbeats` or
`certified.checkHeartbeats` (`Tactic.Certify.checksCount`), `x` runs on the elaboration's count,
its allocations count toward the limit, and under a limit `x` does not start once it is spent, its
checks have a share of what is left of it for their steps (`kernelStepLimit`), and the limit is
checked after `x`.
-/
def withOwnHeartbeats [Monad m] [MonadLiftT BaseIO m] [MonadControlT CoreM m] (x : m α) :
    m (α × Nat) := do
  let count ← IO.mkRef 0
  let a ← controlAt CoreM fun runInBase => do
    let (a, n) ← coreOwnHeartbeats (runInBase x)
    count.set n
    return a
  return (a, ← (count.get : BaseIO Nat))

end CertiLean.EndToEnd
