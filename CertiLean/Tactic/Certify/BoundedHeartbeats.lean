/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.CheckedDecl

/-!
# The limit of a bounded attempt

A decision runs an optional attempt (a closed claim, a static publication, a call route of an
initializer) under a share of the heartbeats left of its limit, counted from the attempt's start, so
that a failed attempt leaves the rest of the decision its budget. Lean reads a limit of zero as no
limit, so a share that rounds to zero, or a limit already spent before the attempt starts, would
let the attempt run with no limit at all. `boundedHeartbeats` gives the attempt at least one
heartbeat: a spent limit stops it at its first check, and the decision keeps its first form.

An attempt for which too little is left does not start its work: `needHeartbeats` compares what is left with an
estimate, and `halfOfRest` asks that half of the limit is not spent. An attempt makes this check after it has
found out that the claim is one for the function. The error counts as a limit that stopped the claim, so the
verdict names it (`claimFails`): a larger limit can give the claim.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean

/-- `context` for an attempt that starts at `now`, the count of `IO.getNumHeartbeats`: under a
limit, counted from `now` with the limit `share` of what is left of it, at least one heartbeat
(zero is no limit in Lean), else `context` itself. -/
def boundedHeartbeats (now : Nat) (share : Nat → Nat) (context : Core.Context) : Core.Context :=
  if context.maxHeartbeats == 0 then context
  else
    { context with
      initHeartbeats := now
      maxHeartbeats := max 1 (share (context.maxHeartbeats - (now - context.initHeartbeats))) }

/-- An error of a limit (`throwLimit`) unless about `needed` more heartbeats are left. -/
def needHeartbeats (needed : Nat) : CoreM Unit := do
  let context ← read
  let used := (← IO.getNumHeartbeats) - context.initHeartbeats
  if context.maxHeartbeats != 0 && used + needed > context.maxHeartbeats then
    throwLimit m!"not tried: about {needed / 1000} thousand heartbeats are needed, and \
      {(context.maxHeartbeats - used) / 1000} thousand are left of the limit"

/-- For an attempt that starts now: its limit, half of the heartbeats left (`boundedHeartbeats`), so that the
rest of the decision keeps its budget when the attempt fails; and a check, an error of a limit (`throwLimit`)
when more than half of the limit was spent before the attempt. -/
def halfOfRest : CoreM ((Core.Context → Core.Context) × CoreM Unit) := do
  let context ← read
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  let enough : CoreM Unit := do
    if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then
      throwLimit m!"not tried: {used / 1000} thousand of the {context.maxHeartbeats / 1000} thousand \
        heartbeats of the limit are spent, more than half"
  return (boundedHeartbeats now (· / 2), enough)

end CertiLean.Tactic.Certify
