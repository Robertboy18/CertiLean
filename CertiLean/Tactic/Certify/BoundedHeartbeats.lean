/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

/-!
# The limit of a bounded attempt

A decision runs an optional attempt (a closed claim, a static publication, a call route of an
initializer) under a share of the heartbeats left of its limit, counted from the attempt's start, so
that a failed attempt leaves the rest of the decision its budget. Lean reads a limit of zero as no
limit, so a share that rounds to zero, or a limit already spent before the attempt starts, would
let the attempt run with no limit at all. `boundedHeartbeats` gives the attempt at least one
heartbeat: a spent limit stops it at its first check, and the decision keeps its first form.
-/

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

end CertiLean.Tactic.Certify
