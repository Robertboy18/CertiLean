/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# The verdict when a limit leaves a claim out

Both tests decide a function without a limit and then under limits (`maxHeartbeats`), each time from the same state
(`underLimits`). They look for a limit at which the claim in question is not added, and halve the range between the
limits that are too small and a quarter of the cost of the whole decision (the checks of the kernel have counts of
their own, so the limit that a decision needs is far below its cost). The limits follow the cost, so a cheaper
decision does not change the tests.

`packs` has the cold claim (`refines_cold`) only when enough is left of the limit for it: a decision does not start
the attempt otherwise. `named` finds a limit at which the certificate lacks the claim. The verdict must name it.

`ofMonth`, a copy of `Std.Time.Month.Quarter.ofMonth`, has the claim at a reached memory (`refines_reached`)
from its first decision, at the inline-closure header, and takes the claim from its cells stored
(`refines_initial_cells`), its principal claim, from the second decision, without that header (NestedCells.lean).
`stopped` looks for two limits at which the claim of the second decision is not added.
At both limits the environment must be that of the first decision. After both decisions the constants of the first
have their names and those of the second that differ have others (`f.certified.again`), but when the second decision
stops, its constants still have the names of the first. So the test compares every constant with the one after both
decisions.
-/

namespace CertiLean.Tactic.FirstVerdictKeptTests

open Lean Elab Command CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- The quarter of a month. -/
def ofMonth (month : Std.Time.Month.Ordinal) : Std.Time.Month.Quarter :=
  month
  |>.sub 1
  |>.ediv 3 (by decide)
  |>.add 1

/-- The result of `action`, or its rejection as an error. -/
def decided {α : Type} (action : DecisionM α) : TermElabM α := do
  match ← action.run with
  | .ok a => return a
  | .error e => throwError "{e.phase}: {e.reason}"

/-- Decides `f` without a limit, then runs `subject`, which says whether a later certificate has the claim in
question and what to check when it has not. Then decides `f` under limits, as after `set_option maxHeartbeats`, each
time from the same state, until `count` certificates without the claim are checked (see the module docstring). -/
def underLimits (f : Name) (count : Nat) (requireRetry : Bool)
    (subject : TermElabM ((Certified → TermElabM Bool) × (Certified → TermElabM Unit))) : TermElabM Unit := do
  let (_, _, certify) ← decided (prepareDeclaration f)
  let ready ← saveState
  -- The decision under a limit in thousands (0: none), and what it spends.
  let decide (limit : Nat) : TermElabM (Certified × Nat) := do
    ready.restore
    let start ← IO.getNumHeartbeats
    let context (c : Core.Context) := { c with initHeartbeats := start, maxHeartbeats := 1000 * limit }
    let (certified, spent) ← withAllHeartbeats <| withTheReader Core.Context context <|
      withOptions (maxHeartbeats.set · limit) <| decided (certify (.old (← IO.mkRef []) false))
    return (certified, spent / 1000)
  let (first, cost) ← decide 0
  let (whole, check) ← subject
  unless ← whole first do throwError "the decision without a limit does not give the claim"
  let mut (low, high) := (0, cost / 4)
  let mut checked : Nat := 0
  for _ in [0:8] do
    if checked == count || high ≤ low + 1 then break
    let limit := (low + high) / 2
    -- Core rollback preserves traces. Isolate this limit so that a retry from an
    -- earlier decision cannot stand in for one which never began.
    let saved ← getTraceState
    resetTraceState
    let (result, traces) ← try
      let result ← tryCatchRuntimeEx
        (withOptions (·.setBool `trace.CertiLean.kernel requireRetry) (some <$> decide limit))
        fun _ => return none
      pure (result, (← getTraces).toList)
    finally
      setTraceState saved
    if let some (certified, _) := result then
      if ← whole certified then high := limit; continue
      if requireRetry then
        let messages ← traces.mapM (·.msg.toString)
        unless messages.any (·.contains s!"certilean {f}: decided again without the inline-closure header") do
          throwError "no second decision for {f} at limit {limit}"
      check certified
      checked := checked + 1
    low := limit
  ready.restore
  if checked < count then
    throwError "only {checked} of the limits up to {cost / 4} give a certificate without the claim"

/-- Four bytes, published by a once cell. -/
def bytes : Array UInt8 := Array.replicate 4 7

/-- Reads a once cell whose initializer builds a pair. -/
def packs : Array UInt8 × Nat := (bytes, 3)

/-- Checks that the verdict on `f` names the cold claim as one that was not tried, under a limit that leaves too
little for it. -/
elab "named " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let ns := certileanNamespace (← getEnv) (codeName (← getEnv) f)
  underLimits f 1 false do
    return (fun _ => return (← getEnv).contains (ns ++ `refines_cold), fun certified => do
      let stops := certified.costs.filterMap (·.notAdded?)
      unless stops.any fun (name, reason) => name == "refines_cold" && reason.startsWith "not tried: " do
        throwError "the verdict does not say that the cold claim was not tried: {stops}")

named packs

/-- Whether the first verdict of `f` stays as it is under two limits that are too small for the claim of the second
decision (see the module docstring). -/
elab "stopped " id:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let ns := certileanNamespace (← getEnv) (codeName (← getEnv) f)
  underLimits f 2 true do
    let both ← getEnv
    let (whole, reached) := (ns ++ `refines_initial_cells, ns ++ `refines_reached)
    let subjects (claim : Name) := (both.find? claim).elim #[] (·.type.getUsedConstants.filter (ns.isPrefixOf ·))
    -- The claim of the second decision and what it is about, without what the claim of the first is about too.
    let second := (subjects whole).filter (!(subjects reached).contains ·) |>.push whole
    return (fun certified => return certified.refines == whole, fun certified => do
      let env ← getEnv
      unless [certified.refines, reached].all env.contains do throwError "the first verdict is lost"
      if let some name := second.find? env.contains then throwError "{name} of the second decision is left"
      for (name, info) in env.constants.map₂.toList do
        if ns.isPrefixOf name then
          unless (both.find? name).any fun first => first.type == info.type && first.value? == info.value? do
            throwError "{name} is not that of the first decision"
      if (← Core.getMessageLog).hasErrors then throwError "a message of the second decision was kept")
  logInfo "the first verdict stays"

/-- info: the first verdict stays -/
#guard_msgs in
stopped ofMonth

end CertiLean.Tactic.FirstVerdictKeptTests
