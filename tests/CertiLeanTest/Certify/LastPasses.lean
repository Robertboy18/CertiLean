/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Report

/-!
# The reasons of the last passes in a rejection

The last passes of the decision (`Verdict.Last`) run on a function that every route before them
rejected. When they reject it too, the rejection keeps the phase and the reason of the routes before
them, and `Rejection.passes` has those of each pass. The JSON report prints them in the field
`lastPasses` (`CertiLeanCertify.passesFields`).

* `measured` calls `List.lengthTR._redArg`, a function of another module that is not linked here. The
  routes before the last passes leave it a residual, and the counted route says that it has no call
  target for it.
* The JSON of a rejection without a last pass has no such field.
-/

namespace CertiLeanTest.Certify.LastPasses

open Lean Elab Command CertiLean.Tactic.Certify

/-- The list of the length of a list. -/
def measured (x : List Nat) : List Nat := [x.length]

/-- The last passes that rejected `f`, as the JSON report prints them. The certificates that the
decision adds are dropped. -/
def lastPasses (f : Name) : CommandElabM Unit := do
  let saved ← getEnv
  let result ← liftTermElabM (certifyDeclaration f).run
  setEnv saved
  match result with
  | .ok certified => logInfo m!"certified: {certified.fragment}"
  | .error rejection =>
    logInfo m!"{rejection.phase}\n{(Json.mkObj (CertiLeanCertify.passesFields rejection)).compress}"

/--
info: G (residual)
{"lastPasses":[{"pass":"counted","phase":"S (selection)","reason":"the counted route has no call target for `List.lengthTR._redArg`"}]}
-/
#guard_msgs in
run_cmd lastPasses ``measured

#guard (CertiLeanCertify.passesFields { phase := "S (selection)", reason := "no route" }).isEmpty

/-- Two passes, the second with linked functions. -/
def twice : Rejection where
  phase := "S (selection)"
  reason := "no route"
  passes := #[{ pass := "arrays", phase := "G (residual)", reason := "a call" },
    { pass := "counted", phase := "S (selection)", reason := "a loop", linked := true }]

#guard (Json.mkObj (CertiLeanCertify.passesFields twice)).compress ==
  "{\"lastPasses\":[{\"pass\":\"arrays\",\"phase\":\"G (residual)\",\"reason\":\"a call\"}," ++
    "{\"linked\":true,\"pass\":\"counted\",\"phase\":\"S (selection)\",\"reason\":\"a loop\"}]}"

end CertiLeanTest.Certify.LastPasses
