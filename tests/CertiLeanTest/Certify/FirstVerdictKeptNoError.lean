/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# The first verdict, with no error, when the second decision runs out late

`Std.Time.Month.Quarter.ofMonth` at `maxHeartbeats 23750`, the case next to the one of
`FirstVerdictKept` (22500): the first decision fits and the second runs out of heartbeats.
When this test was written, it ran out in a bounded attempt of a closed cells claim, within which an
elaboration logged the end of the attempt's heartbeats as an error of a tactic block (Lean's
`runTactic`) before the attempt threw. The attempt is dropped with its messages, so `certilean` keeps
the first verdict with no error, adds no constant of the second decision and no claim from the cells
stored. One example of the boundary, not a result for every function.
-/

namespace CertiLean.Tactic.FirstVerdictKeptNoErrorTests

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option Elab.async false in
set_option maxHeartbeats 23750 in
certilean Std.Time.Month.Quarter.ofMonth

open Lean Elab in
run_cmd Command.liftTermElabM do
  let ns := `Std.Time.Month.Quarter.ofMonth.certified
  let env ← getEnv
  let some reached := env.find? (ns ++ `refines_reached) | throwError "the first verdict is lost"
  unless reached.type.getUsedConstants.contains (ns ++ `program) do
    throwError "the claim at a reached memory is not of the program of the first decision"
  if [`refines_initial_cells, `again ++ `program].any (env.contains <| ns ++ ·) then
    throwError "a constant of the second decision was added"

end CertiLean.Tactic.FirstVerdictKeptNoErrorTests
