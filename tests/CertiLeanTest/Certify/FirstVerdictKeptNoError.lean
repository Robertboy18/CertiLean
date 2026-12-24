/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# The first verdict, with no error, when the second decision runs out late

With 11000 heartbeats the second decision on `Std.Time.Month.Quarter.ofMonth`
has more time than in `FirstVerdictKept` but still falls short. Its provisional
declarations and any errors from that attempt must be discarded together.
-/

namespace CertiLean.Tactic.FirstVerdictKeptNoErrorTests

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option Elab.async false in
set_option maxHeartbeats 11000 in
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
