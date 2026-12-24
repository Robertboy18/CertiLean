/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import Std.Time.Date.Unit.Month

/-!
# The first verdict when the claim of the second decision does not fit

`Std.Time.Month.Quarter.ofMonth` has the claim at a reached memory (`refines_reached`) from its first
decision, at the inline-closure header, and takes the claim from its cells stored
(`refines_initial_cells`) from the second decision, without that header (NestedCells.lean). At
10000 heartbeats only the first decision fits. Its claim must refer to its own program,
with no constants left over from the second decision.
-/

namespace CertiLean.Tactic.FirstVerdictKeptTests

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option Elab.async false in
set_option maxHeartbeats 10000 in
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

end CertiLean.Tactic.FirstVerdictKeptTests
