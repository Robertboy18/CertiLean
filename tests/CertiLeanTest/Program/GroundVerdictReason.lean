/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify

/-!
# The reason of the ground route in the rejection of a simple ground declaration

`certilean` on a simple ground declaration runs the ground route first
(`Tactic.Certify.groundVerdict?`). When the route does not certify the declaration, the rejection
in phase S ends with the error of the route (`Tactic.Certify.certifyRecorded`). `taken` is a
`Name` literal, which the route certifies in a module where nothing else is named like its
constants (as `label` in `Program/GroundHook.lean`); here a definition takes the name
`taken.certified.groundEvaluation` of the first constant that the route adds, so the route fails
there and the rejection says so.
-/

namespace CertiLeanTest.Program.GroundVerdictReason

/-- A `Name` literal, a simple ground declaration whose body calls `Lean.Name.mkStr2`. -/
def taken : Lean.Name := `ground.taken

/-- A definition under the name of the evaluation that the ground route adds for `taken`. -/
def taken.certified.groundEvaluation : Nat := 0

-- `taken` stays rejected in phase S, and the rejection ends with the error of the ground route.
/--
error: certilean: S (selection): CertiLeanTest.Program.GroundVerdictReason.taken is a simple
ground declaration: the C file has no function for it, only the global
lp_certiLean_CertiLeanTest_Program_GroundVerdictReason_taken that points to a static object, and
the ground route does not certify it; (kernel) constant has already been declared
'CertiLeanTest.Program.GroundVerdictReason.taken.certified.groundEvaluation'
-/
#guard_msgs in
certilean taken

end CertiLeanTest.Program.GroundVerdictReason
