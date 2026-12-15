/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground

/-!
# The ground route on an `[init]` declaration

A declaration with an `[init]` attribute has no ground claim: the module initializer sets its
global, which points to no static object. `certify_ground` rejects it with that reason
(`Tactic.Certify.groundCName`) before any kernel work.
-/

namespace CertiLeanTest.Program.GroundInit

/-- A counter that the module initializer creates. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0

/--
error: certify_ground: CertiLeanTest.Program.GroundInit.counter has an [init] attribute: the
module initializer sets its global lp_certiLean_CertiLeanTest_Program_GroundInit_counter,
which has no static object
-/
#guard_msgs (whitespace := lax) in
certify_ground counter

end CertiLeanTest.Program.GroundInit
