/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Ground

/-!
# The ground route on an `[init]` declaration

A declaration with an `[init]` attribute has no ground claim: the module initializer sets its
global, which points to no static object. `certify_ground` rejects it with that reason
(`Tactic.Codegen.groundCName`) before any kernel work.
-/

namespace LeanCodegenTest.Program.GroundInit

/-- A counter that the module initializer creates. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0

/--
error: certify_ground: LeanCodegenTest.Program.GroundInit.counter has an [init] attribute: the
module initializer sets its global lp_leanCodegen_LeanCodegenTest_Program_GroundInit_counter,
which has no static object
-/
#guard_msgs (whitespace := lax) in
certify_ground counter

end LeanCodegenTest.Program.GroundInit
