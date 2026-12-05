/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Ground

/-!
# The ground route on a closure-valued instance

A closure-valued instance has no ground claim: its global points to a static closure
(`lean_closure_object`), which the reader `ToClight.pointerGroundValue?` does not read.
`certify_ground` runs the bridge check, which accepts the recording, and then rejects the
instance with the reader's reason (`Tactic.Codegen.groundValue`) before any kernel work. The
positive tests of the route are in `LeanCodegenTest.Program.GroundRoute`.
-/

namespace LeanCodegenTest.Program.GroundClosure

/-- A point with two natural-number coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- A closure-valued instance: its global points to a static closure. -/
instance instAddPoint : Add Point := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

/--
error: certify_ground: the reader reads no ground value from
lp_leanCodegen_LeanCodegenTest_Program_GroundClosure_instAddPoint, the global of
LeanCodegenTest.Program.GroundClosure.instAddPoint: its static object graph has an object other
than a ground string or constructor (a closure, an array or a byte array), or a field that is
neither boxed nor an address
-/
#guard_msgs (whitespace := lax) in
certify_ground instAddPoint

end LeanCodegenTest.Program.GroundClosure
