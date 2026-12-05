/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the ground route in phase S

With the option `codegen.ground`, `certify_codegen` on a simple ground declaration runs the ground
route in phase S (`Tactic.Codegen.groundRejection`): the verdict is still a rejection in phase S,
and its reason names `x.codegen.ground`, which the kernel has checked; `certify_codegen` discards
it with the other declarations of the rejection. Without the option, the reason is the one of
`noDefinitionRejection` (`LeanCodegenTest.Codegen.Ground`).
-/

namespace LeanCodegenTest.Program.GroundHook

/-- A pair constant, a simple ground declaration: the C file has no function for it. -/
def pair : Nat × Nat := (1, 2)

set_option codegen.ground true

/--
error: certify_codegen: S (selection): LeanCodegenTest.Program.GroundHook.pair is a simple ground
declaration: the C file has no function for it, only the global
lp_leanCodegen_LeanCodegenTest_Program_GroundHook_pair that points to a static object, and certify
has no route for ground constants; the ground route checks
[LeanCodegenTest.Program.GroundHook.pair.codegen.ground] with the kernel: in the initial memory of
the program reconstructed from the recording, the global points to a static object graph that
represents GroundLayout.layout LeanCodegenTest.Program.GroundHook.pair, the layout of the value of
the Lean definition, which the kernel checked is the value read from the C of the recording, which
phase B compared with EmitC's (that the GroundLayout instances are Lean's layout is not proved)
(the rejection discards the declarations; certify_ground keeps them)
-/
#guard_msgs (drop warning, all, whitespace := lax) in
certify_codegen pair

end LeanCodegenTest.Program.GroundHook
