/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Codegen.Forge

/-!
# A certificate proved from a theorem the kernel did not check

`lake exe certify --strict` exits with 1 on this module:

* `bad : False` is added under `set_option debug.skipKernelTC true`, without the kernel's
  check, with the proof `True.intro`. `forge_certificate f from bad` adds the certificates of
  `f` with their generated statements, `f.codegen.refines` and `f.codegen.returns` proved from
  `bad`. The statements are the generated ones and `bad` uses no axiom. Certify has the kernel
  check again the declarations of the module that `f` and its certificates depend on; the kernel
  rejects `bad`, and `f` is not certified.
* `g` has no certificate in the module and does not depend on `bad`: it is certified.
-/

namespace LeanCodegen.Tactic.UncheckedTests

set_option debug.skipKernelTC true in
theorem bad : False := by
  run_tac do
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

/-- The identity, whose certificates are proved from `bad`. -/
def f (x : UInt32) : UInt32 := x

forge_certificate f from bad

/-- A function of the module that does not depend on `bad`. -/
def g (_ : UInt32) : UInt32 := 7

end LeanCodegen.Tactic.UncheckedTests
