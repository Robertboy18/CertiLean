/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# An imported helper

The imported half of a test of `lake exe certify` on a call of an imported definition: the
inlined identity `helper` on `UInt32`, which `LeanCodegenTest.Codegen.ImportClient` calls in a
function it certifies.
-/

namespace LeanCodegen.Tactic.ImportTests

/-- The identity on `UInt32`, inlined at its calls. -/
@[inline] def helper (x : UInt32) : UInt32 := x

end LeanCodegen.Tactic.ImportTests
