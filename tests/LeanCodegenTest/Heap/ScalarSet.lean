/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarSet

/-!
# The front chain of scalar setters

`ScalarSetChain.strip target code` (`Data/ScalarSet.lean`) reduces by `rfl` on concrete code: it
removes the setters on `target` whose conditions hold and stops at the first other statement,
at a setter on another local, and at a setter whose offset or index does not fit in 32 bits.
`ScalarSetChain.strip_chain` turns each result into a `ScalarSetChain`.
-/

namespace LeanCodegenTest.Heap.ScalarSet

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- A setter on another local ends the chain. -/
example :
    ScalarSetChain.strip ⟨`x⟩
        (.uset ⟨`x⟩ 1 ⟨`y⟩ (.uset ⟨`z⟩ 1 ⟨`y⟩ (.return ⟨`y⟩))) =
      .uset ⟨`z⟩ 1 ⟨`y⟩ (.return ⟨`y⟩) := by
  rfl

/-- A `uset` index that does not fit in 32 bits ends the chain. -/
example :
    ScalarSetChain.strip ⟨`x⟩
        (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ UInt32.size ⟨`y⟩ (.return ⟨`x⟩))) =
      .uset ⟨`x⟩ UInt32.size ⟨`y⟩ (.return ⟨`x⟩) := by
  rfl

/-- The whole run of setters on `x` before the `return` is a chain. -/
example :
    ScalarSetChain ⟨`x⟩ (.return ⟨`x⟩)
      (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ 1 ⟨`y⟩ (.return ⟨`x⟩))) :=
  ScalarSetChain.strip_chain ⟨`x⟩ (.uset ⟨`x⟩ 0 ⟨`y⟩ (.uset ⟨`x⟩ 1 ⟨`y⟩ (.return ⟨`x⟩)))

end LeanCodegenTest.Heap.ScalarSet
