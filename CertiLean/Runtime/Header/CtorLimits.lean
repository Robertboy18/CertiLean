/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Impure.Ready
import CertiLean.Runtime.Header.Constants

namespace CertiLean.LeanHeader

/-- The model's tag and exclusive constructor-size bounds agree with the generated record. -/
theorem runtimeLimits_lean64 :
    RuntimeLimits.lean64.maxCtorTag = constants.maxCtorTag ∧
      RuntimeLimits.lean64.maxCtorFields = constants.maxCtorFields ∧
      RuntimeLimits.lean64.maxCtorScalarBytes = constants.maxCtorScalarsSize :=
  ⟨rfl, rfl, rfl⟩

/-- The exclusive field and scalar bounds are the successors of the respective raw macros. -/
theorem ctorLimits_exclusive_eq :
    constants.maxCtorFields = ctorHeaderMaxima.maxNumObjs + 1 ∧
      constants.maxCtorScalarsSize = ctorHeaderMaxima.maxScalarsSize + 1 :=
  ⟨rfl, rfl⟩

/-- `CtorReady` checks precisely the three bounds of the pinned LP64 `lean_alloc_ctor`. -/
theorem ctorReady_lean64_iff (info : Lean.Compiler.LCNF.CtorInfo) :
    CtorReady RuntimeLimits.lean64 info ↔
      info.cidx ≤ constants.maxCtorTag ∧ info.size ≤ ctorHeaderMaxima.maxNumObjs ∧
        8 * info.usize + info.ssize ≤ ctorHeaderMaxima.maxScalarsSize := by
  simp only [CtorReady, runtimeLimits_lean64.1, runtimeLimits_lean64.2.1,
    runtimeLimits_lean64.2.2, ctorLimits_exclusive_eq.1, ctorLimits_exclusive_eq.2,
    Nat.lt_add_one_iff] <;> rfl

end CertiLean.LeanHeader
