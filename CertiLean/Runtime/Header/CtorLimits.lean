/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Header.Constants
public import CertiLean.Impure.Ready

/-!
# Constructor limits of `lean_alloc_ctor`

`lean_alloc_ctor(tag, num_objs, scalar_sz)` of Lean 4.37's `lean.h` asserts
`tag <= LeanMaxCtorTag && num_objs <= LEAN_MAX_CTOR_NUM_OBJS && scalar_sz <= LEAN_MAX_CTOR_SCALARS_SIZE`,
and that header sets these macros to 243, 255 and 1023. Lean's emitter passes
`sizeof(size_t)*usize + ssize` as `scalar_sz`, which is `8 * usize + ssize` on LP64. This module
relates the limits of `RuntimeLimits.lean64` to the generated record `constants` of
`EmitC.Header.Constants`:

* `runtimeLimits_lean64`: the tag bound and the exclusive field and scalar-byte bounds of
  `RuntimeLimits.lean64` are the fields `maxCtorTag`, `maxCtorFields` and `maxCtorScalarsSize` of
  `constants`;
* `ctorLimits_exclusive_eq`: the two exclusive bounds are the successors of the inclusive macro
  values `ctorHeaderMaxima.maxNumObjs` (255) and `ctorHeaderMaxima.maxScalarsSize` (1023);
* `ctorReady_lean64_iff`: `CtorReady RuntimeLimits.lean64 info` holds iff `info.cidx` is at most
  `constants.maxCtorTag`, `info.size` at most `maxNumObjs` and `8 * info.usize + info.ssize` at
  most `maxScalarsSize`, the three assertions of `lean_alloc_ctor` in inclusive form.
-/

@[expose] public section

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
