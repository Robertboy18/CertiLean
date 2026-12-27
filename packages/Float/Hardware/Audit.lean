/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanHardware
import CertiLean.Tactic.Axioms

/-! Check that the public entry points exist and audit the entire imported bridge. -/

open CertiLean.IEEE

#assert_axioms SSE.add
  SSE.fma
  SSE.sqrt
  SSE.convert_number
  sse_widen
  sse_narrow
  Binary32.sse_neg
  Binary64.sse_neg
  Binary32.sse_test
  Binary64.sse_test
  Binary32.sse_to_int
  Binary64.sse_of_int
  Binary32.sse_of_word
  Binary64.sse_to_word
  Binary32.total_sse_add
  Binary64.total_sse_div

#assert_axioms AArch64.test_eq
  AArch64.nan_priority
  AArch64.invalid_quotient
  Binary32.canonical_eq_iff
  Binary64.canonical_eq_iff
  Binary32.aarch64_compare
  Binary64.aarch64_compare
  Binary32.aarch64_to_int
  Binary64.aarch64_to_int
  Binary32.aarch64_to_word
  Binary64.aarch64_to_word
  Binary32.aarch64_of_word
  Binary64.aarch64_of_word
  Binary32.aarch64_sqrt
  Binary64.aarch64_sqrt
  Binary32.aarch64_fma
  Binary64.aarch64_fma
  Binary32.total_aarch64_beq
  Binary64.total_aarch64_beq
  Binary32.total_aarch64_lt
  Binary64.total_aarch64_lt
  Binary32.total_aarch64_le
  Binary64.total_aarch64_le
  Binary32.total_aarch64_neg
  Binary64.total_aarch64_neg
  Binary32.total_aarch64_add
  Binary64.total_aarch64_add
  Binary32.total_aarch64_sub
  Binary64.total_aarch64_sub
  Binary32.total_aarch64_mul
  Binary64.total_aarch64_mul
  Binary32.total_aarch64_div
  Binary64.total_aarch64_div
  total_aarch64_widen
  total_aarch64_narrow

#assert_axioms prefix CertiLean.IEEE

-- Unordered operands set V. Inequality succeeds and greater-or-equal fails.
example : (AArch64Float.Spec.fcmp .binary32 .default 0x7fc00001 0).1 = 0b0011 ∧
    AArch64.condition .notEqual 0b0011 = true ∧
    AArch64.condition .greaterEqual 0b0011 = false := by
  decide

-- Widen a signaling NaN, preserving its payload and setting the quiet bit.
example : (AArch64Float.Spec.fcvt .default .binary32 .binary64 0x7f800002).1 =
    0x7ff8000040000000 := by
  decide

-- The hardware operation saturates where the direct C cast is undefined.
example : (AArch64Float.Spec.fcvtzs .binary64 .default 32 0x7ff0000000000000).1 = 0x7fffffff ∧
    CertiLean.CompCert.V318.Concrete.FloatFormat.toWord UInt32 .signed
      (0x7ff0000000000000 : UInt64) = none := by
  decide
