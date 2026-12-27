/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Words
public import X86Float.LeanFloat

/-!
# Clight and SSE signs and comparison results

All six predicates can be expressed by equality and the two ordered comparisons.
The proof covers unordered operands. It concerns the resulting truth value, not
whether a signaling instruction would set an exception flag.
-/

@[expose] public section

namespace CertiLean.IEEE

open CertiLean.CompCert.V318
open FloatLib.Floats
open X86Float

/-- The SSE decision for each Clight comparison, reversing the operands for greater-than. -/
def SSE.test {f : IEEEFloat.Format} (c : Concrete.Scalar.Comparison) (x y : IEEEFloat.Bits f) :
    Bool :=
  match c with
  | .equal => (Spec.eq f x y).1
  | .notEqual => !(Spec.eq f x y).1
  | .less => (Spec.lt f x y).1
  | .lessEqual => (Spec.le f x y).1
  | .greater => (Spec.lt f y x).1
  | .greaterEqual => (Spec.le f y x).1

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The x86 sign flip preserves even the payload of a signaling NaN. -/
  theorem sse_neg (x : ConfiguredBinary) :
      IEEEFloat.Spec.neg .nativeFormat (bits x).toBitVec = (bits (-x)).toBitVec :=
    congrArg StoredWord.toBitVec (neg_bits x)

  /-- Reuse the x86 library's comparisons on native words at either width. -/
  private theorem test_of
      (eq : ∀ a b : IEEEFloat.Bits .nativeFormat,
        (Spec.eq .nativeFormat a b).1 =
          (NativeFloat.ofBits (.ofBitVec a)).beq (NativeFloat.ofBits (.ofBitVec b)))
      (lt : ∀ a b : IEEEFloat.Bits .nativeFormat,
        (Spec.lt .nativeFormat a b).1 =
          (NativeFloat.ofBits (.ofBitVec a)).lt (NativeFloat.ofBits (.ofBitVec b)))
      (le : ∀ a b : IEEEFloat.Bits .nativeFormat,
        (Spec.le .nativeFormat a b).1 =
          (NativeFloat.ofBits (.ofBitVec a)).le (NativeFloat.ofBits (.ofBitVec b)))
      (c : Concrete.Scalar.Comparison) (x y : ConfiguredBinary) :
      SSE.test (f := .nativeFormat) c (bits x).toBitVec (bits y).toBitVec = test c x y := by
    cases c with
    | equal => exact (eq _ _).trans (decode_beq x y)
    | notEqual => exact congrArg (!·) ((eq (bits x).toBitVec (bits y).toBitVec).trans (decode_beq x y))
    | less => exact (lt _ _).trans (decode_lt x y)
    | lessEqual => exact (le _ _).trans (decode_le x y)
    | greater => exact (lt _ _).trans (decode_lt y x)
    | greaterEqual => exact (le _ _).trans (decode_le y x)
}

/-- Single precision comparison on any two words, including signaling NaNs. -/
theorem Binary32.sse_test (c : Concrete.Scalar.Comparison) (x y : Binary32) :
    SSE.test (f := .binary32) c (Binary32.bits x).toBitVec (Binary32.bits y).toBitVec =
      Binary32.test c x y :=
  Binary32.test_of F32.eq_eq_float_beq F32.lt_eq_float_lt F32.le_eq_float_le c x y

/-- Double precision comparison on any two words, including signaling NaNs. -/
theorem Binary64.sse_test (c : Concrete.Scalar.Comparison) (x y : Binary64) :
    SSE.test (f := .binary64) c (Binary64.bits x).toBitVec (Binary64.bits y).toBitVec =
      Binary64.test c x y :=
  Binary64.test_of F64.eq_eq_float_beq F64.lt_eq_float_lt F64.le_eq_float_le c x y

end CertiLean.IEEE
