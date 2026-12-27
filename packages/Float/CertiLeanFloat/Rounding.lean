/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Words
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Semantics
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Subtraction
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.DivisionSemantics
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics

/-!
# Real-number meaning of the result words

For finite results these corollaries identify the whole C word and its real
value, rounded once to nearest with ties to even. Division also needs a finite
denominator because division by infinity can produce a finite signed zero.
The unrestricted equations, including NaNs and overflow, live in `Words`.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange (Model FloatFormat)
open CertiLean.CompCert.V318

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Both the exact word and the rounded real value. The word distinguishes signed zeros. -/
  def Rounded (w : StoredWord) (z : ConfiguredBinary) (exactValue : ℝ) : Prop :=
    ofNativeBits w = z ∧ (toModel z).toReal = Model.roundAt .nativeFormat exactValue

  /-- Finite results need no NaN repair, so decoding determines the full word. -/
  private theorem rounded_of_decode {w : StoredWord} {z : ConfiguredBinary} {r : ℝ}
      (h : isFinite z = true) (same : decode (ofNativeBits w) = decode z)
      (rounded : (toModel z).toReal = Model.roundAt .nativeFormat r) : Rounded w z r :=
    ⟨eq_of_decode_eq same (Model.isNaN_eq_false_of_isFinite_eq_true _ h), rounded⟩

  /-- A finite addition result, with the nearest-even rounding law. -/
  theorem rounded_add (x y : ConfiguredBinary) (h : isFinite (x + y) = true) :
      Rounded (resultBits x y (x + y)) (x + y) ((toModel x).toReal + (toModel y).toReal) := by
    rw [← add_bits]
    apply rounded_of_decode h ((Concrete.ConfiguredBinary.model_add _ _).trans (decode_add x y).symm)
    have fin : (toModel (x + y)).isFinite = true := h
    rw [toModel_hAdd] at fin ⊢
    exact Model.toReal_add_eq_roundAt _ _ (by decide) fin

  /-- A finite subtraction result, with the nearest-even rounding law. -/
  theorem rounded_sub (x y : ConfiguredBinary) (h : isFinite (x - y) = true) :
      Rounded (resultBits x y (x - y)) (x - y) ((toModel x).toReal - (toModel y).toReal) := by
    rw [← sub_bits]
    apply rounded_of_decode h ((Concrete.ConfiguredBinary.model_sub _ _).trans (decode_sub x y).symm)
    have fin : (toModel (x - y)).isFinite = true := h
    rw [toModel_hSub] at fin ⊢
    exact Model.toReal_sub_eq_roundAt _ _ (by decide) fin

  /-- A finite multiplication result, with the nearest-even rounding law. -/
  theorem rounded_mul (x y : ConfiguredBinary) (h : isFinite (x * y) = true) :
      Rounded (resultBits x y (x * y)) (x * y) ((toModel x).toReal * (toModel y).toReal) := by
    rw [← mul_bits]
    apply rounded_of_decode h ((Concrete.ConfiguredBinary.model_mul _ _).trans (decode_mul x y).symm)
    have fin : (toModel (x * y)).isFinite = true := h
    rw [toModel_hMul] at fin ⊢
    exact Model.toReal_mul_eq_roundAt _ _ (by decide) fin

  /-- A finite division result, with the nearest-even rounding law. -/
  theorem rounded_div (x y : ConfiguredBinary) (hy : isFinite y = true) (h : isFinite (x / y) = true) :
      Rounded (resultBits x y (x / y)) (x / y) ((toModel x).toReal / (toModel y).toReal) := by
    rw [← div_bits]
    apply rounded_of_decode h ((Concrete.ConfiguredBinary.model_div _ _).trans (decode_div x y).symm)
    have fin : (toModel (x / y)).isFinite = true := h
    rw [toModel_hDiv] at fin ⊢
    exact Model.toReal_div_eq_roundAt _ _ (by decide) hy fin

  /-- The fused operation rounds the exact multiply-add only once. -/
  theorem rounded_fma (x y z : ConfiguredBinary) (h : isFinite (fma x y z) = true) :
      (toModel (fma x y z)).toReal = Model.roundAt .nativeFormat
        ((toModel x).toReal * (toModel y).toReal + (toModel z).toReal) := by
    have fin : (toModel (fma x y z)).isFinite = true := h
    rw [toModel_fma] at fin ⊢
    exact Model.toReal_fma_eq_roundAt _ _ _ (by decide) fin

  /-- Square root has the correctly rounded real value on finite nonnegative inputs. -/
  theorem rounded_sqrt (x : ConfiguredBinary) (h : isFinite x = true)
      (domain : (toModel x).isZero = true ∨ (toModel x).signBit = false) :
      (toModel (sqrt x)).toReal = Model.roundAt .nativeFormat (Real.sqrt (toModel x).toReal) := by
    rw [toModel_sqrt]
    exact Model.toReal_sqrt_eq_roundAt _ (by decide) h domain
}

end CertiLean.IEEE
