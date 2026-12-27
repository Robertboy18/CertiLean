/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Widths
public import FloatLib.Floats.Formats.IEEE754.Native.Operations
public import FloatLib.Floats.Formats.IEEE754.Native.Compare
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Proof

/-!
# Binary32 and binary64 words at Lean's logical interface

`decode` accepts every FloatLib binary32 or binary64 word, including signaling NaNs and arbitrary
payloads. The operations below act on the original words. We compare their results in
Lean’s packed model, which keeps the sign of zero and has just one NaN. For the stronger equality
of words when a result is a number or infinity, see `eq_of_decode_eq`.

FloatLib already proves the equations on imports of Lean floats. Here we also handle C
arguments that have never passed through Lean's NaN canonicalization.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Read an interchange word with Lean 4.37's NaN convention. -/
  def decode (x : ConfiguredBinary) : NativeFloat.Model := NativeFloat.Model.pack (Model.toModel (toModel x))

  /-- Raw inputs are read by the same function that CertiLean uses on C floats and doubles. -/
  @[simp] theorem decode_bits (x : StoredWord) : decode (ofNativeBits x) = NativeFloat.Model.ofBits x := rfl

  /-- Decoding loses nothing on the image of the native type. -/
  @[simp] theorem decode_float (x : NativeFloat) : decode (ofNativeFloat x) = x.toModel :=
    Model.toNativeFloatModel_ofNativeFloatModel x.toModel

  /-- The model of an exported word is exactly the decoded word. -/
  theorem export_model (x : ConfiguredBinary) : (toNativeFloat x).toModel = decode x :=
    toModel_toNativeFloat_eq x

  /-- Unpacking commutes with the conversion even when the original word is noncanonical. -/
  theorem unpack_decode (x : ConfiguredBinary) : (decode x).unpack = Model.toModel (toModel x) :=
    Model.unpack_toNativeFloatModel _

  /-- Two arbitrary words read as the same Lean value precisely when their unpackings agree. -/
  theorem decode_eq_iff (x y : ConfiguredBinary) :
      decode x = decode y ↔ Model.toModel (toModel x) = Model.toModel (toModel y) :=
    Model.toNativeFloatModel_eq_iff _ _

  /-- FloatLib's NaN test includes every payload and both signs. -/
  theorem decode_isNaN (x : ConfiguredBinary) : (decode x).isNaN = isNaN x := by
    rw [NativeFloat.Model.isNaN, unpack_decode, Model.isNaN_toModel (by decide)]
    rfl

  /-- Infinite values survive decoding. -/
  theorem decode_isInf (x : ConfiguredBinary) : (decode x).isInf = isInfinite x := by
    rw [NativeFloat.Model.isInf, unpack_decode, Model.isInf_toModel (by decide)]
    rfl

  /-- The finite predicate includes both zeros and all subnormals. -/
  theorem decode_isFinite (x : ConfiguredBinary) : (decode x).isFinite = isFinite x := by
    rw [NativeFloat.Model.isFinite, unpack_decode, Model.isFinite_toModel (by decide)]
    rfl

  /-- Outside NaN, equality in Lean implies equality of the entire words, even at zero. -/
  theorem eq_of_decode_eq {x y : ConfiguredBinary} (h : decode x = decode y)
      (hy : isNaN y = false) : x = y := by
    have hx : isNaN x = false := by rw [← decode_isNaN, h, decode_isNaN, hy]
    apply Configured.Family.toModel_injective
    have e := (Model.toModel_eq_iff_canonicalizeModel_eq _ _).mp ((decode_eq_iff x y).mp h)
    rw [Model.canonicalizeModel_eq_self _ (Model.isModelCanonical_of_isNaN_eq_false (by decide) hx),
      Model.canonicalizeModel_eq_self _ (Model.isModelCanonical_of_isNaN_eq_false (by decide) hy)] at e
    exact e

  /- Arithmetic rounded to nearest, ties to even -/

  /-- Transfer a FloatLib rounding theorem whose result is stated up to NaN normalization. -/
  private theorem decode_round (x : ConfiguredBinary) (v : Float.Model.UnpackedFloat)
      (h : Model.canonicalizeModel (toModel x) = Model.ofModel .nativeFormat v) :
      decode x = NativeFloat.Model.pack v :=
    Model.ofNativeFloatModel_injective h

  /-- Addition includes infinities of opposite sign. -/
  theorem decode_add (x y : ConfiguredBinary) :
      decode (x + y) = NativeFloat.Model.add (decode x) (decode y) := by
    rw [NativeFloat.Model.add, unpack_decode, unpack_decode]
    apply decode_round
    rw [toModel_hAdd]
    exact Model.canonicalizeModel_add_eq_model (by decide) _ _

  /-- Subtraction may flip the sign of a NaN in the second argument. -/
  theorem decode_sub (x y : ConfiguredBinary) :
      decode (x - y) = NativeFloat.Model.sub (decode x) (decode y) := by
    rw [NativeFloat.Model.sub, unpack_decode, unpack_decode]
    apply decode_round
    rw [toModel_hSub]
    exact Model.canonicalizeModel_sub_eq_model (by decide) _ _

  /-- Multiplication includes zero times infinity. -/
  theorem decode_mul (x y : ConfiguredBinary) :
      decode (x * y) = NativeFloat.Model.mul (decode x) (decode y) := by
    rw [NativeFloat.Model.mul, unpack_decode, unpack_decode]
    apply decode_round
    rw [toModel_hMul]
    exact Model.canonicalizeModel_mul_eq_model (by decide) _ _

  /-- Division includes zero denominators. -/
  theorem decode_div (x y : ConfiguredBinary) :
      decode (x / y) = NativeFloat.Model.div (decode x) (decode y) := by
    rw [NativeFloat.Model.div, unpack_decode, unpack_decode]
    apply decode_round
    rw [toModel_hDiv]
    exact Model.canonicalizeModel_div_eq_model (by decide) _ _

  /-- Square root preserves negative zero and handles negative inputs. -/
  theorem decode_sqrt (x : ConfiguredBinary) :
      decode (sqrt x) = NativeFloat.Model.sqrt (decode x) := by
    rw [NativeFloat.Model.sqrt, unpack_decode]
    apply decode_round
    rw [toModel_sqrt]
    exact Model.canonicalizeModel_sqrt_eq_model (by decide) _

  /-- Fused multiply-add rounds just once, including on cancellation. -/
  theorem decode_fma (x y z : ConfiguredBinary) :
      decode (fma x y z) = NativeFloat.Model.fma (decode x) (decode y) (decode z) := by
    rw [NativeFloat.Model.fma, unpack_decode, unpack_decode, unpack_decode]
    apply decode_round
    rw [toModel_fma]
    exact Model.canonicalizeModel_fma_eq_model (by decide) _ _ _

  /- Sign and extrema -/

  /-- The negation of a NaN still reads as the one Lean NaN. -/
  theorem decode_neg (x : ConfiguredBinary) :
      decode (-x) = NativeFloat.Model.neg (decode x) := by
    rw [NativeFloat.Model.neg, unpack_decode]
    unfold decode
    rw [toModel_neg, Model.toModel_neg (by decide)]

  /-- Taking the absolute value clears the sign of negative zero. -/
  theorem decode_abs (x : ConfiguredBinary) :
      decode (abs x) = NativeFloat.Model.abs (decode x) := by
    rw [NativeFloat.Model.abs, unpack_decode]
    unfold decode
    rw [toModel_abs, Model.toModel_abs (by decide)]

  /-- Minimum propagates a NaN and takes negative zero on opposite zeros. -/
  theorem decode_minimum (x y : ConfiguredBinary) :
      decode (minimum x y) = NativeFloat.Model.minimum (decode x) (decode y) := by
    rw [NativeFloat.Model.minimum, unpack_decode, unpack_decode]
    unfold decode
    rw [toModel_minimum, Model.toModel_minimum (by decide)]

  /-- Maximum propagates a NaN and takes positive zero on opposite zeros. -/
  theorem decode_maximum (x y : ConfiguredBinary) :
      decode (maximum x y) = NativeFloat.Model.maximum (decode x) (decode y) := by
    rw [NativeFloat.Model.maximum, unpack_decode, unpack_decode]
    unfold decode
    rw [toModel_maximum, Model.toModel_maximum (by decide)]

  /-- Numeric minimum ignores a single NaN. -/
  theorem decode_minimumNumber (x y : ConfiguredBinary) :
      decode (minimumNumber x y) = NativeFloat.Model.minimumNumber (decode x) (decode y) := by
    rw [NativeFloat.Model.minimumNumber, unpack_decode, unpack_decode]
    unfold decode
    rw [toModel_minimumNumber, Model.toModel_minimumNumber (by decide)]

  /-- Numeric maximum ignores a single NaN. -/
  theorem decode_maximumNumber (x y : ConfiguredBinary) :
      decode (maximumNumber x y) = NativeFloat.Model.maximumNumber (decode x) (decode y) := by
    rw [NativeFloat.Model.maximumNumber, unpack_decode, unpack_decode]
    unfold decode
    rw [toModel_maximumNumber, Model.toModel_maximumNumber (by decide)]

  /- Unordered comparisons -/

  /-- An unordered comparison returns `none`, while the two zeros compare equal. -/
  theorem decode_compare (x y : ConfiguredBinary) :
      (decode x).compare (decode y) = Model.compare (toModel x) (toModel y) := by
    rw [NativeFloat.Model.compare, unpack_decode, unpack_decode, Model.compare_toModel (by decide)]

  /-- IEEE equality is the Boolean equality used by Lean, including at NaN. -/
  theorem decode_beq (x y : ConfiguredBinary) : ((decode x) == (decode y)) = (x == y) := by
    change ((decode x).compare (decode y) == some .eq) =
      (FloatLib.Floats.ExecFloat.compare x y == some .eq)
    rw [decode_compare, compare_eq_compare_toModel]

  /-- Strict order agrees even when one argument is unordered. -/
  theorem decode_lt (x y : ConfiguredBinary) : (decode x).lt (decode y) = decide (x < y) := by
    change ((decode x).compare (decode y) == some .lt) = _
    apply Bool.eq_iff_iff.mpr
    rw [decode_compare, beq_iff_eq, decide_eq_true_iff, lt_iff_compare_eq_lt]

  /-- Weak order is false when either input is a NaN. -/
  theorem decode_le (x y : ConfiguredBinary) : (decode x).le (decode y) = decide (x ≤ y) := by
    change ((decode x).compare (decode y)).any (·.isLE) = _
    apply Bool.eq_iff_iff.mpr
    rw [decode_compare, decide_eq_true_iff, le_iff_compare_eq_lt_or_eq]
    cases Model.compare (toModel x) (toModel y) with
    | none => simp
    | some ord => cases ord <;> simp [Ordering.isLE]
}

end CertiLean.IEEE
