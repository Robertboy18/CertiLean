/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Model
public import FloatLib.Floats.Formats.IEEE754.Native.Integer
public import FloatLib.Floats.Formats.IEEE754.Native.Literal

/-!
# Numbers at the floating-point boundary

An integer or decimal is rounded once from its exact rational value. Conversion in
the other direction truncates a finite dyadic toward zero. Lean's signed and unsigned
clamps then implement saturation. The model sends NaN to zero and infinities to the
corresponding endpoint.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange

/-- Integer input to the final clamp, expressed with FloatLib's exact decoder and rounder. -/
def truncate {fmt : FloatFormat} (x : Model fmt) (lower upper : Int) : Int :=
  match x.exactValue with
  | .finite d => Model.roundDyadicToInt .towardZero d
  | .infinity negative => if negative then lower else upper
  | .nan .. => 0

/-- The sign from the exact rational is the one in FloatLib's nearest-even integer rule. -/
private theorem int_round (fmt : FloatFormat) (h : fmt.isIEEE = true) (n : Int) :
    Model.ofModel fmt (Float.Model.UnpackedFloat.ofInt fmt.toModel n) = Model.ofRat fmt n := by
  rw [Model.ofModel_ofInt_eq_roundRat fmt h, FloatLib.Numerics.SignedRat.negative_ofRat,
    ← decide_eq_decide.mpr (Rat.num_neg (a := (n : Rat)))]
  rfl

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Import the packed model as a FloatLib word, preserving its entire valid encoding. -/
  def encode (x : NativeFloat.Model) : ConfiguredBinary := ofNativeFloat (.ofModel x)

  /-- The conversion preserves the original logical value without any finiteness restriction. -/
  @[simp] theorem decode_encode (x : NativeFloat.Model) : decode (encode x) = x :=
    decode_float (.ofModel x)

  /-- Arbitrary naturals round from their exact value, including overflow. -/
  theorem encode_nat (n : Nat) :
      encode (NativeFloat.Model.ofNat n) = ofRat (n : Rat) := by
    apply Configured.Family.toModel_injective
    change _ = toModel (ofRat (n : Rat) : ConfiguredBinary)
    rw [toModel_ofRat]
    exact Model.ofModel_ofNat_eq_ofRat (fmt := .nativeFormat) (by decide) n

  /-- Arbitrary signed integers round from their exact value. -/
  theorem encode_int (n : Int) :
      encode (NativeFloat.Model.ofInt n) = ofRat (n : Rat) := by
    apply Configured.Family.toModel_injective
    change _ = toModel (ofRat (n : Rat) : ConfiguredBinary)
    rw [toModel_ofRat]
    exact int_round .nativeFormat (by decide) n

  /-- The decimal mantissa and signed exponent may be arbitrarily large. -/
  theorem encode_scientific (m : Nat) (e : Int) :
      encode (NativeFloat.Model.ofScientific m e) = ofRat ((m : Rat) * 10 ^ e) := by
    apply Configured.Family.toModel_injective
    change _ = toModel (ofRat ((m : Rat) * 10 ^ e) : ConfiguredBinary)
    rw [toModel_ofRat]
    exact Model.ofModel_ofScientific (fmt := .nativeFormat) (by decide) (by decide) m e

  /-- All fixed-width conversions share this theorem before the type's final clamp. -/
  theorem decode_truncate (x : ConfiguredBinary) (lower upper : Int) :
      (decode x).unpack.toInt lower upper = truncate (toModel x) lower upper := by
    rw [unpack_decode]
    exact Model.toInt_toModel_eq (by decide) _ _ _
}

end CertiLean.IEEE
