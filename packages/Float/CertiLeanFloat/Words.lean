/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Model
public import CertiLean.Contract.Rows.FloatBits
public import CertiLean.CompCert.V318.Concrete.Cop

/-!
# Exact C words for FloatLib arithmetic

CertiLean's CompCert model chooses the first NaN argument and quiets it. An invalid
operation without a NaN operand produces the target's default NaN. `resultBits` applies
just that rule to the configured FloatLib answer. Every other result keeps all its bits.
Negation preserves the payload and simply flips the sign, including on a signaling NaN.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange (Model)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete (FloatFormat)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- The stored bits of the configured word, before any conversion through Lean. -/
  def bits (x : ConfiguredBinary) : StoredWord := x.raw.val

  /-- This read preserves the entire interchange encoding. -/
  @[simp] theorem bits_ofBits (w : StoredWord) : bits (ofNativeBits w) = w := rfl

  /-- Bit transport is reversible, including for signaling NaNs. -/
  @[simp] theorem ofBits_bits (x : ConfiguredBinary) : ofNativeBits (bits x) = x := rfl

  /-- Clight reads the same logical float as FloatLib at every pattern. -/
  theorem model_bits (x : ConfiguredBinary) :
      Concrete.ConfiguredBinary.model (bits x) = decode x := rfl

  /-- The mask test used to select a NaN operand is FloatLib's NaN test. -/
  theorem nan_bits (x : ConfiguredBinary) : FloatFormat.isNaN (bits x) = isNaN x :=
    (Concrete.ConfiguredBinary.isNaN_ofBits (bits x)).symm.trans (decode_isNaN x)

  /-- The runtime finiteness test agrees with FloatLib on every word. -/
  theorem finite_bits (x : ConfiguredBinary) : FloatFormat.isFinite (bits x) = isFinite x :=
    (Concrete.ConfiguredBinary.isFinite_ofBits (bits x)).symm.trans (decode_isFinite x)

  /-- The runtime infinity test agrees with FloatLib on every word. -/
  theorem inf_bits (x : ConfiguredBinary) : FloatFormat.isInf (bits x) = isInfinite x :=
    (Concrete.ConfiguredBinary.isInf_ofBits (bits x)).symm.trans (decode_isInf x)

  /-- For a non-NaN word even the packed bits of the logical model are unchanged. -/
  theorem bits_decode {x : ConfiguredBinary} (h : isNaN x = false) :
      (decode x).toBits = bits x := by
    change (NativeFloat.ofBits (bits x)).toBits = _
    rw [Concrete.ConfiguredBinary.toBits_ofBits, FloatFormat.canonical, nan_bits, h]
    rfl

  /-- Apply the x86-64 NaN convention to an IEEE arithmetic result. -/
  def resultBits (x y z : ConfiguredBinary) : StoredWord :=
    if isNaN x then FloatFormat.quietNaN (bits x)
    else if isNaN y then FloatFormat.quietNaN (bits y)
    else if isNaN z then Concrete.ConfiguredBinary.defaultNaN
    else bits z

  /-- Any binary operation commuting with decoding yields this exact C result word. -/
  theorem binary_bits (f : NativeFloat.Model → NativeFloat.Model → NativeFloat.Model)
      (x y z : ConfiguredBinary) (law : decode z = f (decode x) (decode y)) :
      FloatFormat.binary f (bits x) (bits y) = resultBits x y z := by
    change (if FloatFormat.isNaN (bits x) then FloatFormat.quietNaN (bits x)
      else if FloatFormat.isNaN (bits y) then FloatFormat.quietNaN (bits y)
      else if (f (decode x) (decode y)).isNaN then Concrete.ConfiguredBinary.defaultNaN
      else (f (decode x) (decode y)).toBits) = _
    rw [← law, nan_bits, nan_bits, decode_isNaN, resultBits]
    cases hz : isNaN z with
    | true => rfl
    | false => rw [bits_decode hz]

  /-- Exact addition, including NaN selection and the sign of zero. -/
  theorem add_bits (x y : ConfiguredBinary) :
      FloatFormat.add (bits x) (bits y) = resultBits x y (x + y) :=
    binary_bits NativeFloat.Model.add x y _ (decode_add x y)

  /-- Exact subtraction, including when the second operand is a NaN. -/
  theorem sub_bits (x y : ConfiguredBinary) :
      FloatFormat.sub (bits x) (bits y) = resultBits x y (x - y) :=
    binary_bits NativeFloat.Model.sub x y _ (decode_sub x y)

  /-- Exact multiplication, including invalid zero times infinity. -/
  theorem mul_bits (x y : ConfiguredBinary) :
      FloatFormat.mul (bits x) (bits y) = resultBits x y (x * y) :=
    binary_bits NativeFloat.Model.mul x y _ (decode_mul x y)

  /-- Exact division, including signed zero denominators. -/
  theorem div_bits (x y : ConfiguredBinary) :
      FloatFormat.div (bits x) (bits y) = resultBits x y (x / y) :=
    binary_bits NativeFloat.Model.div x y _ (decode_div x y)

  /-- Negation flips just the sign bit. It never quiets a NaN. -/
  theorem neg_bits (x : ConfiguredBinary) : FloatFormat.neg (bits x) = bits (-x) := by
    have h := toModel_neg x
    rw [Model.neg_eq_toggleSign_of_supportsSignedZero _ (by decide)] at h
    exact (congrArg (fun a : Model .nativeFormat => StoredWord.ofBitVec (Model.toModelBits a)) h).symm

  /-- The Clight equality test agrees with IEEE equality. -/
  theorem equal_bits (x y : ConfiguredBinary) :
      FloatFormat.equal (bits x) (bits y) = (x == y) :=
    decode_beq x y

  /-- The Clight strict comparison agrees with IEEE order. -/
  theorem less_bits (x y : ConfiguredBinary) :
      FloatFormat.less (bits x) (bits y) = decide (x < y) :=
    decode_lt x y

  /-- The Clight non-strict comparison agrees with IEEE order. -/
  theorem lessEqual_bits (x y : ConfiguredBinary) :
      FloatFormat.lessEqual (bits x) (bits y) = decide (x ≤ y) :=
    decode_le x y

  /-- Ordered comparisons reject unordered inputs. Inequality accepts them. -/
  def test (c : Concrete.Scalar.Comparison) (x y : ConfiguredBinary) : Bool :=
    match c with
    | .equal => x == y
    | .notEqual => !(x == y)
    | .less => decide (x < y)
    | .lessEqual => decide (x ≤ y)
    | .greater => decide (y < x)
    | .greaterEqual => decide (y ≤ x)

  /-- All six Clight comparisons use the IEEE predicates on configured words. -/
  theorem test_bits (c : Concrete.Scalar.Comparison) (x y : ConfiguredBinary) :
      Concrete.Scalar.compareFloat c (bits x) (bits y) = test c x y := by
    cases c with
    | equal => exact equal_bits x y
    | notEqual => exact congrArg (!·) (equal_bits x y)
    | less => exact less_bits x y
    | lessEqual => exact lessEqual_bits x y
    | greater => exact less_bits y x
    | greaterEqual => exact lessEqual_bits y x
}

end CertiLean.IEEE
