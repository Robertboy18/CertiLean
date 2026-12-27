/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Cross
public import CertiLeanHardware.Exact
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Saturating

/-!
# Exact SSE conversion between the two IEEE formats

The numerical case works for every pair of IEEE formats. The NaN case is
word-specific. SSE aligns the high bits of the fraction and sets the quiet bit.
-/

@[expose] public section

namespace CertiLean.IEEE

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.HardwareFloat
open X86Float

namespace SSE

variable {src dst : FloatFormat}

/-- The sign argument supplied by the decoder agrees with the sign of a nonzero value. -/
private theorem sign_of_value {x : Model src} (hx : x.isFinite = true)
    {q : ℚ} (hr : x.toReal = q) (hne : q ≠ 0) :
    x.signBit = decide (q < 0) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [decide_eq_true h]
    exact Model.signBit_eq_true_of_toReal_neg (hr.trans_lt (Rat.cast_lt_zero.mpr h))
  · rw [decide_eq_false (not_lt.mpr h.le)]
    exact Model.signBit_eq_false_of_toReal_pos hx (hr.symm ▸ Rat.cast_pos.mpr h)

/-- Decode once, then round the source number to the target grid, including overflow. -/
private theorem finite_cast (hs : src.isIEEE = true) (hd : dst.isIEEE = true)
    (hp : 2 ≤ dst.fracWidth) {x : Model src} (hx : x.isFinite = true) :
    (IEEEFloat.Spec.finite (hardwareFormat dst) .nearestEven
      (IEEEFloat.decode (toHardware x)).rat (toHardware x).sign).1 =
      toHardware (Model.cast src dst x) := by
  obtain ⟨d, h⟩ := Model.exists_toDyadic?_of_isFinite hx
  obtain ⟨be, m, hv, hr, _⟩ := decode_of_toDyadic hs h
  have hq : x.toReal = ((IEEEFloat.decode (toHardware x)).rat : ℝ) := by
    rw [Model.toReal_eq, h, hv, hr]
  rw [sign_toHardware, IEEEFloat.Spec.finite]
  split
  · rename_i hz
    have hz' := (Model.isZero_eq_true_iff_toReal_eq_zero x hx).mpr (by rw [hq, hz, Rat.cast_zero])
    rw [Model.cast_of_isZero .nearest hz']
    exact encode_zero hd _
  · rename_i hn
    have hrnd := Model.cast_roundsTo (dst := dst) hx
    rw [hq, sign_of_value hx hq hn] at hrnd
    exact encode_round_eq_of_roundsTo hd hp (mode := .nearest) (rm := .nearestEven) rfl hn hrnd

/-- The x86 conversion of any number, including either infinity, is a FloatLib cast. -/
theorem convert_number (hs : src.isIEEE = true) (hd : dst.isIEEE = true)
    (hp : 2 ≤ dst.fracWidth) {x : Model src} (hx : x.isNaN = false) :
    (Spec.convert (hardwareFormat src) (hardwareFormat dst) .nearestEven (toHardware x)).1 =
      toHardware (Model.cast src dst x) := by
  rw [Spec.convert_table, isNaN_toHardware hs, isInf_toHardware hs, hx, ite_eq_right (by decide)]
  cases hi : x.isInfinite with
  | false =>
    exact finite_cast hs hd hp (Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false x hx hi)
  | true =>
    rw [Model.cast_of_isInfinite hi, sign_toHardware]
    exact encode_inf hd _

/-- Independent sign, exponent and fraction fields occupy disjoint bits. -/
private theorem encode_nan {f : IEEEFloat.Format} (hp : 0 < f.fracBits)
    (s : Bool) {m : ℕ} (hm : m < 2 ^ f.fracBits) :
    IEEEFloat.encode (f := f) (.nan s (m ||| IEEEFloat.Value.quietBit f)) =
      BitVec.ofNat f.width (if s then 2 ^ (f.e + f.fracBits) else 0) |||
      BitVec.ofNat f.width (2 ^ f.fracBits * f.maxBExp) |||
      BitVec.ofNat f.width m ||| BitVec.ofNat f.width (IEEEFloat.Value.quietBit f) := by
  have hq : IEEEFloat.Value.quietBit f < 2 ^ f.fracBits :=
    Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hp (by decide))
  have hlow := Nat.or_lt_two_pow hm hq
  have hhigh : 2 ^ f.fracBits * f.maxBExp + (m ||| IEEEFloat.Value.quietBit f) <
      2 ^ (f.e + f.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ f.e)]
    calc
      _ < 2 ^ f.fracBits * (f.maxBExp + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by
        rw [IEEEFloat.Format.maxBExp, Nat.sub_add_cancel (Nat.two_pow_pos _)]
  have htop := Nat.two_pow_add_eq_or_of_lt hhigh 1
  rw [Nat.mul_one] at htop
  rw [IEEEFloat.encode_eq_encodeFields]
  simp only [IEEEFloat.encodeFields, IEEEFloat.Bits.ofFields, Nat.mul_comm f.maxBExp,
    Nat.add_assoc, ← BitVec.ofNat_or, Nat.or_assoc]
  cases s
  · simp [Nat.two_pow_add_eq_or_of_lt hlow]
  · rw [ite_eq_left (show true = true from rfl), htop, Nat.two_pow_add_eq_or_of_lt hlow]

/-- The extracted sign bit contributes either the destination's high bit or zero. -/
private theorem top_bit (n i j : ℕ) :
    (if (n / 2 ^ i % 2 == 1) then 2 ^ j else 0) = n / 2 ^ i % 2 * 2 ^ j := by
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

/-- A bit shift after truncation has the same low bits as a shift before truncation. -/
private theorem pack_shift (n m k : ℕ) :
    BitVec.ofNat k (n * 2 ^ m) = BitVec.ofNat k n <<< m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- A zero-extended, shifted sign bit has exactly the value used by the x86 encoding. -/
private theorem sign_field {n : ℕ} (w : BitVec n) (i j k : ℕ) :
    BitVec.ofNat k (w.toNat / 2 ^ i % 2 * 2 ^ j) =
      (w.extractLsb i i).zeroExtend k <<< j := by
  rw [pack_shift, BitVec.zeroExtend, ← BitVec.ofNat_toNat,
    BitVec.extractLsb_toNat, Nat.sub_self, Nat.shiftRight_eq_div_pow]

/-- The non-arithmetic part of the x86 rule is a shift of the fraction. -/
private theorem nan_fields {s d : IEEEFloat.Format} (hp : 0 < d.fracBits)
    {w : IEEEFloat.Bits s} {m : ℕ} (hm : m < 2 ^ d.fracBits)
    (hs : (if s.fracBits ≤ d.fracBits then w.frac * 2 ^ (d.fracBits - s.fracBits)
      else w.frac / 2 ^ (s.fracBits - d.fracBits)) = m) :
    (NaN.convert s d w).1 =
      (w.extractLsb (s.e + s.fracBits) (s.e + s.fracBits)).zeroExtend d.width <<<
        (d.e + d.fracBits) |||
      BitVec.ofNat d.width (2 ^ d.fracBits * d.maxBExp) |||
      BitVec.ofNat d.width m ||| BitVec.ofNat d.width (IEEEFloat.Value.quietBit d) := by
  simp only [NaN.convert, hs, encode_nan hp _ hm, IEEEFloat.Bits.sign, top_bit, sign_field]

/-- Widening puts the old payload in the top 23 bits, including the new quiet bit. -/
private theorem widen_nan (w : UInt32) :
    (NaN.convert (hardwareFormat .binary32) (hardwareFormat .binary64) w.toBitVec).1 =
      (widenNaN w).toBitVec := by
  let m := (w.toNat % 2 ^ 23) * 2 ^ 29
  have hm : m < 2 ^ 52 := by unfold m; omega
  refine (nan_fields (s := hardwareFormat .binary32) (d := hardwareFormat .binary64)
    (w := w.toBitVec) (by decide) hm ?_).trans ?_
  · rw [ite_eq_left (by decide)]; rfl
  simp only [widenNaN, UInt64.toBitVec_or]
  unfold m
  rw [← Nat.and_two_pow_sub_one_eq_mod w.toNat 23, pack_shift _ 29, UInt32.toNat_and]
  rfl

/-- Narrowing discards 29 low bits before setting the destination's quiet bit. -/
private theorem narrow_nan (w : UInt64) :
    (NaN.convert (hardwareFormat .binary64) (hardwareFormat .binary32) w.toBitVec).1 =
      (narrowNaN w).toBitVec := by
  let m := w.toNat % 2 ^ 52 / 2 ^ 29
  have hm : m < 2 ^ 23 := by unfold m; omega
  refine (nan_fields (s := hardwareFormat .binary64) (d := hardwareFormat .binary32)
    (w := w.toBitVec) (by decide) hm ?_).trans ?_
  · rw [ite_eq_right (by decide)]; rfl
  simp only [narrowNaN, UInt32.toBitVec_or]
  unfold m
  rw [← Nat.and_two_pow_sub_one_eq_mod w.toNat 52,
    UInt64.toNat_shiftRight,
    UInt64.toNat_or, UInt64.toNat_and, Nat.shiftRight_eq_div_pow, Nat.or_div_two_pow,
    UInt32.toBitVec_ofNat', BitVec.ofNat_or]
  simp only [BitVec.or_assoc]
  have quiet : BitVec.ofNat 32 (CompCert.V318.Concrete.Binary64.quietMask.toNat /
      2 ^ ((29 : UInt64).toNat % 64)) = CompCert.V318.Concrete.Binary32.quietMask.toBitVec := rfl
  rw [quiet, BitVec.or_self]
  rfl

end SSE

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- A FloatLib cast and a chosen payload rule suffice to prove a full SSE word equality. -/
  theorem castBits_sse {s : FloatFormat} (hs : s.isIEEE = true) (x : Model s) (nan : StoredWord)
      (hn : (NaN.convert (hardwareFormat s) (hardwareFormat .nativeFormat)
        (toHardware x)).1 = nan.toBitVec) :
      (Spec.convert (hardwareFormat s) (hardwareFormat .nativeFormat)
        .nearestEven (toHardware x)).1 = (castBits x nan).toBitVec := by
    unfold castBits
    cases h : x.isNaN with
    | true =>
      rw [Spec.convert_nan _ _ _ ((isNaN_toHardware hs x).trans h)]
      exact hn
    | false =>
      rw [SSE.convert_number hs (by decide) (by decide) h, ← toModel_castFrom x]
      rfl
}

/-- The Clight single-to-double result is the x86 word for every source bit pattern. -/
theorem sse_widen (x : Binary32) :
    (Spec.convert (hardwareFormat .binary32) (hardwareFormat .binary64) .nearestEven
      (Binary32.bits x).toBitVec).1 = (widen x).toBitVec :=
  Binary64.castBits_sse (s := .binary32) (by decide) (toModel x) _ (SSE.widen_nan _)

/-- The Clight double-to-single result is the x86 word, including overflow and NaN payloads. -/
theorem sse_narrow (x : Binary64) :
    (Spec.convert (hardwareFormat .binary64) (hardwareFormat .binary32) .nearestEven
      (Binary64.bits x).toBitVec).1 = (narrow x).toBitVec :=
  Binary32.castBits_sse (s := .binary64) (by decide) (toModel x) _ (SSE.narrow_nan _)

end CertiLean.IEEE
