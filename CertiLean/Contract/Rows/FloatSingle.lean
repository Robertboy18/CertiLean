/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatOrder

/-!
# The conversion of a `float` to `double` is exact

C compares a `float` with a `double` literal after converting the `float` to `double`, which is
CompCert's `Float.of_single`, `Binary64.ofSingle`: on a finite single it rounds the unpacked value
to `binary64` and packs it. This module proves once that the conversion is exact, and states the
comparisons of a converted single with a `double` bound by the truncation of the single:

* `unpack_pack_normal`: for every `Format`, a normal finite float with a biased exponent strictly
  between `0` and its maximum unpacks to itself after packing;
* `round_of_le`: for every `Format`, rounding a finite float whose target exponent is at most its
  exponent only shifts its mantissa left;
* `exponent_lt_of_unpack`: the exponent of a finite float of `UnpackedFloat.unpack spec`, biased,
  is below `2 ^ spec.exponentBits`;
* `round_binary64`: the rounding to `binary64` of a canonical `binary32` float `m * 2 ^ e` shifts
  its mantissa to 53 bits, `m * 2 ^ k` at the exponent `e - k` for `k = 52 - m.log2`, with no loss;
* `model_ofSingle`: so the `double` of a finite non-NaN single has that unpacked value;
  `model_ofSingle_zero`, `model_ofSingle_infinity`: the `double` of a zero or an infinity is the
  zero or the infinity of the same sign;
* `scaled_shift`, `roundToInt_shift`: shifting the mantissa left by `k` and lowering the exponent
  by `k` keeps the value scaled by a format and the truncation, so those of the `double` of a
  single are those of the single;
* `model_nan32`, `model_ofSingle_nan`: a single in the NaN mask of `FloatFormat.isNaN` unpacks to a
  NaN, and so does its `double`;
* `lessEqual_zero_ofSingle`: `0. <= w` on the `double` of every single `w` is `0 ≤ w` on the
  unpacked value of `w`;
* `compare_ofSingle`, `less_ofSingle`, `less_bound_ofSingle`: the comparisons in `double`, in both
  orders, of every single with a finite `double` bound are the comparisons in `binary32` of the
  single with a canonical `binary32` float of the value of the bound, when there is one;
* `less_ofSingle_iff`: a positive single is below a canonical positive `double` bound of integral
  value `N` exactly when its truncation is below `N`;
* `neg_less_ofSingle_iff`: a canonical negative `double` bound of integral value `-N` is below a
  negative single exactly when the truncation of its magnitude is below `N`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.FloatSingle

open Float.Model Float.Model.UnpackedFloat
open CertiLean.CompCert.V318.Concrete
open CertiLean.Tactic.Header.FloatOrder

/-- The sign field of packed components is the sign. -/
theorem unpackSign_packComponents {spec : Format} {sign : Sign} {exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  simp only [unpackSign, packComponents, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show spec.mantissaBitsWithoutImplicit + spec.exponentBits + i -
      spec.mantissaBitsWithoutImplicit - spec.exponentBits = i by omega,
    BitVec.getLsbD_eq_getElem hi]

/-- The sign read back from its bit. -/
theorem ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

/-- A normal finite float of `spec`, with a mantissa of `spec.mantissaBits` bits and a biased
exponent strictly between `0` and `2 ^ spec.exponentBits - 1`, unpacks to itself after packing. -/
theorem unpack_pack_normal {spec : Format} {s : Sign} {m : Nat} {e : Int} {h : 0 < m}
    (lo : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m)
    (hi : m < 2 ^ (spec.mantissaBitsWithoutImplicit + 1))
    (biasLo : 0 < (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat)
    (biasHi : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 2 ≤
      2 ^ spec.exponentBits) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec (.finite s m e h)) = .finite s m e h := by
  have hlog : m.log2 = spec.mantissaBitsWithoutImplicit := (Nat.log2_eq_iff (by omega)).mpr ⟨lo, hi⟩
  simp only [UnpackedFloat.pack]
  rw [ite_eq_right (by omega), ite_eq_left (by simp [hlog, Format.mantissaBits]; omega)]
  generalize hB : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = B at *
  have hBe : (B : Int) = e + spec.exponentBias + spec.mantissaBitsWithoutImplicit := by omega
  have hBlt : B < 2 ^ spec.exponentBits := by omega
  have hP : 1 ≤ 2 ^ spec.exponentBits := Nat.two_pow_pos _
  have hneg : BitVec.ofNat spec.exponentBits B ≠ -1#_ := by
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBlt, BitVec.toNat_neg, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := 1) (by omega)] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hzero : BitVec.ofNat spec.exponentBits B ≠ 0#_ := by
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBlt, BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hmod :
      m % 2 ^ spec.mantissaBitsWithoutImplicit = m - 2 ^ spec.mantissaBitsWithoutImplicit := by
    rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hi; omega)]
  have hM : (1#1 ++ BitVec.ofNat spec.mantissaBitsWithoutImplicit m).toNat = m := by
    simp only [BitVec.toNat_append, BitVec.toNat_ofNat]
    rw [
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.shiftLeft_eq, hmod]
    simp only [Nat.pow_one, Nat.one_mod, Nat.one_mul]
    omega
  have hE : ((BitVec.ofNat spec.exponentBits B).toNat : Int) -
      (spec.exponentBias + spec.mantissaBitsWithoutImplicit) = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBlt]
    omega
  simp only [UnpackedFloat.unpack, unpackMantissa_packComponents, unpackExponent_packComponents,
    unpackSign_packComponents, ofBitVec_toBitVec, hneg, hzero, ite_false, hM, hE]

/-- The biased exponent of a finite float of `UnpackedFloat.unpack spec` is below
`2 ^ spec.exponentBits`. -/
theorem exponent_lt_of_unpack {spec : Format} {b : BitVec spec.numBits} {s : Sign} {m : Nat}
    {e : Int} {h : 0 < m} (hu : UnpackedFloat.unpack spec b = .finite s m e h) :
    e + spec.exponentBias + spec.mantissaBitsWithoutImplicit <
      ((2 ^ spec.exponentBits : Nat) : Int) := by
  have hE := (unpackExponent b).isLt
  unfold UnpackedFloat.unpack at hu
  simp only at hu
  split at hu
  · split at hu <;> cases hu
  · split at hu
    · rename_i h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.zero_mod] at h0'
      split at hu
      · cases hu
      · injection hu with hs hm he
        subst he
        have := Nat.one_lt_two_pow_iff.mpr (show spec.exponentBits ≠ 0 by have := spec.he; omega)
        omega
    · injection hu with hs hm he
      subst he
      omega

/-- Shifting a nonzero number left by `k` adds `k` to its binary logarithm. -/
theorem log2_shiftLeft {m : Nat} (h : m ≠ 0) (k : Nat) : (m <<< k).log2 = m.log2 + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.shiftLeft_succ, Nat.log2_two_mul (mt Nat.shiftLeft_eq_zero_iff.mp h), ih]
    omega

/-- A finite float already at its target exponent is rounded to itself. -/
theorem roundWithAccuracy_exact {spec : Format} {s : Sign} {m : Nat} {e : Int} (h : 0 < m)
    (ht : spec.targetExponent (totalExponent m e) = e) :
    roundWithAccuracy spec s m e .exact = .finite s m e h := by
  have h1 : shiftToTargetExponent spec m e .exact = (⟨m, false, false⟩, e) := by
    simp only [shiftToTargetExponent, shiftToExponent, ht, Int.sub_self, Int.toNat_zero,
      Int.natCast_zero, Int.add_zero]
    rfl
  simp only [roundWithAccuracy, h1,
    show ExtendedMantissa.roundedMantissa ⟨m, false, false⟩ = m from rfl,
    Nat.pos_iff_ne_zero.mp h, dite_false]

/-- When the target exponent of `spec` is at most the exponent `e`, rounding `m * 2 ^ e` to
`spec` shifts its mantissa left to the target exponent, with no loss. -/
theorem round_of_le {spec : Format} {s : Sign} {m : Nat} {e : Int} (h : 0 < m)
    (hT : spec.targetExponent (totalExponent m e) ≤ e) :
    round spec s m e = .finite s (m <<< (e - spec.targetExponent (totalExponent m e)).toNat)
      (spec.targetExponent (totalExponent m e)) (Nat.shiftLeft_pos_iff.mpr h) := by
  simp only [round, decreaseExponent]
  generalize hd : spec.targetExponent (totalExponent m e) = T at hT ⊢
  have hk : e - ((e - T).toNat : Int) = T := by omega
  have htot : totalExponent (m <<< (e - T).toNat) T = totalExponent m e := by
    simp only [totalExponent, log2_shiftLeft (Nat.pos_iff_ne_zero.mp h)]
    omega
  rw [hk]
  exact roundWithAccuracy_exact _ (by rw [htot, hd])

/-- Rounding a canonical `binary32` float `m * 2 ^ e` to `binary64` shifts its mantissa left by
`52 - m.log2`, to 53 bits, with no loss. -/
theorem round_binary64 {s : Sign} {m : Nat} {e : Int} (h : 0 < m) (hc : Canonical .binary32 m e) :
    round .binary64 s m e = .finite s (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat))
      (Nat.shiftLeft_pos_iff.mpr h) := by
  have hl : m.log2 < 24 := (Nat.log2_lt (by omega)).mpr hc.lt
  have he : (-149 : Int) ≤ e := hc.le
  have ht : Format.binary64.targetExponent (totalExponent m e) = e - (52 - m.log2 : Nat) := by
    simp only [Format.targetExponent, totalExponent,
      show Format.binary64.mantissaBits = 53 from rfl,
      show Format.binary64.minExponent = -1074 by decide]
    omega
  rw [round_of_le h (by omega)]
  simp only [ht, show (e - (e - ((52 - m.log2 : Nat) : Int))).toNat = 52 - m.log2 by omega]

/-- The `double` of a finite non-NaN `float` of unpacked value `m * 2 ^ e` has the unpacked value
`(m <<< (52 - m.log2)) * 2 ^ (e - (52 - m.log2))`: `Binary64.ofSingle` is exact. -/
theorem model_ofSingle {w : Word32.Word} (hn : FloatFormat.isNaN w = false) {s : Sign} {m : Nat}
    {e : Int} {h : 0 < m} (hu : (Binary32.model w).unpack = .finite s m e h) :
    (Binary64.model (Binary64.ofSingle w)).unpack =
      .finite s (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat)) (Nat.shiftLeft_pos_iff.mpr h) := by
  have hc : Canonical .binary32 m e := canonical_of_unpack hu
  have hx := exponent_lt_of_unpack hu
  have hl : m.log2 < 24 := (Nat.log2_lt (by omega)).mpr hc.lt
  have hlo : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have hhi : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have he : (-149 : Int) ≤ e := hc.le
  have hb32 : (Format.binary32.exponentBias : Int) = 127 := rfl
  have hm32 : Format.binary32.mantissaBitsWithoutImplicit = 23 := rfl
  have hp32 : ((2 ^ Format.binary32.exponentBits : Nat) : Int) = 256 := rfl
  have hp : 2 ^ (52 - m.log2) * 2 ^ m.log2 = 2 ^ 52 := by
    rw [← Nat.pow_add]; congr 1; omega
  have key : UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (.finite s (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat)) (Nat.shiftLeft_pos_iff.mpr h))) =
      .finite s (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat)) (Nat.shiftLeft_pos_iff.mpr h) := by
    apply unpack_pack_normal
    · show 2 ^ 52 ≤ m <<< (52 - m.log2)
      rw [Nat.shiftLeft_eq, ← hp, Nat.mul_comm (2 ^ (52 - m.log2))]
      exact Nat.mul_le_mul_right _ hlo
    · show m <<< (52 - m.log2) < 2 ^ 53
      rw [Nat.shiftLeft_eq, show 2 ^ 53 = 2 ^ (m.log2 + 1) * 2 ^ (52 - m.log2) by
        rw [← Nat.pow_add]; congr 1; omega]
      exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
    · show 0 < (e - ((52 - m.log2 : Nat) : Int) + 1023 + 52).toNat
      omega
    · show (e - ((52 - m.log2 : Nat) : Int) + 1023 + 52).toNat + 2 ≤ 2048
      omega
  simp only [Binary64.ofSingle, hn, Bool.false_eq_true, ite_false, hu, round_binary64 h hc]
  show UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 (UnpackedFloat.unpack .binary64
    (UnpackedFloat.pack .binary64
      (.finite s (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat))
        (Nat.shiftLeft_pos_iff.mpr h))))) = _
  rw [key, key]

/-- Shifting the mantissa left by `k` and lowering the exponent by `k` keeps the scaled value. -/
theorem scaled_shift {spec : Format} {m k : Nat} {e : Int} (he : spec.minExponent ≤ e - k) :
    scaled spec (m <<< k) (e - k) = scaled spec m e := by
  unfold scaled
  rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  omega

/-- Shifting the mantissa left by `k` and lowering the exponent by `k` keeps the truncation. -/
theorem roundToInt_shift {spec : Format} (s : Sign) {m k : Nat} {e : Int}
    (he : spec.minExponent ≤ e - k) :
    UnpackedFloat.roundToInt s (m <<< k) (e - k) = UnpackedFloat.roundToInt s m e := by
  rw [roundToInt_eq, roundToInt_eq, shift_div_eq he, shift_div_eq (spec := spec) (by omega),
    scaled_shift he]

/-- The exponent of the `double` of a canonical `binary32` float is at least the minimal exponent
of `binary64`. -/
theorem minExponent_le_ofSingle {m : Nat} {e : Int} (hc : Canonical .binary32 m e) :
    Format.binary64.minExponent ≤ e - (52 - m.log2 : Nat) := by
  have he : (-149 : Int) ≤ e := hc.le
  rw [show Format.binary64.minExponent = -1074 by decide]
  omega

/-- A positive finite non-NaN `float` `w`, converted to `double`, is below a positive `double`
bound `c` of integral value `N` exactly when the truncation of `w` is below `N`. -/
theorem less_ofSingle_iff {w : Word32.Word} (hn : FloatFormat.isNaN w = false) {m : Nat} {e : Int}
    {h : 0 < m} (hu : (Binary32.model w).unpack = .finite .positive m e h) {c : Binary64.Word}
    {mc : Nat} {ec : Int} {hc : 0 < mc}
    (hb : (Binary64.model c).unpack = .finite .positive mc ec hc) {N : Nat}
    (hN : scaled .binary64 mc ec = N * 2 ^ (-Format.binary64.minExponent).toNat) :
    FloatFormat.less (Binary64.ofSingle w) c = true ↔ UnpackedFloat.roundToInt .positive m e < N
        := by
  rw [← roundToInt_shift .positive (minExponent_le_ofSingle (canonical_of_unpack hu))]
  show (Binary64.model (Binary64.ofSingle w)).unpack.lt (Binary64.model c).unpack = true ↔ _
  rw [hb]
  exact lt_iff (canonical_of_unpack hb) hN (model_ofSingle hn hu)

/-- The negative `double` bound `c` of integral value `-N` is below a negative finite non-NaN
`float` `w` converted to `double` exactly when the truncation of the magnitude of `w` is below
`N`. -/
theorem neg_less_ofSingle_iff {w : Word32.Word} (hn : FloatFormat.isNaN w = false) {m : Nat}
    {e : Int} {h : 0 < m} (hu : (Binary32.model w).unpack = .finite .negative m e h)
    {c : Binary64.Word} {mc : Nat} {ec : Int} {hc : 0 < mc}
    (hb : (Binary64.model c).unpack = .finite .negative mc ec hc) {N : Nat}
    (hN : scaled .binary64 mc ec = N * 2 ^ (-Format.binary64.minExponent).toNat) :
    FloatFormat.less c (Binary64.ofSingle w) = true ↔ UnpackedFloat.roundToInt .positive m e < N
        := by
  rw [← roundToInt_shift .positive (minExponent_le_ofSingle (canonical_of_unpack hu))]
  show (Binary64.model c).unpack.lt (Binary64.model (Binary64.ofSingle w)).unpack = true ↔ _
  rw [hb]
  exact lt_neg_iff (canonical_of_unpack hb) hN (model_ofSingle hn hu)

/-- The `double` of a non-NaN `float` zero is the zero of the same sign. -/
theorem model_ofSingle_zero {w : Word32.Word} (hn : FloatFormat.isNaN w = false) {s : Sign}
    (hu : (Binary32.model w).unpack = .zero s) :
    (Binary64.model (Binary64.ofSingle w)).unpack = .zero s := by
  simp only [Binary64.ofSingle, hn, Bool.false_eq_true, ite_false, hu]
  cases s <;> rfl

/-- The `double` of a non-NaN `float` infinity is the infinity of the same sign. -/
theorem model_ofSingle_infinity {w : Word32.Word} (hn : FloatFormat.isNaN w = false) {s : Sign}
    (hu : (Binary32.model w).unpack = .infinity s) :
    (Binary64.model (Binary64.ofSingle w)).unpack = .infinity s := by
  simp only [Binary64.ofSingle, hn, Bool.false_eq_true, ite_false, hu]
  cases s <;> rfl

/-- A `double` with the exponent field all ones and the quiet bit set is a NaN. -/
theorem model_nan64 (a b : Binary64.Word) :
    (Binary64.model (a ||| Binary64.exponentMask ||| b ||| Binary64.quietMask)).unpack =
      .notANumber := by
  have hE : unpackExponent (spec := .binary64)
      (a ||| Binary64.exponentMask ||| b ||| Binary64.quietMask).toBitVec = -1#_ := by
    simp only [unpackExponent, UInt64.toBitVec_or, BitVec.extractLsb'_or]
    rw [show BitVec.extractLsb' Format.binary64.mantissaBitsWithoutImplicit
      Format.binary64.exponentBits Binary64.exponentMask.toBitVec = BitVec.allOnes _ by decide,
      BitVec.or_allOnes, BitVec.allOnes_or, BitVec.allOnes_or, BitVec.neg_one_eq_allOnes]
  have hM : unpackMantissa (spec := .binary64)
      (a ||| Binary64.exponentMask ||| b ||| Binary64.quietMask).toBitVec ≠ 0#_ := by
    simp only [unpackMantissa, UInt64.toBitVec_or, BitVec.extractLsb'_or]
    intro h
    exact absurd (BitVec.or_eq_zero_iff.mp h).2 (by decide)
  have hU : UnpackedFloat.unpack .binary64
      (a ||| Binary64.exponentMask ||| b ||| Binary64.quietMask).toBitVec = .notANumber := by
    unfold UnpackedFloat.unpack
    simp only [hE, hM, ite_true, ite_false]
  show UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
    (UnpackedFloat.unpack .binary64 _)) = _
  rw [hU]
  rfl

/-- The `double` of a `float` in the NaN mask is a NaN. -/
theorem model_ofSingle_nan {w : Word32.Word} (hn : FloatFormat.isNaN w = true) :
    (Binary64.model (Binary64.ofSingle w)).unpack = .notANumber := by
  simp only [Binary64.ofSingle, hn, ite_true]
  exact model_nan64 _ _

/-- A `float` in the NaN mask unpacks to a NaN. -/
theorem model_nan32 {w : Word32.Word} (hn : FloatFormat.isNaN w = true) :
    (Binary32.model w).unpack = .notANumber := by
  obtain ⟨hE, hF⟩ := of_decide_eq_true hn
  have hE' : unpackExponent (spec := .binary32) w.toBitVec = -1#_ := by
    have := congrArg (fun x : UInt32 => BitVec.extractLsb' 23 8 x.toBitVec) hE
    simp only [UInt32.toBitVec_and, BitVec.extractLsb'_and] at this
    rw [show BitVec.extractLsb' 23 8 (FloatFormat.exponentMask : Word32.Word).toBitVec =
        BitVec.allOnes 8 by decide,
      BitVec.and_allOnes] at this
    rw [BitVec.neg_one_eq_allOnes]
    exact this
  have hM : unpackMantissa (spec := .binary32) w.toBitVec ≠ 0#_ := by
    intro h0
    apply hF
    have h1 := congrArg BitVec.toNat h0
    simp only [unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      BitVec.toNat_ofNat, Nat.zero_mod] at h1
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toBitVec_and, BitVec.toNat_and,
      show (FloatFormat.fractionMask : Word32.Word).toBitVec.toNat = 2 ^ 23 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h1
  have hU : UnpackedFloat.unpack .binary32 w.toBitVec = .notANumber := by
    unfold UnpackedFloat.unpack
    simp only [hE', hM, ite_true, ite_false]
  show UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
    (UnpackedFloat.unpack .binary32 _)) = _
  rw [hU]
  rfl

/-- Every function `g` of an unpacked value that keeps its value when a finite mantissa is shifted
left by `k` and the exponent lowered by `k` (down to the minimal exponent of `binary64`) takes the
same value on the `double` of every `float` `w` as on `w`. -/
theorem map_ofSingle {α : Sort _} (g : UnpackedFloat → α)
    (hg : ∀ (s : Sign) (m k : Nat) (e : Int) (h : 0 < m), Format.binary64.minExponent ≤ e - k →
      g (.finite s (m <<< k) (e - k) (Nat.shiftLeft_pos_iff.mpr h)) = g (.finite s m e h))
    (w : Word32.Word) :
    g (Binary64.model (Binary64.ofSingle w)).unpack = g (Binary32.model w).unpack := by
  cases hn : FloatFormat.isNaN w
  · cases hu : (Binary32.model w).unpack with
    | finite s m e h =>
      rw [model_ofSingle hn hu]
      exact hg s m _ e h (minExponent_le_ofSingle (canonical_of_unpack hu))
    | zero s => rw [model_ofSingle_zero hn hu]
    | infinity s => rw [model_ofSingle_infinity hn hu]
    | notANumber =>
      have h : Binary64.ofSingle w = (Float.Model.pack .notANumber).toBits := by
        simp only [Binary64.ofSingle, hn, Bool.false_eq_true, ite_false, hu]
      rw [h]
      rfl
  · rw [model_ofSingle_nan hn, model_nan32 hn]

/-- `0. <= w` on a `float` `w` converted to `double` is `0 ≤ w` on the unpacked value of `w`. -/
theorem lessEqual_zero_ofSingle (w : Word32.Word) :
    FloatFormat.lessEqual 0 (Binary64.ofSingle w) =
      (UnpackedFloat.zero .positive).le (Binary32.model w).unpack :=
  map_ofSingle (UnpackedFloat.zero .positive).le (fun s _ _ _ _ _ => by cases s <;> rfl) w

/-- The truncation of the `double` of every `float` `w`, clamped to `[L, U]`, is that of `w`. -/
theorem toInt_ofSingle (L U : Int) (w : Word32.Word) :
    (Binary64.model (Binary64.ofSingle w)).unpack.toInt L U =
      (Binary32.model w).unpack.toInt L U :=
  map_ofSingle (·.toInt L U) (fun s _ _ _ _ he => roundToInt_shift (spec := .binary64) s he) w

/-- The range check `[L, U]` of the truncation of the `double` of every `float` `w` is that of
`w`. -/
theorem floatToIntInRange_ofSingle (L U : Int) (w : Word32.Word) :
    floatToIntInRange L U (Binary64.model (Binary64.ofSingle w)).unpack =
      floatToIntInRange L U (Binary32.model w).unpack :=
  map_ofSingle (floatToIntInRange L U) (fun s _ _ _ _ he => by
    simp only [floatToIntInRange, roundToInt_shift (spec := .binary64) s he]) w

/-- `a != a` on the `double` of every `float` `w` is `w != w`: both hold exactly on a NaN. -/
theorem notEqual_ofSingle (w : Word32.Word) :
    FloatFormat.notEqual (Binary64.ofSingle w) (Binary64.ofSingle w) = FloatFormat.notEqual w w :=
  map_ofSingle (fun u => !u.beq u) (fun _ _ _ _ _ _ => by
    rw [(beq_self_iff _).mpr (by simp), (beq_self_iff _).mpr (by simp)]) w

/-- Multiplying both sides by `2 ^ k` keeps a comparison of numbers. -/
theorem compare_mul_two_pow (a b k : Nat) : compare (a * 2 ^ k) (b * 2 ^ k) = compare a b := by
  have hp := Nat.two_pow_pos k
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]
  · rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]

/-- The value scaled by `binary64` of a float of exponent at least the minimal exponent of
`binary32` is its value scaled by `binary32` times two to the difference of the minimal
exponents. -/
theorem scaled_binary64 {m : Nat} {e : Int} (he : Format.binary32.minExponent ≤ e) :
    scaled .binary64 m e = scaled .binary32 m e *
      2 ^ (Format.binary32.minExponent - Format.binary64.minExponent).toNat := by
  have h32 : Format.binary32.minExponent = -149 := by decide
  have h64 : Format.binary64.minExponent = -1074 := by decide
  unfold scaled
  rw [Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  omega

/-- The IEEE comparisons, in both orders, of a `float` `w` converted to `double` with a finite
`double` bound `c` are those of `w` with a canonical `binary32` float of the value of `c`. -/
theorem compare_ofSingle (w : Word32.Word) {c : Binary64.Word} {sc : Sign} {mc : Nat} {ec : Int}
    {hc : 0 < mc} (hb : (Binary64.model c).unpack = .finite sc mc ec hc) {m' : Nat} {e' : Int}
    {h' : 0 < m'} (hcan : Canonical .binary32 m' e')
    (hv : scaled .binary64 mc ec = scaled .binary64 m' e') :
    (Binary64.model (Binary64.ofSingle w)).unpack.compare (Binary64.model c).unpack =
        (Binary32.model w).unpack.compare (.finite sc m' e' h') ∧
      (Binary64.model c).unpack.compare (Binary64.model (Binary64.ofSingle w)).unpack =
        (UnpackedFloat.finite sc m' e' h').compare (Binary32.model w).unpack := by
  rw [hb]
  cases hn : FloatFormat.isNaN w
  · cases hu : (Binary32.model w).unpack with
    | finite s m e h =>
      have hx := canonical_of_unpack hu
      have hw := model_ofSingle hn hu
      have hx64 := canonical_of_unpack hw
      have hc64 := canonical_of_unpack hb
      have E1 : scaled .binary64 (m <<< (52 - m.log2)) (e - (52 - m.log2 : Nat)) =
          scaled .binary32 m e *
            2 ^ (Format.binary32.minExponent - Format.binary64.minExponent).toNat := by
        rw [scaled_shift (minExponent_le_ofSingle hx), scaled_binary64 hx.le]
      have E2 : scaled .binary64 mc ec = scaled .binary32 m' e' *
          2 ^ (Format.binary32.minExponent - Format.binary64.minExponent).toNat := by
        rw [hv, scaled_binary64 hcan.le]
      rw [hw]
      cases s <;> cases sc <;> simp only [UnpackedFloat.compare] <;>
        first
        | exact ⟨trivial, trivial⟩
        | exact ⟨rfl, rfl⟩
        | rw [compare_scaled hx64 hc64, compare_scaled hc64 hx64, compare_scaled hx hcan,
            compare_scaled hcan hx, E1, E2, compare_mul_two_pow, compare_mul_two_pow]
          exact ⟨rfl, rfl⟩
    | zero s => rw [model_ofSingle_zero hn hu]; cases s <;> cases sc <;> exact ⟨rfl, rfl⟩
    | infinity s => rw [model_ofSingle_infinity hn hu]; cases s <;> cases sc <;> exact ⟨rfl, rfl⟩
    | notANumber =>
      have h : Binary64.ofSingle w = (Float.Model.pack .notANumber).toBits := by
        simp only [Binary64.ofSingle, hn, Bool.false_eq_true, ite_false, hu]
      rw [h]
      cases sc <;> exact ⟨rfl, rfl⟩
  · rw [model_ofSingle_nan hn, model_nan32 hn]
    cases sc <;> exact ⟨rfl, rfl⟩

/-- `w < c` on a `float` `w` converted to `double` and a finite `double` bound `c` is `w < c'` in
`binary32`, for a canonical `binary32` float `c'` of the value of `c`. -/
theorem less_ofSingle (w : Word32.Word) {c : Binary64.Word} {sc : Sign} {mc : Nat} {ec : Int}
    {hc : 0 < mc} (hb : (Binary64.model c).unpack = .finite sc mc ec hc) {m' : Nat} {e' : Int}
    {h' : 0 < m'} (hcan : Canonical .binary32 m' e')
    (hv : scaled .binary64 mc ec = scaled .binary64 m' e') :
    FloatFormat.less (Binary64.ofSingle w) c =
      (Binary32.model w).unpack.lt (.finite sc m' e' h') := by
  show ((Binary64.model (Binary64.ofSingle w)).unpack.compare (Binary64.model c).unpack ==
    some Ordering.lt) = _
  rw [(compare_ofSingle (h' := h') w hb hcan hv).1]
  rfl

/-- `c < w` on a finite `double` bound `c` and a `float` `w` converted to `double` is `c' < w` in
`binary32`, for a canonical `binary32` float `c'` of the value of `c`. -/
theorem less_bound_ofSingle (w : Word32.Word) {c : Binary64.Word} {sc : Sign} {mc : Nat}
    {ec : Int} {hc : 0 < mc} (hb : (Binary64.model c).unpack = .finite sc mc ec hc) {m' : Nat}
    {e' : Int} {h' : 0 < m'} (hcan : Canonical .binary32 m' e')
    (hv : scaled .binary64 mc ec = scaled .binary64 m' e') :
    FloatFormat.less c (Binary64.ofSingle w) =
      (UnpackedFloat.finite sc m' e' h').lt (Binary32.model w).unpack := by
  show ((Binary64.model c).unpack.compare (Binary64.model (Binary64.ofSingle w)).unpack ==
    some Ordering.lt) = _
  rw [(compare_ofSingle (h' := h') w hb hcan hv).2]
  rfl

end CertiLean.Tactic.Header.FloatSingle
