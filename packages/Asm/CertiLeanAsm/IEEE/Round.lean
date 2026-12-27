/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.IEEE.Widen

/-!
# IEEE floating point: rounding to nearest, ties to even, in Flocq and in Lean's model

Flocq's rounding (as ported in CompCert4Lean) and the rounding of Lean's core float model
`Float.Model.UnpackedFloat` are the same function, shown by a discrete argument on mantissas,
exponents and the round and sticky bits, with no real numbers.

* `round_sf`: Flocq's `binary_round` to nearest, ties to even, of a positive mantissa `m` at
  exponent `e` is `UnpackedFloat.round` at a format with `prec = mantissaBits` and
  `emax = 2 ^ (exponentBits - 1)`, followed by `fit` (overflow to infinity, which `pack` also
  does, `pack_fit`).
* `normalize_sf`: the same for Flocq's `binary_normalize` of any integer mantissa against
  `UnpackedFloat.normalize`.
* `Codec`, `encode_sf`, `encode_normalize`, `encode_ofInt`: for an encoding and decoding of a
  format, the encoding of Flocq's `binary_normalize` (and of `BofZ z`, for every integer `z`) is
  Lean's packing of `normalize` (of `ofInt z`); `codec64` and `codec32` are CompCert4Lean's codecs.
* `cond_apply`, `normalize_apply`: Flocq's signed mantissa `cond_Zopp` is `Sign.apply`, and Lean's
  `normalize` of `s.apply m`, for `m > 0`, is `round`.
* `intToFloat`, `intToSingle`, `longToFloat`, `longToSingle`, `toSingle`, `ofSingle`: our
  conversions of 32-bit and 64-bit words to doubles and singles, of doubles to singles and of
  singles to doubles are CompCert4Lean's, at every word and every bit pattern.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat (unpack pack Sign ExtendedMantissa)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive posOfNat posToNat intOfZ zOfInt
  intOfZ_zOfInt zOfInt_intOfZ posToNat_posOfNat intOfZ_injective posToNat_positive)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt
open CompCert4Lean.Flocq.IEEE754
open CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat (shr_record shr_1 shr iter_pos
  loc_of_shr_record shr_record_of_loc Zdigits2 digits2_pos fexp shr_fexp shl_align)

local notation "RZ" => CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z

section Shift

private theorem zpos (p : positive) : zOfInt (posToNat p) = .Zpos p := zOfInt_intOfZ (.Zpos p)

private theorem zpos' {n : Nat} (h : 0 < n) : zOfInt n = .Zpos (posOfNat n) := by
  rw [← zpos, posToNat_posOfNat h]

private theorem digits (p : positive) :
    posToNat (digits2_pos p) =
      (posToNat p).log2 + 1 :=
  (private% CompCert4Lean.Lib.Floats.quiet_nan_digits2_pos_nat) p

/-- Flocq's shift record of an extended mantissa of Lean's model. -/
private def toShr (em : ExtendedMantissa) : shr_record :=
  ⟨zOfInt em.mantissa, em.roundBit, em.stickyBit⟩

private theorem shr1 (em : ExtendedMantissa) : shr_1 (toShr em) = toShr em.shiftRightOne := by
  obtain ⟨m, r, s⟩ := em
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · show shr_1 ⟨zOfInt ((0 : Nat) : Int), r, s⟩ = ⟨zOfInt ((0 / 2 : Nat) : Int), 0 % 2 != 0, r || s⟩
    rw [Nat.zero_div, Nat.zero_mod]
    rfl
  · obtain ⟨p, rfl⟩ : ∃ p, posToNat p = m := ⟨posOfNat m, posToNat_posOfNat hm⟩
    simp only [toShr, ExtendedMantissa.shiftRightOne, zpos]
    cases p with
    | xH => rfl
    | xO q =>
      have h1 : 2 * posToNat q / 2 = posToNat q := by omega
      have h2 : (2 * posToNat q % 2 != 0) = false := by simp
      show shr_1 ⟨.Zpos (.xO q), r, s⟩ =
        ⟨zOfInt ((2 * posToNat q / 2 : Nat) : Int), 2 * posToNat q % 2 != 0, r || s⟩
      rw [h1, h2, zpos]
      rfl
    | xI q =>
      have h1 : (2 * posToNat q + 1) / 2 = posToNat q := by omega
      have h2 : ((2 * posToNat q + 1) % 2 != 0) = true := by simp
      show shr_1 ⟨.Zpos (.xI q), r, s⟩ =
        ⟨zOfInt (((2 * posToNat q + 1) / 2 : Nat) : Int), (2 * posToNat q + 1) % 2 != 0, r || s⟩
      rw [h1, h2, zpos]
      rfl

private theorem rep_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f (a + b) x = Nat.repeat f a (Nat.repeat f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.add_right_comm]; exact congrArg f ih

private theorem iter_rep {α : Type} (f : α → α) (p : positive) (x : α) :
    iter_pos f p x = Nat.repeat f (posToNat p) x := by
  induction p generalizing x with
  | xH => rfl
  | xO q ih =>
    show iter_pos f q (iter_pos f q x) = Nat.repeat f (2 * posToNat q) x
    rw [ih, ih, Nat.two_mul, rep_add]
  | xI q ih =>
    show iter_pos f q (iter_pos f q (f x)) = Nat.repeat f (2 * posToNat q + 1) x
    rw [ih, ih, Nat.two_mul, rep_add f (posToNat q + posToNat q) 1, rep_add]
    rfl

private theorem rep_shr (em : ExtendedMantissa) (k : Nat) :
    Nat.repeat shr_1 k (toShr em) = toShr (em >>> k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show shr_1 (Nat.repeat shr_1 k (toShr em)) = toShr (ExtendedMantissa.shiftRightOne (em >>> k))
    rw [ih, shr1]

private theorem shr_eq (em : ExtendedMantissa) (e d : Int) :
    shr (toShr em) (zOfInt e) (zOfInt d) = (toShr (em >>> d.toNat), zOfInt (e + d.toNat)) := by
  rcases d with (_ | j) | j
  · show (toShr em, zOfInt e) = (toShr (em >>> 0), zOfInt (e + ((0 : Nat) : Int)))
    rw [Int.natCast_zero, Int.add_zero]
    rfl
  · show (iter_pos shr_1 (posOfNat (j + 1)) (toShr em), Z.add (zOfInt e) (zOfInt (j + 1 : Nat))) =
      (toShr (em >>> (j + 1)), zOfInt (e + ((j + 1 : Nat) : Int)))
    rw [iter_rep, posToNat_posOfNat (Nat.succ_pos j), rep_shr, Words.zOfInt_add]
  · show (toShr em, zOfInt e) = (toShr (em >>> 0), zOfInt (e + ((0 : Nat) : Int)))
    rw [Int.natCast_zero, Int.add_zero]
    rfl

private theorem choice (sx : Bool) (em : ExtendedMantissa) :
    BinarySingleNaN.choice_mode .mode_NE sx (BinarySingleNaN.shr_m (toShr em))
        (BinarySingleNaN.loc_of_shr_record (toShr em)) = zOfInt em.roundedMantissa := by
  obtain ⟨m, r, s⟩ := em
  have hinc : Z.add (zOfInt m) (.Zpos .xH) = zOfInt ((m + 1 : Nat) : Int) := by
    rw [show (.Zpos .xH : RZ) = zOfInt 1 from rfl, Words.zOfInt_add]
    rfl
  cases r <;> cases s
  · rfl
  · rfl
  · show (if (!decide (Int.natAbs (intOfZ (zOfInt m)) % 2 = 0)) then Z.add (zOfInt m) (.Zpos .xH)
      else zOfInt m) = zOfInt ((m + m % 2 : Nat) : Int)
    rw [hinc, intOfZ_zOfInt, Int.natAbs_natCast]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  · exact hinc

end Shift

section Round

variable {spec : Format} {prec emax : RZ}

/-- A float of Lean's model as Flocq rounds it at a format: a finite float whose exponent is above
`2 ^ (exponentBits - 1) - mantissaBits` becomes the infinity of its sign; every other float is
kept. -/
def fit (spec : Format) : UnpackedFloat → UnpackedFloat
  | .finite s m e h =>
    if e ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int) then .finite s m e h
    else .infinity s
  | u => u

private theorem fexp_eq (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (x : RZ) :
    intOfZ (fexp prec emax x) = spec.targetExponent (intOfZ x) := by
  have h3 : intOfZ (.Zpos (.xI .xH) : RZ) = 3 := rfl
  show intOfZ (Z.max (Z.sub x prec) (Z.sub (Z.sub (.Zpos (.xI .xH)) emax) prec)) =
    max (intOfZ x - spec.mantissaBits) (3 - 2 ^ (spec.exponentBits - 1) - spec.mantissaBits)
  unfold Z.max
  split <;> rename_i h <;> simp only [Z.sub, intOfZ_zOfInt, h3, hp, he] at h ⊢ <;> omega

private theorem total (p : positive) (e : Int) :
    intOfZ (Z.add (.Zpos (digits2_pos p)) (zOfInt e)) = totalExponent (posToNat p) e := by
  rw [← zpos, Words.zOfInt_add, intOfZ_zOfInt, digits]
  unfold totalExponent
  omega

private theorem target (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (m : Nat) (hm : 0 < m) (e : Int) :
    fexp prec emax (Z.add (.Zpos (digits2_pos (posOfNat m))) (zOfInt e)) =
      zOfInt (spec.targetExponent (totalExponent m e)) := by
  apply intOfZ_injective
  rw [fexp_eq hp he, intOfZ_zOfInt, total, posToNat_posOfNat hm]

private theorem shr_fexp_eq (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (n : Nat) (hn : 0 < n) (e : Int) :
    BinarySingleNaN.shr_fexp (prec := prec) (emax := emax) (zOfInt n) (zOfInt e) .loc_Exact =
      (toShr (UnpackedFloat.shiftToTargetExponent spec n e .exact).1,
        zOfInt (UnpackedFloat.shiftToTargetExponent spec n e .exact).2) := by
  show shr (shr_record_of_loc (zOfInt n) .loc_Exact) (zOfInt e)
    (Z.sub (fexp prec emax (Z.add (Zdigits2 (zOfInt n)) (zOfInt e))) (zOfInt e)) = _
  have h2 : Zdigits2 (zOfInt n) = .Zpos (digits2_pos (posOfNat n)) := by rw [zpos' hn]; rfl
  rw [h2, target hp he n hn, Words.zOfInt_sub]
  exact shr_eq ⟨n, false, false⟩ e _

/-- The second shift of both rounders: Flocq's mantissa is Lean's, and so is the exponent when
the mantissa is not zero. -/
private theorem second (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (n : Nat) (e : Int) :
    BinarySingleNaN.shr_m
        (BinarySingleNaN.shr_fexp (prec := prec) (emax := emax) (zOfInt n) (zOfInt e)
          .loc_Exact).1 =
      zOfInt (UnpackedFloat.shiftToTargetExponent spec n e .exact).1.mantissa ∧
    (0 < (UnpackedFloat.shiftToTargetExponent spec n e .exact).1.mantissa →
      (BinarySingleNaN.shr_fexp (prec := prec) (emax := emax) (zOfInt n) (zOfInt e) .loc_Exact).2 =
        zOfInt (UnpackedFloat.shiftToTargetExponent spec n e .exact).2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (UnpackedFloat.shiftToTargetExponent spec 0 e .exact).1.mantissa = 0 := by
      show ((⟨0, false, false⟩ : ExtendedMantissa) >>> (_ : Nat)).mantissa = 0
      rw [(private% CertiLean.IEEE.shift_mantissa), Nat.zero_div]
    refine ⟨?_, fun h => absurd h (by omega)⟩
    rw [h0]
    show (shr (toShr ⟨0, false, false⟩) (zOfInt e)
      (Z.sub (fexp prec emax (Z.add (Zdigits2 .Z0) (zOfInt e))) (zOfInt e))).1.shr_m = _
    rw [← zOfInt_intOfZ (Z.sub _ _), shr_eq]
    show zOfInt (((⟨0, false, false⟩ : ExtendedMantissa) >>> (_ : Nat)).mantissa : Int) = _
    rw [(private% CertiLean.IEEE.shift_mantissa), Nat.zero_div]
  · rw [shr_fexp_eq hp he n hn]
    exact ⟨rfl, fun _ => rfl⟩

private theorem shl_eq (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (m : Nat) (hm : 0 < m) (e : Int) :
    BinarySingleNaN.shl_align_fexp (prec := prec) (emax := emax) (posOfNat m) (zOfInt e) =
      (posOfNat (UnpackedFloat.decreaseExponent m e (spec.targetExponent (totalExponent m e))).1,
        zOfInt
          (UnpackedFloat.decreaseExponent m e (spec.targetExponent (totalExponent m e))).2) := by
  show shl_align (posOfNat m) (zOfInt e)
    (fexp prec emax (Z.add (.Zpos (digits2_pos (posOfNat m))) (zOfInt e))) = _
  rw [target hp he m hm]
  generalize spec.targetExponent (totalExponent m e) = T
  show (match Z.sub (zOfInt T) (zOfInt e) with
    | .Zneg d => (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.Zpower.shift_pos d (posOfNat m),
        zOfInt T)
    | _ => (posOfNat m, zOfInt e)) =
      (posOfNat (m <<< (e - T).toNat), zOfInt (e - ((e - T).toNat : Int)))
  rw [Words.zOfInt_sub]
  by_cases hle : e ≤ T
  · obtain ⟨n, hn⟩ : ∃ n : Nat, T - e = n := ⟨(T - e).toNat, by omega⟩
    rw [hn, show (e - T).toNat = 0 by omega, Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one,
      Int.natCast_zero, Int.sub_zero]
    cases n <;> rfl
  · obtain ⟨j, hj⟩ : ∃ j : Nat, T - e = Int.negSucc j :=
      ⟨(e - T - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
    rw [hj, show (e - T).toNat = j + 1 by omega, Nat.shiftLeft_eq]
    show (posOfNat (posToNat (posOfNat m) * 2 ^ posToNat (posOfNat (j + 1))), zOfInt T) = _
    rw [posToNat_posOfNat hm, posToNat_posOfNat (Nat.succ_pos j),
      show e - ((j + 1 : Nat) : Int) = T by omega]

/-- Fitting changes nothing in the packed form: a finite float with exponent above
`2 ^ (exponentBits - 1) - mantissaBits` already packs to the infinity of its sign. -/
theorem pack_fit (u : UnpackedFloat) : pack spec (fit spec u) = pack spec u := by
  cases u with
  | finite s m e h =>
    show pack spec (if e ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int) then
      .finite s m e h else .infinity s) = _
    by_cases hgt : e ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int)
    · simp only [hgt, ↓reduceIte]
    · simp only [hgt, ↓reduceIte]
      have h2 : 2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
        rw [← Nat.pow_succ']; congr 1; have := spec.he; omega
      have h1 : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
      have hc : ((2 ^ (spec.exponentBits - 1) : Nat) : Int) =
          (2 : Int) ^ (spec.exponentBits - 1) := by
        rw [Int.natCast_pow]; rfl
      have hcond : 2 ^ spec.exponentBits ≤
          (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1 := by
        simp only [Format.exponentBias, Format.mantissaBits] at hgt ⊢
        omega
      show UnpackedFloat.packedInfinity spec s = _
      unfold pack
      simp only [hcond, ↓reduceIte]
  | _ => rfl

private theorem round_aux (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (s : Sign) (m : Nat) (hm : 0 < m) (e : Int) :
    BinarySingleNaN.binary_round_aux (prec := prec) (emax := emax) .mode_NE (s == .negative)
        (zOfInt m) (zOfInt e) .loc_Exact =
      toSF (fit spec (UnpackedFloat.roundWithAccuracy spec s m e .exact)) := by
  unfold BinarySingleNaN.binary_round_aux UnpackedFloat.roundWithAccuracy
  rw [shr_fexp_eq hp he m hm e]
  generalize UnpackedFloat.shiftToTargetExponent spec m e .exact = q
  obtain ⟨em, e1⟩ := q
  dsimp only
  rw [choice]
  obtain ⟨h1, h2⟩ := second hp he em.roundedMantissa e1
  generalize BinarySingleNaN.shr_fexp (prec := prec) (emax := emax) (zOfInt em.roundedMantissa)
    (zOfInt e1) .loc_Exact = r at h1 h2 ⊢
  generalize UnpackedFloat.shiftToTargetExponent spec em.roundedMantissa e1 .exact = q at h1 h2 ⊢
  obtain ⟨⟨mr, rr, sr⟩, er⟩ := r
  obtain ⟨em2, e2⟩ := q
  dsimp only at h1 h2 ⊢
  subst h1
  rcases Nat.eq_zero_or_pos em2.mantissa with h0 | h0
  · simp only [h0, ↓reduceDIte]
    rfl
  · simp only [Nat.pos_iff_ne_zero.mp h0, ↓reduceDIte]
    rw [h2 h0, zpos' h0]
    show BinarySingleNaN.binary_fit_aux (prec := prec) (emax := emax) .mode_NE (s == .negative)
      (posOfNat em2.mantissa) (zOfInt e2) = _
    have hle : Z.leb (zOfInt e2) (Z.sub emax prec) =
        decide (e2 ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int)) := by
      show (if intOfZ (zOfInt e2) ≤ intOfZ (zOfInt (intOfZ emax - intOfZ prec)) then true
        else false) = _
      rw [intOfZ_zOfInt, intOfZ_zOfInt, hp, he]
      by_cases h : e2 ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int) <;> simp [h]
    unfold BinarySingleNaN.binary_fit_aux fit
    show (if Z.leb (zOfInt e2) (Z.sub emax prec) = true then _ else _) = _
    rw [hle]
    by_cases h : e2 ≤ 2 ^ (spec.exponentBits - 1) - (spec.mantissaBits : Int)
    · simp only [h, decide_true, ↓reduceIte]
      rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Flocq's `binary_round` at precision `prec` and maximal exponent `emax`, to nearest with ties
to even, of the mantissa `m` at exponent `e` with sign `s`, as a specification float, is Lean's
`UnpackedFloat.round spec s m e` followed by `fit`, for every format `spec` with
`prec = mantissaBits` and `emax = 2 ^ (exponentBits - 1)`, every `m > 0` and every `e`. -/
theorem round_sf (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (s : Sign) (m : Nat) (hm : 0 < m) (e : Int) :
    BinarySingleNaN.binary_round (prec := prec) (emax := emax) .mode_NE (s == .negative)
        (posOfNat m) (zOfInt e) =
      toSF (fit spec (UnpackedFloat.round spec s m e)) := by
  unfold BinarySingleNaN.binary_round UnpackedFloat.round
  rw [shl_eq hp he m hm e]
  dsimp only
  generalize hd : UnpackedFloat.decreaseExponent m e (spec.targetExponent (totalExponent m e)) = d
  obtain ⟨m1, e1⟩ := d
  dsimp only
  have hm1 : 0 < m1 := by
    have h := congrArg Prod.fst hd
    simp only [UnpackedFloat.decreaseExponent] at h
    rw [← h, Nat.shiftLeft_eq]
    exact Nat.mul_pos hm (Nat.two_pow_pos _)
  rw [show (BinarySingleNaN.Zpos (posOfNat m1)) = zOfInt m1 from (zpos' hm1).symm,
    round_aux hp he s m1 hm1 e1]

end Round

section Normalize

variable {spec : Format} {prec emax : RZ}

private theorem b2sf_sf2b (x : BinarySingleNaN.spec_float) :
    BinarySingleNaN.B2SF (BinarySingleNaN.SF2B (prec := prec) (emax := emax) x) = x := by
  cases x <;> rfl

/-- Flocq's `binary_normalize` at precision `prec` and maximal exponent `emax`, to nearest with
ties to even, of the integer mantissa `z` at exponent `e` with zero sign `zs`, as a specification
float, is Lean's `UnpackedFloat.normalize spec z e zs` followed by `fit`, for every format `spec`
with `prec = mantissaBits` and `emax = 2 ^ (exponentBits - 1)` (and Flocq's premises
`0 < prec < emax`), every integer `z` and every exponent `e`. -/
theorem normalize_sf [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] (hp : intOfZ prec = spec.mantissaBits)
    (he : intOfZ emax = 2 ^ (spec.exponentBits - 1)) (z e : Int) (zs : Sign) :
    BinarySingleNaN.B2SF (BinarySingleNaN.binary_normalize (prec := prec) (emax := emax) .mode_NE
        (zOfInt z) (zOfInt e) (zs == .negative)) =
      toSF (fit spec (UnpackedFloat.normalize spec z e zs)) := by
  unfold UnpackedFloat.normalize
  rcases z with (_ | n) | n
  · rw [(Int.compare_eq_eq (a := Int.ofNat 0) (b := 0)).mpr rfl]
    rfl
  · rw [(Int.compare_eq_gt (a := Int.ofNat (n + 1)) (b := 0)).mpr
      (Int.ofNat_lt.mpr (Nat.succ_pos n))]
    show BinarySingleNaN.B2SF (BinarySingleNaN.SF2B (BinarySingleNaN.binary_round (prec := prec)
      (emax := emax) .mode_NE false (posOfNat (n + 1)) (zOfInt e))) = _
    rw [b2sf_sf2b]
    exact round_sf hp he .positive (n + 1) (Nat.succ_pos n) e
  · rw [Int.compare_eq_lt.mpr (Int.negSucc_lt_zero n)]
    show BinarySingleNaN.B2SF (BinarySingleNaN.SF2B (BinarySingleNaN.binary_round (prec := prec)
      (emax := emax) .mode_NE true (posOfNat (n + 1)) (zOfInt e))) = _
    rw [b2sf_sf2b]
    exact round_sf hp he .negative (n + 1) (Nat.succ_pos n) e

end Normalize

section Codec

variable {spec : Format} {prec emax : RZ}

/-- A codec of a format of Lean's model: Flocq's binary floats at precision `prec` and maximal
exponent `emax` with an encoding `enc` to bit patterns of the format and a decoding `dec` from
them, where `prec = mantissaBits`, `emax = 2 ^ (exponentBits - 1)`, `dec` inverts `enc` on valid
floats, and the specification float of the decoding of a pattern `b` is that of `unpack b`. -/
structure Codec (spec : Format) (prec emax : RZ)
    (enc : Binary.binary_float prec emax → BitVec spec.numBits)
    (dec : BitVec spec.numBits → Binary.binary_float prec emax) : Prop where
  prec_eq : intOfZ prec = spec.mantissaBits
  emax_eq : intOfZ emax = 2 ^ (spec.exponentBits - 1)
  dec_enc : ∀ x, Binary.BinaryFloatCertificate x → dec (enc x) = x
  sf_dec : ∀ b, BinarySingleNaN.B2SF (Binary.B2BSN (dec b)) = toSF (unpack spec b)

variable {enc : Binary.binary_float prec emax → BitVec spec.numBits}
  {dec : BitVec spec.numBits → Binary.binary_float prec emax}

/-- For a codec `enc`, `dec` of a format `spec`, the encoding of a binary float `x` satisfying
Flocq's validity certificate, whose specification float is that of an unpacked float `u` other
than the NaN, is Lean's `pack spec u`. -/
theorem encode_sf (hc : Codec spec prec emax enc dec) {x : Binary.binary_float prec emax}
    (hx : Binary.BinaryFloatCertificate x) {u : UnpackedFloat} (hu : u.isNaN = false)
    (h : BinarySingleNaN.B2SF (Binary.B2BSN x) = toSF u) : enc x = pack spec u := by
  have hsf : toSF u = toSF (unpack spec (enc x)) := by rw [← hc.sf_dec, hc.dec_enc x hx, h]
  have hy : unpack spec (enc x) = u := toSF_inj hu hsf.symm
  rw [← hy, pack_unpack (by rw [hy]; exact hu)]

private theorem b2bsn (y : BinarySingleNaN.binary_float prec emax)
    (h : BinarySingleNaN.is_nan y = false) : Binary.B2BSN (Binary.BSN2B' y h) = y := by
  cases y with
  | B754_nan => simp [BinarySingleNaN.is_nan] at h
  | _ => rfl

private theorem nan_of_sf {y : BinarySingleNaN.binary_float prec emax} {u : UnpackedFloat}
    (h1 : BinarySingleNaN.is_nan y = false) (h2 : BinarySingleNaN.B2SF y = toSF u) :
    u.isNaN = false := by
  cases u with
  | notANumber =>
    cases y with
    | B754_nan => simp [BinarySingleNaN.is_nan] at h1
    | _ => cases h2
  | _ => rfl

/-- For a codec `enc`, `dec` of a format `spec` (and Flocq's premises `0 < prec < emax` and its
normalization certificate), the encoding of Flocq's `binary_normalize` (to nearest, ties to even)
of the integer mantissa `z` at exponent `e`, with zero sign `zs`, is Lean's
`pack spec (normalize spec z e zs)`, for every integer `z` and exponent `e`. -/
theorem encode_normalize [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] [Binary.BinaryNormalizeCertificate prec emax]
    (hc : Codec spec prec emax enc dec) (z e : Int) (zs : Sign) :
    enc (Binary.binary_normalize (prec := prec) (emax := emax) .mode_NE (zOfInt z) (zOfInt e)
        (zs == .negative)) =
      pack spec (UnpackedFloat.normalize spec z e zs) := by
  have hn := Binary.BinaryNormalizeCertificate.is_nan_binary_normalize (prec := prec)
    (emax := emax) .mode_NE (zOfInt z) (zOfInt e) (zs == .negative)
  have hsf := normalize_sf hc.prec_eq hc.emax_eq z e zs
  rw [← pack_fit]
  apply encode_sf hc (Binary.binary_normalize_result_obligation_proof .mode_NE _ _ _)
    (nan_of_sf hn hsf)
  show BinarySingleNaN.B2SF (Binary.B2BSN (Binary.BSN2B' _ hn)) = _
  rw [b2bsn]
  exact hsf

/-- **Integers.** For a codec `enc`, `dec` of a format `spec` (and Flocq's premises
`0 < prec < emax` and its normalization certificate), the encoding of Flocq's `BofZ z` (rounding
to nearest, ties to even) is Lean's `pack spec (UnpackedFloat.ofInt spec z)`, for every integer
`z`. -/
theorem encode_ofInt [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] [Binary.BinaryNormalizeCertificate prec emax]
    (hc : Codec spec prec emax enc dec) (z : Int) :
    enc (CompCert4Lean.Lib.IEEE754_extra.BofZ (prec := prec) (emax := emax) (zOfInt z)) =
      pack spec (UnpackedFloat.ofInt spec z) :=
  encode_normalize hc z 0 .positive

end Codec

section Instances

local notation "z24" => Z.of_nat 24
local notation "z128" => Z.of_nat 128
local notation "z53" => Z.of_nat 53
local notation "z1024" => Z.of_nat 1024

/-- CompCert4Lean's binary64 encoding `encode64` and decoding `decode64` form a codec of Lean's
`binary64` at Flocq's precision `53` and maximal exponent `1024`. -/
theorem codec64 : Codec .binary64 z53 z1024
    (fun x => ((private% CompCert4Lean.Lib.Floats.encode64) x).bits)
    (fun b => (private% CompCert4Lean.Lib.Floats.decode64) ⟨b⟩) where
  prec_eq := by show intOfZ (zOfInt 53) = _; rw [intOfZ_zOfInt]; rfl
  emax_eq := by show intOfZ (zOfInt 1024) = _; rw [intOfZ_zOfInt]; rfl
  dec_enc x hx := (private% CompCert4Lean.Lib.Floats.conversion_encode64_decode) ⟨x, hx⟩
  sf_dec := sf_decode64

/-- CompCert4Lean's binary32 encoding `encode32` and decoding `decode32` form a codec of Lean's
`binary32` at Flocq's precision `24` and maximal exponent `128`. -/
theorem codec32 : Codec .binary32 z24 z128
    (fun x => ((private% CompCert4Lean.Lib.Floats.encode32) x).bits)
    (fun b => (private% CompCert4Lean.Lib.Floats.decode32) ⟨b⟩) where
  prec_eq := by show intOfZ (zOfInt 24) = _; rw [intOfZ_zOfInt]; rfl
  emax_eq := by show intOfZ (zOfInt 128) = _; rw [intOfZ_zOfInt]; rfl
  dec_enc x hx := (private% CompCert4Lean.Lib.Floats.conversion_encode32_decode) ⟨x, hx⟩
  sf_dec := sf_decode32

end Instances

section Words

open CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend.Cop (cast_int_float cast_int_single cast_long_float cast_long_single)
open Translate (float single int32 int64 signedness)

local notation "z24" => Z.of_nat 24
local notation "z128" => Z.of_nat 128
local notation "z53" => Z.of_nat 53
local notation "z1024" => Z.of_nat 1024

private theorem signed32 (b : UInt32) :
    Integers.Int.signed (int32 b) = zOfInt b.toBitVec.toInt := by
  rw [← Words.signed_word b.toBitVec, zOfInt_intOfZ]
  rfl

private theorem unsigned32 (b : UInt32) :
    Integers.Int.unsigned (int32 b) = zOfInt (b.toNat : Int) :=
  Words.unsigned_word b.toBitVec

private theorem signed64 (b : UInt64) :
    Integers.Int64.signed (int64 b) = zOfInt b.toBitVec.toInt := by
  rw [← Words.signed_word b.toBitVec, zOfInt_intOfZ]
  rfl

private theorem unsigned64 (b : UInt64) :
    Integers.Int64.unsigned (int64 b) = zOfInt (b.toNat : Int) :=
  Words.unsigned_word b.toBitVec

/-- Flocq's signed mantissa `cond_Zopp (s == .negative) m` of a sign `s` and a mantissa `m > 0` is
the integer `s.apply m`, for every sign and every positive `m`. -/
theorem cond_apply (s : Sign) (m : Nat) (hm : 0 < m) :
    CompCert4Lean.Flocq.Core.Zaux.cond_Zopp (s == .negative) (.Zpos (posOfNat m)) =
      zOfInt (s.apply m) := by
  rw [← zpos' hm]
  cases s
  · show zOfInt (-intOfZ (zOfInt (m : Int))) = zOfInt (-(m : Int))
    rw [intOfZ_zOfInt]
  · rfl

/-- Lean's `UnpackedFloat.normalize` of the integer `s.apply m` at exponent `e`, for a mantissa
`m > 0`, is `UnpackedFloat.round spec s m e`, at every format `spec`, sign `s`, exponent `e` and
zero sign `zs`. -/
theorem normalize_apply (spec : Format) (s : Sign) (m : Nat) (hm : 0 < m) (e : Int) (zs : Sign) :
    UnpackedFloat.normalize spec (s.apply m) e zs = UnpackedFloat.round spec s m e := by
  unfold UnpackedFloat.normalize
  cases s
  · simp only [Sign.apply]
    rw [(Int.compare_eq_lt (a := -(m : Int)) (b := 0)).mpr (by omega), Int.neg_neg,
      Int.toNat_natCast]
  · simp only [Sign.apply]
    rw [(Int.compare_eq_gt (a := (m : Int)) (b := 0)).mpr (by omega), Int.toNat_natCast]

/-- A NaN pattern as a sum: a sign bit, a `k`-bit exponent field `E` and a `w`-bit fraction `X`
occupy disjoint bits. -/
private theorem fields_or (s E X n k w : Nat) (hn : n = k + w) (hE : E < 2 ^ k) (hX : X < 2 ^ w) :
    s * 2 ^ n ||| E * 2 ^ w ||| X = s * 2 ^ n + E * 2 ^ w + X := by
  subst hn
  have h1 : s * 2 ^ (k + w) ||| E * 2 ^ w = (s <<< k + E) <<< w := by
    rw [Nat.shiftLeft_add_eq_or_of_lt hE s, Nat.shiftLeft_or_distrib, Nat.shiftLeft_eq (s <<< k),
      Nat.shiftLeft_eq s, Nat.shiftLeft_eq E, Nat.mul_assoc, ← Nat.pow_add]
  rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt hX, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul,
    Nat.mul_assoc, ← Nat.pow_add]

/-- The narrowed payload of a quiet double NaN already has the single quiet bit. -/
private theorem payload_or (F : Nat) :
    (F ||| 2 ^ 51) >>> 29 ||| 2 ^ 22 = (F ||| 2 ^ 51) >>> 29 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_two_pow]
  by_cases h : i = 22
  · subst h
    simp
  · simp [show ¬ (22 = i) by omega]

variable [Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)] in
/-- For every signedness `g` and every 32-bit word `b`, our conversion `FloatFormat.ofWord g b` of
`b`, read as signed or unsigned, to a double is CompCert4Lean's
`cast_int_float (signedness g) (int32 b)` (to nearest, ties to even), under any normalization
certificate at precision `53` and maximal exponent `1024`: `encode_ofInt` at `codec64`. -/
theorem intToFloat : ∀ g b,
    float (FloatFormat.ofWord g b) = cast_int_float (signedness g) (int32 b) := by
  intro g b
  rw [float_eq]
  apply Floats.float.ext
  cases g <;> simp only [signedness, cast_int_float, Floats.Float.of_int,
    Floats.Float.of_intu, signed32, unsigned32] <;> exact (encode_ofInt codec64 _).symm

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)] in
/-- For every signedness `g` and every 32-bit word `b`, our conversion `FloatFormat.ofWord g b` of
`b`, read as signed or unsigned, to a single is CompCert4Lean's
`cast_int_single (signedness g) (int32 b)` (to nearest, ties to even), under any normalization
certificate at precision `24` and maximal exponent `128`: `encode_ofInt` at `codec32`. -/
theorem intToSingle : ∀ g b,
    single (FloatFormat.ofWord g b) = cast_int_single (signedness g) (int32 b) := by
  intro g b
  rw [single_eq]
  apply Floats.float32.ext
  cases g <;> simp only [signedness, cast_int_single, Floats.Float32.of_int,
    Floats.Float32.of_intu, signed32, unsigned32] <;> exact (encode_ofInt codec32 _).symm

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)] in
/-- For every signedness `g` and every 64-bit word `b`, our conversion `FloatFormat.ofWord g b` of
`b`, read as signed or unsigned, to a double is CompCert4Lean's
`cast_long_float (signedness g) (int64 b)` (to nearest, ties to even), under any normalization
certificate at precision `53` and maximal exponent `1024`: `encode_ofInt` at `codec64`. -/
theorem longToFloat : ∀ g b,
    float (FloatFormat.ofWord g b) = cast_long_float (signedness g) (int64 b) := by
  intro g b
  rw [float_eq]
  apply Floats.float.ext
  cases g <;> simp only [signedness, cast_long_float, Floats.Float.of_long,
    Floats.Float.of_longu, signed64, unsigned64] <;> exact (encode_ofInt codec64 _).symm

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)] in
/-- For every signedness `g` and every 64-bit word `b`, our conversion `FloatFormat.ofWord g b` of
`b`, read as signed or unsigned, to a single is CompCert4Lean's
`cast_long_single (signedness g) (int64 b)` (to nearest, ties to even), under any normalization
certificate at precision `24` and maximal exponent `128`: `encode_ofInt` at `codec32`. -/
theorem longToSingle : ∀ g b,
    single (FloatFormat.ofWord g b) = cast_long_single (signedness g) (int64 b) := by
  intro g b
  rw [single_eq]
  apply Floats.float32.ext
  cases g <;> simp only [signedness, cast_long_single, Floats.Float32.of_long,
    Floats.Float32.of_longu, signed64, unsigned64] <;> exact (encode_ofInt codec32 _).symm

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)] in
/-- For every 64-bit pattern `b`, our narrowing `Binary64.toSingle b` of a double to a single is
CompCert4Lean's `Float.to_single (float b)`, with no premise. A finite double is rounded by
`encode_normalize` at `codec32` (to nearest, ties to even, with zero, subnormal and normal results
and overflow to infinity); zeros and infinities keep their sign; a NaN keeps its sign and the top
`23` bits of its fraction, with the quiet bit set. -/
theorem toSingle : ∀ b, single (Binary64.toSingle b) = Floats.Float.to_single (float b) := by
  intro b
  rw [single_eq, float_eq]
  unfold Binary64.toSingle Floats.Float.to_single
  rw [isNaN_word64, isNaN_float64]
  cases hn : (unpack .binary64 b.toBitVec).isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unpack_model64]
    have hsf := sf_decode64 b.toBitVec
    generalize hu : unpack .binary64 b.toBitVec = u at hsf hn ⊢
    cases u with
    | finite s m e hm =>
      dsimp only
      split
      · rename_i sd md ed heq
        rw [heq] at hsf
        injection hsf with h1 h2 h3
        subst h1 h2 h3
        haveI : Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128) :=
          Binary.binary32_normalize_certificate_proof
        apply Floats.float32.ext
        rw [cond_apply s m hm]
        show _ = ((private% CompCert4Lean.Lib.Floats.encode32)
          (Binary.binary_normalize (prec := Z.of_nat 24) (emax := Z.of_nat 128) .mode_NE
            (zOfInt (s.apply m)) (zOfInt e) (s == .negative))).bits
        rw [encode_normalize codec32, normalize_apply .binary32 s m hm e s]
        rfl
      · rename_i hnot
        exfalso
        revert hsf hnot
        generalize (private% CompCert4Lean.Lib.Floats.decode64) ⟨b.toBitVec⟩ = d
        intro hsf hnot
        cases d with
        | B754_finite => exact hnot _ _ _ rfl
        | _ => cases hsf
    | notANumber => exact absurd hn (by decide)
    | zero s | infinity s =>
      dsimp only
      split
      · rename_i heq
        rw [heq] at hsf
        cases hsf
      · rfl
  · simp only [↓reduceIte]
    unfold Floats.Float.to_single_nan
    rw [isNaN_float64, hn]
    simp only [↓reduceIte, CompCert4Lean.X86_64.Archi.float_conversion_default_nan,
      Bool.false_eq_true]
    show _ = (⟨BitVec.ofNat 32 ((if b.toBitVec.toNat / 2 ^ 63 % 2 == 1 then 2 ^ 31 else 0) +
      (2 ^ 8 - 1) * 2 ^ 23 + posToNat (posOfNat ((posToNat (posOfNat
        (posToNat (posOfNat ((posToNat (posOfNat (b.toBitVec.toNat % 2 ^ 52)) ||| 2 ^ 51) %
          2 ^ 52)) / 2 ^ 29)) ||| 2 ^ 22) % 2 ^ 23)) % 2 ^ 23)⟩ : Floats.float32)
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [UInt32.toNat_toBitVec]
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, UInt64.toNat_and,
      UInt32.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat,
      UInt64.toNat_or, UInt64.toNat_shiftRight, UInt32.toNat_ofNat']
    rw [show UInt32.toNat Binary32.exponentMask = 255 * 2 ^ 23 from rfl,
      show UInt32.toNat Binary32.quietMask = 2 ^ 22 from rfl,
      show UInt64.toNat Binary64.fractionMask = 2 ^ 52 - 1 from rfl,
      show UInt64.toNat Binary64.quietMask = 2 ^ 51 from rfl,
      show UInt64.toNat 29 % 64 = 29 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show UInt64.toNat b = b.toBitVec.toNat from rfl]
    have hF : b.toBitVec.toNat % 2 ^ 52 ≠ 0 := by
      have h := (isNaN_toNat (spec := .binary64) b.toBitVec).symm.trans hn
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      exact h.2
    generalize b.toBitVec.toNat = B at hF ⊢
    have hF' : B % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hQ : B % 2 ^ 52 ||| 2 ^ 51 < 2 ^ 52 := Nat.or_lt_two_pow hF' (by decide)
    have hQ1 : 2 ^ 51 ≤ B % 2 ^ 52 ||| 2 ^ 51 := Nat.right_le_or
    have hR : (B % 2 ^ 52 ||| 2 ^ 51) >>> 29 < 2 ^ 23 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have hR0 : 0 < (B % 2 ^ 52 ||| 2 ^ 51) >>> 29 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have hQ0 : 0 < B % 2 ^ 52 ||| 2 ^ 51 := by omega
    rw [posToNat_posOfNat (Nat.pos_of_ne_zero hF), Nat.mod_eq_of_lt hQ, posToNat_posOfNat hQ0,
      ← Nat.shiftRight_eq_div_pow (B % 2 ^ 52 ||| 2 ^ 51) 29, posToNat_posOfNat hR0, payload_or,
      Nat.mod_eq_of_lt hR, posToNat_posOfNat hR0, Nat.mod_eq_of_lt hR,
      Nat.mod_eq_of_lt (show (B % 2 ^ 52 ||| 2 ^ 51) >>> 29 < 2 ^ 32 by omega),
      show (B >>> 63 % 2 ^ (63 - 63 + 1) % 2 ^ 32) <<< (31 % 2 ^ 32 % 32) % 2 ^ 32 =
        B / 2 ^ 63 % 2 * 2 ^ 31 by
          simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod,
            Nat.reduceSub, Nat.reduceAdd]
          omega,
      Nat.or_assoc _ _ (2 ^ 22), payload_or,
      fields_or _ 255 _ 31 8 23 rfl (by decide) hR]
    split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

omit [Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [Binary.BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)] in
/-- For every 32-bit pattern `b`, our widening `Binary64.ofSingle b` of a single to a double is
CompCert4Lean's `Float.of_single (single b)`, with no premise. A finite single is rounded by
`encode_normalize` at `codec64` (exactly, by `finite32` and `round_exact`); zeros and infinities
keep their sign; a NaN keeps its sign and its `23`-bit payload, shifted left by `29`, with the
quiet bit set. -/
theorem ofSingle : ∀ b, float (Binary64.ofSingle b) = Floats.Float.of_single (single b) := by
  intro b
  rw [float_eq, single_eq]
  unfold Binary64.ofSingle Floats.Float.of_single
  rw [isNaN_word32, isNaN_float32]
  cases hn : (unpack .binary32 b.toBitVec).isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unpack_model32]
    have hsf := sf_decode32 b.toBitVec
    generalize hu : unpack .binary32 b.toBitVec = u at hsf hn ⊢
    cases u with
    | finite s m e hm =>
      dsimp only
      split
      · rename_i sd md ed heq
        rw [heq] at hsf
        injection hsf with h1 h2 h3
        subst h1 h2 h3
        haveI : Binary.BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024) :=
          Binary.binary64_normalize_certificate_proof
        apply Floats.float.ext
        rw [cond_apply s m hm]
        show _ = ((private% CompCert4Lean.Lib.Floats.encode64)
          (Binary.binary_normalize (prec := Z.of_nat 53) (emax := Z.of_nat 1024) .mode_NE
            (zOfInt (s.apply m)) (zOfInt e) (s == .negative))).bits
        rw [encode_normalize codec64, normalize_apply .binary64 s m hm e s]
        rfl
      · rename_i hnot
        exfalso
        revert hsf hnot
        generalize (private% CompCert4Lean.Lib.Floats.decode32) ⟨b.toBitVec⟩ = d
        intro hsf hnot
        cases d with
        | B754_finite => exact hnot _ _ _ rfl
        | _ => cases hsf
    | notANumber => exact absurd hn (by decide)
    | zero s | infinity s =>
      dsimp only
      split
      · rename_i heq
        rw [heq] at hsf
        cases hsf
      · rfl
  · simp only [↓reduceIte]
    unfold Floats.Float.of_single_nan
    rw [isNaN_float32, hn]
    simp only [↓reduceIte, CompCert4Lean.X86_64.Archi.float_conversion_default_nan,
      CompCert4Lean.X86_64.Archi.float_of_single_preserves_sNaN, Bool.false_eq_true]
    show _ = (⟨BitVec.ofNat 64 ((if b.toBitVec.toNat / 2 ^ 31 % 2 == 1 then 2 ^ 63 else 0) +
      (2 ^ 11 - 1) * 2 ^ 52 + posToNat (posOfNat ((Nat.lor (posToNat (posOfNat
        (posToNat (posOfNat (b.toBitVec.toNat % 2 ^ 23)) * 2 ^ 29))) (2 ^ 51)) % 2 ^ 52)) %
          2 ^ 52)⟩ :
        Floats.float)
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec]
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, UInt32.toNat_and,
      UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.extractLsb_toNat, BitVec.toNat_ofNat,
      UInt64.toNat_ofNat']
    rw [show UInt64.toNat Binary64.exponentMask = 2047 * 2 ^ 52 from rfl,
      show UInt64.toNat Binary64.quietMask = 2 ^ 51 from rfl,
      show UInt32.toNat Binary32.fractionMask = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show b.toNat = b.toBitVec.toNat from rfl]
    have hF : b.toBitVec.toNat % 2 ^ 23 ≠ 0 := by
      have h := (isNaN_toNat (spec := .binary32) b.toBitVec).symm.trans hn
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      exact h.2
    have hB := b.toBitVec.isLt
    generalize b.toBitVec.toNat = B at hF hB ⊢
    have hX : Nat.lor (B % 2 ^ 23 * 2 ^ 29) (2 ^ 51) < 2 ^ 52 :=
      Nat.or_lt_two_pow (by omega) (by omega)
    have hX0 : 0 < Nat.lor (B % 2 ^ 23 * 2 ^ 29) (2 ^ 51) :=
      Nat.lt_of_lt_of_le (Nat.two_pow_pos 51) Nat.right_le_or
    rw [posToNat_posOfNat (Nat.pos_of_ne_zero hF),
      posToNat_posOfNat (show 0 < B % 2 ^ 23 * 2 ^ 29 by omega),
      Nat.mod_eq_of_lt hX, posToNat_posOfNat hX0, Nat.mod_eq_of_lt hX]
    have hX' : B % 2 ^ 23 * 2 ^ 29 ||| 2 ^ 51 < 2 ^ 52 := hX
    rw [show (B >>> 31 % 2 ^ (31 - 31 + 1) % 2 ^ 64) <<< (63 % 2 ^ 64 % 64) % 2 ^ 64 =
        B / 2 ^ 31 % 2 * 2 ^ 63 by
          simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod,
            Nat.reduceSub, Nat.reduceAdd]
          omega,
      show (B % 2 ^ 23 % 2 ^ 64) <<< (29 % 2 ^ 64 % 64) % 2 ^ 64 = B % 2 ^ 23 * 2 ^ 29 by
          simp only [Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
          omega,
      Nat.or_assoc _ _ (2 ^ 51), fields_or _ 2047 _ 63 11 52 rfl (by decide) hX']
    show _ = ((if (B / 2 ^ 31 % 2 == 1) = true then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 +
      (B % 2 ^ 23 * 2 ^ 29 ||| 2 ^ 51)) % 2 ^ 64
    split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

end Words

end CertiLean.IEEE
