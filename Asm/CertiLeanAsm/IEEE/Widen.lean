/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.IEEE.ToInt

/-!
# IEEE floating point: unpacked floats and the exact case of widening

Facts about Lean's float model:
* `toSF_inj`: two unpacked floats with the same Flocq specification float are equal when the
  second is not the NaN (the injectivity behind `encode_sf` of `CertiLeanAsm.IEEE.Round`);
* `round_exact`: Lean's `UnpackedFloat.round` to binary64 of `±m · 2 ^ e`, for `0 < m < 2 ^ 53`
  and `-1074 ≤ e + log₂ m - 52`, is exact: it is the finite float with the mantissa shifted left
  to `53` bits;
* `finite32`: every binary32 pattern that unpacks to a finite float `±m · 2 ^ e` has
  `m < 2 ^ 24` and `-149 ≤ e ≤ 104`.

By `finite32`, every finite single meets the bounds of `round_exact`, so Lean's rounding of a
finite single to binary64 is exact: widening a single to a double (`ofSingle` of
`CertiLeanAsm.IEEE.Round`) loses nothing.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack Sign)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posOfNat posToNat intOfZ zOfInt intOfZ_zOfInt
  zOfInt_intOfZ posToNat_posOfNat)
open CompCert4Lean.Flocq.IEEE754

/-- Lean's rounding to binary64 of `±m · 2 ^ e`, for `0 < m < 2 ^ 53` and
`-1074 ≤ e + log₂ m - 52`, is exact: the mantissa is shifted left to `53` bits. -/
theorem round_exact (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) (hd : m.log2 ≤ 52)
    (he : -1074 ≤ e + m.log2 - 52) :
    UnpackedFloat.round .binary64 s m e =
      .finite s (m * 2 ^ (52 - m.log2)) (e + m.log2 - 52) (Nat.mul_pos hm (Nat.two_pow_pos _)) := by
  have target : Format.binary64.targetExponent (Float.Model.totalExponent m e) =
      e + m.log2 - 52 := by
    show max ((m.log2 : Int) + 1 + e - 53) (-1074) = _
    omega
  have shift : (e - (e + m.log2 - 52)).toNat = 52 - m.log2 := by omega
  have exponent : e - ((52 - m.log2 : Nat) : Int) = e + m.log2 - 52 := by omega
  unfold UnpackedFloat.round
  rw [target]
  simp only [UnpackedFloat.decreaseExponent, shift, Nat.shiftLeft_eq, exponent]
  apply (private% CompCert4Lean.Lib.Floats.remaining_round_canonical64)
  · rw [(private% CompCert4Lean.Lib.Floats.log2_mul_pow) _ _ (Nat.ne_of_gt hm)]
    omega
  · omega

private theorem sign_eq {s s' : Sign} (h : (s == .negative) = (s' == .negative)) : s = s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd h (by decide)

/-- Two unpacked floats, the second not the NaN, with the same Flocq specification float are
equal. -/
theorem toSF_inj {u v : UnpackedFloat} (hv : v.isNaN = false) (h : toSF u = toSF v) : u = v := by
  cases u <;> cases v <;> simp only [toSF] at h <;> (try (injection h; done))
  all_goals first
    | exact absurd hv (by decide)
    | (injection h with h1; rw [sign_eq h1]; done)
    | (rename_i s m e hm s' m' e' hm'
       injection h with h1 h2 h3
       have hm : m = m' := by rw [← posToNat_posOfNat hm, h2, posToNat_posOfNat hm']
       have he : e = e' := by rw [← intOfZ_zOfInt e, h3, intOfZ_zOfInt]
       have hs : s = s' := sign_eq h1
       subst hm he hs
       rfl)

/-- Every binary32 pattern that unpacks to a finite float `±m · 2 ^ e` has `m < 2 ^ 24` and
`-149 ≤ e ≤ 104`. -/
theorem finite32 {b : BitVec 32} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : unpack .binary32 b = .finite s m e hm) : m < 2 ^ 24 ∧ -149 ≤ e ∧ e ≤ 104 := by
  have h1 : toSF (unpack .binary32 b) = fieldsSF 23 255 (-149) (decide (2 ^ 23 * 2 ^ 8 ≤ b.toNat))
      (b.toNat / 2 ^ 23 % 2 ^ 8) (b.toNat % 2 ^ 23) := toSF_unpack (spec := .binary32) b
  rw [h] at h1
  simp only [toSF] at h1
  have hmod := Nat.mod_lt b.toNat (show 0 < 2 ^ 23 by decide)
  have hexp := Nat.mod_lt (b.toNat / 2 ^ 23) (show 0 < 2 ^ 8 by decide)
  unfold fieldsSF at h1
  split at h1
  · split at h1
    · cases h1
    · rename_i hm0
      injection h1 with _ h2 h3
      have h4 := congrArg posToNat h2
      rw [posToNat_posOfNat hm, posToNat_posOfNat (Nat.pos_of_ne_zero hm0)] at h4
      have h5 := congrArg intOfZ h3
      rw [intOfZ_zOfInt, intOfZ_zOfInt] at h5
      omega
  · split at h1
    · split at h1 <;> cases h1
    · injection h1 with _ h2 h3
      have h4 := congrArg posToNat h2
      rw [posToNat_posOfNat hm, posToNat_posOfNat (by omega)] at h4
      have h5 := congrArg intOfZ h3
      rw [intOfZ_zOfInt, intOfZ_zOfInt] at h5
      omega

end CertiLean.IEEE
