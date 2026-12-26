/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.IEEE.Compare

/-!
# IEEE floating point: conversion to integers

Lean's rounding toward zero (`UnpackedFloat.roundToInt`) against Flocq's integer part (`ZofB`, and
`ZofB_range` with its range check):
* `roundToInt_eq`: for every sign `s`, mantissa `m` and exponent `e`, Lean's rounding toward zero of
  `±m · 2 ^ e` is the signed quotient `m · 2 ^ max e 0 / 2 ^ max (-e) 0`;
* `zofb_finite`: at every format, for every positive mantissa, Flocq's integer part of a finite
  float is Lean's rounding toward zero of it;
* `zofb_range`: at every format, for every float whose specification float is that of an unpacked
  float `x` and all integer bounds `lo`, `hi`, Flocq's `ZofB_range` is our
  `floatToIntInRange lo hi x`: rounding toward zero, then the range check, and none at NaNs and
  infinities.

Each of the following theorems says that one of our conversions is CompCert4Lean's, as
`CertiLeanAsm.Cast` uses it. Each holds at both signednesses and every bit pattern, so for all
programs. Both sides round toward zero and are undefined at NaNs, at infinities and at results out
of range:
* `floatToInt`, `singleToInt`: conversion of doubles and singles to `int`;
* `floatToLong`, `singleToLong`: conversion of doubles and singles to `long`.

No premises.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack Sign roundToInt)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posOfNat posToNat intOfZ zOfInt intOfZ_zOfInt
  posToNat_posOfNat intOfZ_injective)
open CompCert4Lean.Flocq.IEEE754

section Round

private theorem shift_mantissa (k : Nat) (em : UnpackedFloat.ExtendedMantissa) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  show (k.repeat UnpackedFloat.ExtendedMantissa.shiftRightOne em).mantissa = _
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    simp only [Nat.repeat, UnpackedFloat.ExtendedMantissa.shiftRightOne, ih, Nat.pow_succ,
      Nat.div_div_eq_div_mul]

/-- Lean's rounding toward zero of `±m · 2 ^ e` is the signed quotient
`m · 2 ^ max e 0 / 2 ^ max (-e) 0`. -/
theorem roundToInt_eq (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e = s.apply ((m * 2 ^ e.toNat / 2 ^ (-e).toNat : Nat) : Int) := by
  unfold roundToInt UnpackedFloat.decreaseExponent UnpackedFloat.shiftToExponent
  simp only [shift_mantissa, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, Nat.shiftLeft_eq,
    Int.sub_zero]
  congr 4
  omega

end Round

section Flocq

open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt
open CompCert4Lean.Lib.IEEE754_extra (ZofB ZofB_range)

local notation "RZ" => CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z

private theorem iz_mul (x y : RZ) : intOfZ (Z.mul x y) = intOfZ x * intOfZ y := intOfZ_zOfInt _

private theorem iz_opp (x : RZ) : intOfZ (Z.opp x) = -intOfZ x := intOfZ_zOfInt _

private theorem iz_div (x y : RZ) (h : 0 < intOfZ y) :
    intOfZ (Z.div x y) = intOfZ x / intOfZ y := by
  show intOfZ (zOfInt ((private% CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.zDivEucl)
    (intOfZ x) (intOfZ y))) = _
  rw [intOfZ_zOfInt]
  show (if intOfZ y = 0 then 0 else if 0 < intOfZ y then Int.ediv (intOfZ x) (intOfZ y) else _) = _
  simp only [Int.ne_of_gt h, h, ite_false, ite_true]
  rfl

private theorem iz_pow (p : CompCert4Lean.Foundation.Numbers.Rocq.Coq.positive) :
    intOfZ (Z.pow_pos (.Zpos (.xO .xH)) p) = 2 ^ posToNat p := by
  show intOfZ (zOfInt (Int.pow 2 (posToNat p))) = _
  rw [intOfZ_zOfInt]; rfl

private theorem iz_pos (n : Nat) (h : 0 < n) : intOfZ (.Zpos (posOfNat n)) = n := by
  show ((posToNat (posOfNat n) : Nat) : Int) = _
  rw [posToNat_posOfNat h]

private theorem iz_cond (s : Bool) (x : RZ) :
    intOfZ (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s x) = if s then -intOfZ x else intOfZ x := by
  cases s
  · rfl
  · exact iz_opp x

/-- Flocq's integer part of a finite float of sign `s == negative`, mantissa `m` and exponent `e`
is Lean's rounding toward zero of it, at every format. -/
theorem zofb_finite {p q : RZ} (s : Sign) (m : Nat) (e : Int) (hm : 0 < m) :
    ZofB (Binary.B754_finite (prec := p) (emax := q) (s == .negative) (posOfNat m) (zOfInt e)) =
      some (zOfInt (roundToInt s m e)) := by
  rw [roundToInt_eq]
  rcases e with (_ | j) | j
  · show some (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp _ (.Zpos (posOfNat m))) = _
    congr 1; apply intOfZ_injective
    rw [iz_cond, iz_pos m hm, intOfZ_zOfInt]
    cases s <;> simp [Sign.apply]
  · show some (Z.mul (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp _ (.Zpos (posOfNat m)))
      (Z.pow_pos (.Zpos (.xO .xH)) (posOfNat (j + 1)))) = _
    congr 1; apply intOfZ_injective
    rw [iz_mul, iz_cond, iz_pos m hm, iz_pow, posToNat_posOfNat (Nat.succ_pos j), intOfZ_zOfInt]
    cases s <;> simp [Sign.apply, show (-((j : Int) + 1)).toNat = 0 by omega, Int.neg_mul]
  · show some (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp _
      (Z.div (.Zpos (posOfNat m)) (Z.pow_pos (.Zpos (.xO .xH)) (posOfNat (j + 1))))) = _
    congr 1; apply intOfZ_injective
    have h2 : (0 : Int) < 2 ^ (j + 1) := Int.pow_pos (by decide)
    rw [iz_cond, iz_div _ _ (by rw [iz_pow, posToNat_posOfNat (Nat.succ_pos j)]; exact h2), iz_pos m hm,
      iz_pow, posToNat_posOfNat (Nat.succ_pos j), intOfZ_zOfInt]
    cases s <;> simp [Sign.apply]

private theorem zle (x y : Int) :
    CompCert4Lean.Lib.IEEE754_extra.Zle_bool (zOfInt x) (zOfInt y) = decide (x ≤ y) := by
  show (if intOfZ (zOfInt x) ≤ intOfZ (zOfInt y) then true else false) = _
  rw [intOfZ_zOfInt, intOfZ_zOfInt]
  by_cases h : x ≤ y <;> simp [h]

/-- **Flocq's range-checked integer part is ours**: for every float `f` of every format whose
specification float is that of an unpacked float `x`, and all integer bounds `lo`, `hi`, Flocq's
`ZofB_range f lo hi` is our `floatToIntInRange lo hi x` (rounding toward zero, then the range
check; none at NaNs and infinities). -/
theorem zofb_range {p q : RZ} {f : Binary.binary_float p q} {x : UnpackedFloat}
    (h : BinarySingleNaN.B2SF (Binary.B2BSN f) = toSF x) (lo hi : Int) :
    ZofB_range f (zOfInt lo) (zOfInt hi) =
      (CertiLean.CompCert.V318.Concrete.floatToIntInRange lo hi x).map zOfInt := by
  rcases f with s | s | ⟨s, pl⟩ | ⟨s, m, e⟩ <;> rcases x with t | _ | t | ⟨t, n, k, hn⟩ <;>
    simp only [toSF, Binary.B2BSN, BinarySingleNaN.B2SF, reduceCtorEq] at h
  · show (if CompCert4Lean.Lib.IEEE754_extra.Zle_bool (zOfInt lo) (zOfInt 0) &&
      CompCert4Lean.Lib.IEEE754_extra.Zle_bool (zOfInt 0) (zOfInt hi) then some (zOfInt 0)
      else none) = _
    rw [zle, zle]
    unfold CertiLean.CompCert.V318.Concrete.floatToIntInRange
    by_cases h1 : lo ≤ 0 <;> by_cases h2 : 0 ≤ hi <;> simp [h1, h2]
  · rfl
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    unfold ZofB_range
    rw [zofb_finite t n k hn]
    dsimp only
    rw [zle, zle]
    unfold CertiLean.CompCert.V318.Concrete.floatToIntInRange
    dsimp only
    by_cases h1 : lo ≤ roundToInt t n k <;> by_cases h2 : roundToInt t n k ≤ hi <;> simp [h1, h2]

private theorem to_range {p q : RZ} {f : Binary.binary_float p q} {x : UnpackedFloat} {α β : Type}
    (h : BinarySingleNaN.B2SF (Binary.B2BSN f) = toSF x) (lo hi : Int) {zlo zhi : RZ}
    (hlo : zlo = zOfInt lo) (hhi : zhi = zOfInt hi) (r : Int → α) (c : α → β) (R : RZ → β)
    (hr : ∀ z, c (r z) = R (zOfInt z)) :
    ((CertiLean.CompCert.V318.Concrete.floatToIntInRange lo hi x).map r).map c =
      (ZofB_range f zlo zhi).map R := by
  subst hlo hhi
  rw [zofb_range h, Option.map_map, Option.map_map]
  congr 1
  funext z
  exact hr z

end Flocq

section Words

open CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib
open CompCert4Lean.Cfrontend.Cop (cast_float_int cast_single_int cast_float_long cast_single_long)
open Translate (float single int32 int64 signedness)

private theorem int32_repr (z : Int) :
    int32 (FixedWord.repr z : Word32.Word) = Integers.Int.repr (zOfInt z) :=
  Words.word_ofInt (w := 32) z

private theorem int64_repr (z : Int) :
    int64 (FixedWord.repr z : Word64.Word) = Integers.Int64.repr (zOfInt z) :=
  Words.word_ofInt (w := 64) z

/-- **Conversion of doubles to `int` agrees**, at both signednesses and every bit pattern: both
round toward zero and are undefined at NaNs, infinities and results out of range. -/
theorem floatToInt : ∀ g b,
    (FloatFormat.toWord UInt32 g b).map int32 = cast_float_int (signedness g) (float b) := by
  intro g b
  rw [float_eq]
  cases g <;> simp only [FloatFormat.toWord, FloatModel.unpack, FloatFormat.model,
      unpack_model64] <;>
    exact to_range (sf_decode64 _) _ _ (by decide) (by decide) _ _ _ int32_repr

/-- **Conversion of singles to `int` agrees**, at both signednesses and every bit pattern: both
round toward zero and are undefined at NaNs, infinities and results out of range. -/
theorem singleToInt : ∀ g b,
    (FloatFormat.toWord UInt32 g b).map int32 = cast_single_int (signedness g) (single b) := by
  intro g b
  rw [single_eq]
  cases g <;> simp only [FloatFormat.toWord, FloatModel.unpack, FloatFormat.model,
      unpack_model32] <;>
    exact to_range (sf_decode32 _) _ _ (by decide) (by decide) _ _ _ int32_repr

/-- **Conversion of doubles to `long` agrees**, at both signednesses and every bit pattern: both
round toward zero and are undefined at NaNs, infinities and results out of range. -/
theorem floatToLong : ∀ g b,
    (FloatFormat.toWord UInt64 g b).map int64 = cast_float_long (signedness g) (float b) := by
  intro g b
  rw [float_eq]
  cases g <;> simp only [FloatFormat.toWord, FloatModel.unpack, FloatFormat.model,
      unpack_model64] <;>
    exact to_range (sf_decode64 _) _ _ (by decide) (by decide) _ _ _ int64_repr

/-- **Conversion of singles to `long` agrees**, at both signednesses and every bit pattern: both
round toward zero and are undefined at NaNs, infinities and results out of range. -/
theorem singleToLong : ∀ g b,
    (FloatFormat.toWord UInt64 g b).map int64 = cast_single_long (signedness g) (single b) := by
  intro g b
  rw [single_eq]
  cases g <;> simp only [FloatFormat.toWord, FloatModel.unpack, FloatFormat.model,
      unpack_model32] <;>
    exact to_range (sf_decode32 _) _ _ (by decide) (by decide) _ _ _ int64_repr

end Words

end CertiLean.IEEE
