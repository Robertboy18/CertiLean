/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.IEEE

/-!
# IEEE floating point: Flocq's decoding of bit patterns against Lean's `unpack`

Flocq, inside CompCert4Lean, decodes a bit pattern to a `binary_float`. Lean's float model unpacks
it to an `UnpackedFloat`. The two are compared through Flocq's specification floats
(`BinarySingleNaN.spec_float`), which forget NaN payloads.
* `toSF`: the specification float of an unpacked float. The NaN goes to the NaN, the sign
  `negative` to `true`, and the mantissa and exponent are kept.
* `fieldsSF`: the specification float with a given sign, exponent field and mantissa field, for a
  format with a given mantissa width, all-ones exponent field and least exponent.
* `sf_of_bits`: for all mantissa and exponent widths and every value of a pattern, Flocq's decoding
  (`binary_float_of_bits_aux`, then `FF2B_unchecked`, `B2BSN` and `B2SF`) is `fieldsSF` of the
  fields.
* `toSF_unpack`: for every format of Lean's model and every bit pattern, `toSF` of the unpacked
  pattern is `fieldsSF` of the fields.
* `sf_decode64`, `sf_decode32`: hence, for every 64-bit (32-bit) pattern, CompCert4Lean's
  `decode64` (`decode32`) and Lean's binary64 (binary32) `unpack` give the same specification float.

No premises. Every result holds for every bit pattern.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack unpackSign unpackExponent unpackMantissa Sign)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posOfNat posToNat intOfZ zOfInt intOfZ_zOfInt
  zOfInt_intOfZ posToNat_posOfNat)
open CompCert4Lean.Flocq.IEEE754

/-- Flocq's specification float with the sign, exponent field `e` and mantissa field `m` of a bit
pattern, for a format with `w` mantissa bits, all-ones exponent field `top` and least exponent
`emin`. -/
def fieldsSF (w top : Nat) (emin : Int) (s : Bool) (e m : Nat) : BinarySingleNaN.spec_float :=
  if e = 0 then
    if m = 0 then .S754_zero s else .S754_finite s (posOfNat m) (zOfInt emin)
  else if e = top then
    if m = 0 then .S754_infinity s else .S754_nan
  else .S754_finite s (posOfNat (m + 2 ^ w)) (zOfInt (e + emin - 1))

/-- Flocq's specification float of an unpacked float of Lean's model: the NaN goes to the NaN, the
sign `true` is negative, mantissas and exponents are kept. -/
def toSF : UnpackedFloat → BinarySingleNaN.spec_float
  | .notANumber => .S754_nan
  | .infinity s => .S754_infinity (s == .negative)
  | .zero s => .S754_zero (s == .negative)
  | .finite s m e _ => .S754_finite (s == .negative) (posOfNat m) (zOfInt e)

section Flocq

open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt

private theorem zpow (k : Nat) : Bits.Zpower Bits.Ztwo (Z.of_nat k) = Z.of_nat (2 ^ k) := by
  show (if intOfZ (zOfInt k) < 0 then _ else zOfInt (Int.pow (intOfZ Bits.Ztwo)
    (Int.toNat (intOfZ (zOfInt k))))) = zOfInt ((2 ^ k : Nat) : Int)
  rw [intOfZ_zOfInt]
  simp only [show ¬ ((k : Int) < 0) by omega, ite_false, Int.toNat_natCast]
  rw [Int.natCast_pow]; rfl

private theorem zmul (a b : Nat) : Bits.Zmul (Z.of_nat a) (Z.of_nat b) = Z.of_nat (a * b) := by
  show zOfInt (intOfZ (zOfInt a) * intOfZ (zOfInt b)) = zOfInt ((a * b : Nat) : Int)
  rw [intOfZ_zOfInt, intOfZ_zOfInt, Int.natCast_mul]

private theorem zadd (a b : Nat) : Bits.Zadd (Z.of_nat a) (Z.of_nat b) = Z.of_nat (a + b) := by
  show zOfInt (intOfZ (zOfInt a) + intOfZ (zOfInt b)) = zOfInt ((a + b : Nat) : Int)
  rw [intOfZ_zOfInt, intOfZ_zOfInt, Int.natCast_add]

private theorem zle (a b : Nat) : Bits.Zle_bool (Z.of_nat a) (Z.of_nat b) = decide (a ≤ b) := by
  show (if intOfZ (zOfInt a) ≤ intOfZ (zOfInt b) then true else false) = _
  rw [intOfZ_zOfInt, intOfZ_zOfInt]
  by_cases h : a ≤ b <;> simp [h]

private theorem zeq (a b : Nat) : Bits.Zeq_bool (Z.of_nat a) (Z.of_nat b) = decide (a = b) := by
  show decide (zOfInt a = zOfInt b) = _
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro h'
    have := congrArg intOfZ h'
    rw [intOfZ_zOfInt, intOfZ_zOfInt] at this
    exact h (Int.ofNat_inj.mp this)

private theorem zsub1 (a : Nat) : Bits.Zsub (Z.of_nat a) Bits.Zone = zOfInt ((a : Int) - 1) := by
  show zOfInt (intOfZ (zOfInt a) - 1) = _
  rw [intOfZ_zOfInt]

private theorem zmod (a b : Nat) (h : 0 < b) :
    Bits.Zmod (Z.of_nat a) (Z.of_nat b) = Z.of_nat (a % b) :=
  (private% CompCert4Lean.Lib.Floats.zmod_nat_f64) a b h

private theorem zdiv (a b : Nat) (h : 0 < b) :
    Bits.Zdiv (Z.of_nat a) (Z.of_nat b) = Z.of_nat (a / b) :=
  (private% CompCert4Lean.Lib.Floats.zdiv_nat_f64) a b h

private theorem zzero : Z.of_nat 0 = .Z0 := rfl

private theorem zpos {a : Nat} (h : a ≠ 0) : Z.of_nat a = .Zpos (posOfNat a) := by
  cases a with
  | zero => exact (h rfl).elim
  | succ n => rfl

private theorem zexp (e : Nat) (emin : Bits.Z) :
    Bits.Zsub (Bits.Zadd (Z.of_nat e) emin) Bits.Zone = zOfInt (e + intOfZ emin - 1) := by
  show zOfInt (intOfZ (zOfInt (intOfZ (zOfInt e) + intOfZ emin)) - 1) = _
  rw [intOfZ_zOfInt, intOfZ_zOfInt]

/-- Flocq's decoding of the value `x` of a bit pattern with `mw` mantissa bits and `ew` exponent
bits is `fieldsSF` of its fields, for all `mw`, `ew` and `x`: the sign is whether `x` reaches
`2 ^ (mw + ew)`. -/
theorem sf_of_bits {p q : Bits.Z} (mw ew x : Nat) :
    BinarySingleNaN.B2SF (Binary.B2BSN (Binary.FF2B_unchecked (prec := p) (emax := q)
      (Bits.binary_float_of_bits_aux (Z.of_nat mw) (Z.of_nat ew) (Z.of_nat x)))) =
      fieldsSF mw (2 ^ ew - 1) (intOfZ (Bits.emin (Z.of_nat mw) (Z.of_nat ew)))
        (decide (2 ^ mw * 2 ^ ew ≤ x)) (x / 2 ^ mw % 2 ^ ew) (x % 2 ^ mw) := by
  unfold Bits.binary_float_of_bits_aux Bits.split_bits
  dsimp only
  have h1 := Nat.two_pow_pos mw
  have h2 := Nat.two_pow_pos ew
  rw [zpow, zpow, zmul, zle, zmod _ _ h1, zdiv _ _ h1, zmod _ _ h2, zadd,
    show Bits.Z0 = Z.of_nat 0 from rfl, zeq, show Bits.Zsub (Z.of_nat (2 ^ ew)) Bits.Zone =
      Z.of_nat (2 ^ ew - 1) by rw [zsub1]; show _ = zOfInt ((2 ^ ew - 1 : Nat) : Int); congr 1; omega,
    zeq]
  simp only [zexp]
  unfold fieldsSF
  by_cases he : x / 2 ^ mw % 2 ^ ew = 0
  · by_cases hm : x % 2 ^ mw = 0
    · simp [he, hm, zzero, Binary.FF2B_unchecked, Binary.B2BSN, BinarySingleNaN.B2SF]
    · simp [he, hm, zpos hm, zOfInt_intOfZ, Binary.FF2B_unchecked, Binary.B2BSN, BinarySingleNaN.B2SF]
  · by_cases ht : x / 2 ^ mw % 2 ^ ew = 2 ^ ew - 1
    · have h0 : 2 ^ ew - 1 ≠ 0 := fun h => he (ht.trans h)
      by_cases hm : x % 2 ^ mw = 0
      · simp [ht, hm, h0, zzero, Binary.FF2B_unchecked, Binary.B2BSN, BinarySingleNaN.B2SF]
      · simp [ht, hm, h0, zpos hm, Binary.FF2B_unchecked, Binary.B2BSN, BinarySingleNaN.B2SF]
    · simp [he, ht, zpos (show x % 2 ^ mw + 2 ^ mw ≠ 0 by omega), Binary.FF2B_unchecked,
        Binary.B2BSN, BinarySingleNaN.B2SF]

end Flocq

section Model

variable {spec : Format}

/-- Lean's unpacking of a bit pattern `b` is, as a Flocq specification float, `fieldsSF` of its
fields, for every format and every bit pattern: the sign is whether the value of `b` reaches
`2 ^ (M + E)`, and the least exponent is `1 - (bias + M)`, for `M` mantissa and `E` exponent bits. -/
theorem toSF_unpack (b : BitVec spec.numBits) :
    toSF (unpack spec b) = fieldsSF spec.mantissaBitsWithoutImplicit (2 ^ spec.exponentBits - 1)
      (1 - ((spec.exponentBias : Int) + spec.mantissaBitsWithoutImplicit))
      (decide (2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ spec.exponentBits ≤ b.toNat))
      (b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits)
      (b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit) := by
  have hE : 4 ≤ 2 ^ spec.exponentBits := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) spec.he
    simpa using this
  have hb : b.toNat < 2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ spec.exponentBits * 2 := by
    have := b.isLt
    simp only [Format.numBits] at this
    rw [← Nat.pow_add, ← Nat.pow_succ]
    rwa [Nat.succ_eq_add_one, show spec.mantissaBitsWithoutImplicit + spec.exponentBits + 1 =
      1 + spec.exponentBits + spec.mantissaBitsWithoutImplicit by omega]
  have he : (unpackExponent b).toNat =
      b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits := by
    simp [unpackExponent, Nat.shiftRight_eq_div_pow]
  have hm : (unpackMantissa b).toNat = b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit := by
    simp [unpackMantissa]
  have hs : (Sign.ofBitVec (unpackSign b) == .negative) =
      decide (2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ spec.exponentBits ≤ b.toNat) := by
    have hp := Nat.mul_pos (Nat.two_pow_pos spec.mantissaBitsWithoutImplicit)
      (Nat.two_pow_pos spec.exponentBits)
    have hsn : (unpackSign b).toNat =
        b.toNat / (2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ spec.exponentBits) := by
      simp [unpackSign, Nat.shiftRight_eq_div_pow, Nat.pow_add]
      exact Nat.div_lt_of_lt_mul hb
    unfold Sign.ofBitVec
    by_cases h0 : unpackSign b = 0#1
    · have := congrArg BitVec.toNat h0
      rw [hsn] at this
      have hlt := (Nat.div_eq_zero_iff_lt hp).1 this
      simp [h0, Nat.not_le.2 hlt]
    · have h1 : b.toNat / (2 ^ spec.mantissaBitsWithoutImplicit * 2 ^ spec.exponentBits) ≠ 0 := by
        intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [hsn, h]; rfl
      have hle := Nat.le_of_not_lt (fun h => h1 ((Nat.div_eq_zero_iff_lt hp).2 h))
      simp [h0, hle]
  have c1 : unpackExponent b = -1#_ ↔
      b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits =
        2 ^ spec.exponentBits - 1 := by
    rw [← BitVec.toNat_inj, he]; simp [BitVec.neg_one_eq_allOnes]
  have c0 : unpackExponent b = 0#_ ↔
      b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits = 0 := by
    rw [← BitVec.toNat_inj, he]; simp
  have cm : unpackMantissa b = 0#_ ↔ b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit = 0 := by
    rw [← BitVec.toNat_inj, hm]; simp
  have hmant : (1#1 ++ unpackMantissa b).toNat =
      b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit + 2 ^ spec.mantissaBitsWithoutImplicit := by
    have hlt := (unpackMantissa b).isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hlt, hm]
    simp [Nat.shiftLeft_eq, Nat.add_comm]
  have htop : 2 ^ spec.exponentBits - 1 ≠ 0 := by omega
  unfold unpack fieldsSF
  dsimp only
  simp only [c1, c0, cm]
  by_cases h1 : b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits =
      2 ^ spec.exponentBits - 1
  · by_cases h2 : b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit = 0
    · simp [h1, h2, htop, toSF, hs]
    · simp [h1, h2, htop, toSF]
  · by_cases h0 : b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits = 0
    · by_cases h2 : b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit = 0
      · simp [h0, h2, htop.symm, toSF, hs]
      · simp [h0, h2, htop.symm, toSF, hs, hm, he]; congr 1; omega
    · simp [h0, h1, toSF, hs, hmant, he]; congr 1; omega

end Model

section Words

open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt

/-- Flocq's decoding of every 64-bit pattern `b`, as a specification float, is Lean's binary64
unpacking of `b`. -/
theorem sf_decode64 (b : BitVec 64) :
    BinarySingleNaN.B2SF (Binary.B2BSN ((private% CompCert4Lean.Lib.Floats.decode64) ⟨b⟩)) =
      toSF (unpack .binary64 b) := by
  have h := sf_of_bits (p := Bits.prec (Z.of_nat 52)) (q := Bits.emax (Z.of_nat 11)) 52 11 b.toNat
  rw [show intOfZ (Bits.emin (Z.of_nat 52) (Z.of_nat 11)) =
    1 - ((Format.binary64.exponentBias : Int) + Format.binary64.mantissaBitsWithoutImplicit)
    by decide] at h
  rw [toSF_unpack]
  exact h

/-- Flocq's decoding of every 32-bit pattern `b`, as a specification float, is Lean's binary32
unpacking of `b`. -/
theorem sf_decode32 (b : BitVec 32) :
    BinarySingleNaN.B2SF (Binary.B2BSN ((private% CompCert4Lean.Lib.Floats.decode32) ⟨b⟩)) =
      toSF (unpack .binary32 b) := by
  have h := sf_of_bits (p := Bits.prec (Z.of_nat 23)) (q := Bits.emax (Z.of_nat 8)) 23 8 b.toNat
  rw [show intOfZ (Bits.emin (Z.of_nat 23) (Z.of_nat 8)) =
    1 - ((Format.binary32.exponentBias : Int) + Format.binary32.mantissaBitsWithoutImplicit)
    by decide] at h
  rw [toSF_unpack]
  exact h

end Words

end CertiLean.IEEE
