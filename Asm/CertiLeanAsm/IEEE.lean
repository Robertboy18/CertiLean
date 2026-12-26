/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Values

/-!
# IEEE floating point: bit fields, negation, absolute value and arithmetic

**Bit fields.** For every format of Lean's float model (`Float.Model.Format`, so at binary64 and
binary32 alike) and every bit pattern:
* `sign_ofBitVec`: the sign that `Sign.ofBitVec` reads from a bit has that bit;
* `fields`: a bit pattern is its sign, exponent and mantissa fields put together;
* `isNaN_unpack`, `isNaN_toNat`, `isNaN_masks`: the pattern unpacks to the NaN exactly when its
  exponent field is all ones and its mantissa field is not zero, stated on the fields, on the value
  of the pattern, and with the exponent and fraction masks;
* `pack_unpack`: `pack` inverts `unpack` at every pattern that does not unpack to the NaN.

**Words.** For every 64-bit and every 32-bit word:
* `float_eq`, `single_eq`: CompCert4Lean's double (single) of a word has the word as its bits;
* `isNaN_word64`, `isNaN_word32`: our NaN test of a word is the NaN test of its unpacked pattern;
* `isNaN_float64`, `isNaN_float32`: so is CompCert4Lean's NaN test of the float with those bits.

**Operations.** Each of the following theorems says that one of our floating-point operations is
CompCert4Lean's, as `CertiLeanAsm.Cast` uses it. Each holds at every bit pattern, or every pair for
the binary operations, with NaNs, infinities and signed zeros included, so for all programs:
* `floatNeg`, `singleNeg`, `floatAbs`: negation at both widths and the absolute value of doubles
  (both sides flip or clear the sign bit, NaNs included);
* `floatAdd`, `floatSub`, `floatMul`, `floatDiv`, `singleAdd`, `singleSub`, `singleMul`,
  `singleDiv`: the four arithmetic operations at both widths, NaN results included.

They follow from these lemmas:
* `binary64`, `binary32`: for every operation `op` of Lean's model on unpacked floats and every pair
  of patterns, our binary operation of `op` is CompCert4Lean's `finishBinary` of its model operation
  of `op`;
* `quiet64`, `quiet32`: at every NaN pattern, our quieting is CompCert4Lean's `unop_nan`;
* `binop_nan64_left`, `binop_nan64_right`, `binop_nan32_left`, `binop_nan32_right`:
  CompCert4Lean's NaN of two operands is the quieted first operand when that one is a NaN, and the
  quieted second operand otherwise (the x86-64 choice of NaN);
* `model64`, `model32`: at a pattern that is not a NaN, our float unpacks to the unpacked pattern.

No premises beyond the hypotheses written in the statements.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack pack packComponents unpackSign unpackExponent
  unpackMantissa Sign)

section Model

variable {spec : Format}

/-- The sign that `Sign.ofBitVec` reads from a bit has that bit. -/
theorem sign_ofBitVec (s : BitVec 1) : (Sign.ofBitVec s).toBitVec = s := by
  unfold Sign.ofBitVec
  split
  · subst_vars; rfl
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    have := s.isLt
    have : s.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp [Sign.toBitVec]; omega

/-- Every bit pattern of every format is its sign, exponent and mantissa fields put together. -/
theorem fields (b : BitVec spec.numBits) :
    unpackSign b ++ unpackExponent b ++ unpackMantissa b = b := by
  ext i hi
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.getElem_append]
  split <;> (try split) <;> simp only [BitVec.getElem_extractLsb']
  all_goals
    rw [BitVec.getLsbD_eq_getElem (by simp only [Format.numBits]; omega)]
    try (congr 1; omega)

/-- The NaN test of the unpacked bit pattern `b` is the test of its fields: the exponent field is
all ones and the mantissa field is not zero, for every format and every bit pattern. -/
theorem isNaN_unpack (b : BitVec spec.numBits) :
    (unpack spec b).isNaN = (unpackExponent b == -1#_ && unpackMantissa b != 0#_) := by
  unfold unpack
  simp only
  split <;> rename_i he
  · split <;> rename_i hm <;> simp [he, hm, UnpackedFloat.isNaN]
  · split
    · split <;> simp_all [UnpackedFloat.isNaN]
    · simp_all [UnpackedFloat.isNaN]

/-- The NaN test of the unpacked bit pattern `b`, on the value of `b`, for every format. -/
theorem isNaN_toNat (b : BitVec spec.numBits) :
    (unpack spec b).isNaN =
      (b.toNat / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits ==
          2 ^ spec.exponentBits - 1 &&
        b.toNat % 2 ^ spec.mantissaBitsWithoutImplicit != 0) := by
  rw [isNaN_unpack]
  congr 1 <;> rw [Bool.eq_iff_iff] <;>
    simp [beq_iff_eq, ← BitVec.toNat_inj, unpackExponent, Nat.shiftRight_eq_div_pow,
      BitVec.neg_one_eq_allOnes]

/-- `pack` inverts `unpack` on every bit pattern of every format that does not unpack to the
NaN. -/
theorem pack_unpack {b : BitVec spec.numBits} (h : (unpack spec b).isNaN = false) :
    pack spec (unpack spec b) = b := by
  rw [isNaN_unpack] at h
  conv => rhs; rw [← fields b]
  unfold unpack
  simp only
  split
  · rename_i he
    split
    · rename_i hm
      simp only [pack, Float.Model.UnpackedFloat.packedInfinity, packComponents, he, hm,
        sign_ofBitVec]
      rfl
    · rename_i hm
      simp [he, hm] at h
  · rename_i he1
    split
    · rename_i he
      split
      · rename_i hm
        simp only [pack, Float.Model.UnpackedFloat.packedZero, packComponents, he, hm,
          sign_ofBitVec]
        rfl
      · rename_i hm
        simp only [pack]
        have hne : (unpackMantissa b).toNat ≠ 0 := fun h0 =>
          hm (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hlog : (unpackMantissa b).toNat.log2 < spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_lt hne).2 (unpackMantissa b).isLt
        have hE : 2 ^ 2 ≤ 2 ^ spec.exponentBits := Nat.pow_le_pow_right (by decide) spec.he
        rw [he]
        split
        · rename_i hc
          simp at hc
          omega
        · split
          · rename_i hc
            unfold Format.mantissaBits at hc
            omega
          · simp only [packComponents, sign_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rename_i he0
      simp only [pack]
      have hlt : (unpackExponent b).toNat < 2 ^ spec.exponentBits := (unpackExponent b).isLt
      have h1 : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := fun h' =>
        he1 (BitVec.eq_of_toNat_eq (by simp [h', BitVec.neg_one_eq_allOnes]))
      have hm : (unpackMantissa b).toNat < 2 ^ spec.mantissaBitsWithoutImplicit :=
        (unpackMantissa b).isLt
      have hmant : (1#1 ++ unpackMantissa b).toNat =
          2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hm]
        simp [Nat.shiftLeft_eq]
      have hlog : (1#1 ++ unpackMantissa b).toNat.log2 + 1 = spec.mantissaBits := by
        have hp := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit
        have h2 : (2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat).log2 =
            spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_eq_iff (by omega)).mpr ⟨Nat.le_add_right _ _, by rw [Nat.pow_succ]; omega⟩
        rw [hmant, h2]; unfold Format.mantissaBits; omega
      simp only [Int.add_assoc, Int.sub_add_cancel, Int.toNat_natCast]
      split
      · omega
      · simp only [packComponents, sign_ofBitVec, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hmant, Nat.add_mod_left, Nat.mod_eq_of_lt hm]

/-- A bit pattern of every format unpacks to the NaN exactly when its `and` with the exponent mask
(the pattern whose exponent field is all ones and whose other fields are zero) is that mask and
its `and` with the fraction mask (the mantissa field all ones, the others zero) is not zero. -/
theorem isNaN_masks (b : BitVec spec.numBits) :
    decide ((b &&& (0#1 ++ BitVec.allOnes spec.exponentBits ++ 0#spec.mantissaBitsWithoutImplicit))
        = 0#1 ++ BitVec.allOnes spec.exponentBits ++ 0#spec.mantissaBitsWithoutImplicit ∧
      (b &&& (0#1 ++ 0#spec.exponentBits ++ BitVec.allOnes spec.mantissaBitsWithoutImplicit)) ≠ 0) =
      (unpack spec b).isNaN := by
  rw [isNaN_unpack]
  conv => lhs; rw [← fields b]
  simp only [BitVec.and_append, BitVec.and_zero, BitVec.and_allOnes, BitVec.append_left_inj,
    BitVec.append_right_inj, BitVec.neg_one_eq_allOnes]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    ← BitVec.toNat_inj, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft,
    Nat.zero_or]
  simp

end Model

section Words

open CertiLean.CompCert.V318.Concrete

/-- The double of a bit pattern has that pattern as its bits. -/
theorem float_eq (b : UInt64) : Translate.float b = ⟨b.toBitVec⟩ :=
  CompCert4Lean.Lib.Floats.float.ext (BitVec.eq_of_toNat_eq (Words.val_word (w := 64) b.toBitVec))

/-- The single of a bit pattern has that pattern as its bits. -/
theorem single_eq (b : UInt32) : Translate.single b = ⟨b.toBitVec⟩ :=
  CompCert4Lean.Lib.Floats.float32.ext (BitVec.eq_of_toNat_eq (Words.val_word (w := 32) b.toBitVec))

/-- Our NaN test of a binary64 word is the NaN test of its unpacked bit pattern. -/
theorem isNaN_word64 (v : UInt64) :
    FloatFormat.isNaN v = (unpack .binary64 v.toBitVec).isNaN := by
  rw [← isNaN_masks]
  unfold FloatFormat.isNaN
  simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and]
  rfl

/-- Our NaN test of a binary32 word is the NaN test of its unpacked bit pattern. -/
theorem isNaN_word32 (v : UInt32) :
    FloatFormat.isNaN v = (unpack .binary32 v.toBitVec).isNaN := by
  rw [← isNaN_masks]
  unfold FloatFormat.isNaN
  simp only [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
  rfl

/-- CompCert4Lean's NaN test of a double is the NaN test of its unpacked bits. -/
theorem isNaN_float64 (b : BitVec 64) :
    (private% CompCert4Lean.Lib.Floats.isNaN64) ⟨b⟩ = (unpack .binary64 b).isNaN :=
  (isNaN_toNat (spec := .binary64) b).symm

/-- CompCert4Lean's NaN test of a single is the NaN test of its unpacked bits. -/
theorem isNaN_float32 (b : BitVec 32) :
    (private% CompCert4Lean.Lib.Floats.isNaN32) ⟨b⟩ = (unpack .binary32 b).isNaN :=
  (isNaN_toNat (spec := .binary32) b).symm

end Words

section Ops

open CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib
open Translate (float single)

/-- Negation of doubles agrees, at every bit pattern (NaNs included: both flip the sign bit). -/
theorem floatNeg : ∀ b, float (FloatFormat.neg b) = Floats.Float.neg (float b) := fun b => by
  rw [float_eq, float_eq]; rfl

/-- Negation of singles agrees, at every bit pattern (NaNs included: both flip the sign bit). -/
theorem singleNeg : ∀ b, single (FloatFormat.neg b) = Floats.Float32.neg (single b) := fun b => by
  rw [single_eq, single_eq]; rfl

/-- The absolute value of doubles agrees, at every bit pattern (NaNs included: both clear the sign
bit). -/
theorem floatAbs : ∀ b, float (Binary64.abs b) = Floats.Float.abs (float b) := fun b => by
  rw [float_eq, float_eq]; rfl

private theorem finish64 (x y r : Floats.float) :
    (private% CompCert4Lean.Lib.Floats.Float.finishBinary) x y r =
      if (private% CompCert4Lean.Lib.Floats.isNaN64) x ||
          (private% CompCert4Lean.Lib.Floats.isNaN64) y then Floats.Float.binop_nan x y
      else if (private% CompCert4Lean.Lib.Floats.isNaN64) r then Floats.default_nan_64 else r :=
  rfl

private theorem finish32 (x y r : Floats.float32) :
    (private% CompCert4Lean.Lib.Floats.Float32.finishBinary) x y r =
      if (private% CompCert4Lean.Lib.Floats.isNaN32) x ||
          (private% CompCert4Lean.Lib.Floats.isNaN32) y then Floats.Float32.binop_nan x y
      else if (private% CompCert4Lean.Lib.Floats.isNaN32) r then Floats.default_nan_32 else r :=
  rfl

/-- CompCert4Lean's NaN of two doubles is the quieted first operand when that one is a NaN. -/
theorem binop_nan64_left {x : Floats.float} (y : Floats.float)
    (h : (private% CompCert4Lean.Lib.Floats.isNaN64) x = true) :
    Floats.Float.binop_nan x y = Floats.Float.unop_nan x := by
  simp [Floats.Float.binop_nan, Floats.Float.unop_nan, Floats.Float.cons_pl, h,
    CompCert4Lean.X86_64.Archi.choose_nan_64]

/-- CompCert4Lean's NaN of two doubles is the quieted second operand when the first one is not a
NaN. -/
theorem binop_nan64_right (x : Floats.float) {y : Floats.float}
    (h : (private% CompCert4Lean.Lib.Floats.isNaN64) x = false) :
    Floats.Float.binop_nan x y = Floats.Float.unop_nan y := by
  simp [Floats.Float.binop_nan, Floats.Float.unop_nan, Floats.Float.cons_pl, h]

/-- CompCert4Lean's NaN of two singles is the quieted first operand when that one is a NaN. -/
theorem binop_nan32_left {x : Floats.float32} (y : Floats.float32)
    (h : (private% CompCert4Lean.Lib.Floats.isNaN32) x = true) :
    Floats.Float32.binop_nan x y = Floats.Float32.unop_nan x := by
  simp [Floats.Float32.binop_nan, Floats.Float32.unop_nan, Floats.Float32.cons_pl, h,
    CompCert4Lean.X86_64.Archi.choose_nan_32]

/-- CompCert4Lean's NaN of two singles is the quieted second operand when the first one is not a
NaN. -/
theorem binop_nan32_right (x : Floats.float32) {y : Floats.float32}
    (h : (private% CompCert4Lean.Lib.Floats.isNaN32) x = false) :
    Floats.Float32.binop_nan x y = Floats.Float32.unop_nan y := by
  simp [Floats.Float32.binop_nan, Floats.Float32.unop_nan, Floats.Float32.cons_pl, h]

/-- Our quieting of a NaN double is CompCert4Lean's `unop_nan`, at every NaN bit pattern. -/
theorem quiet64 {v : UInt64} (h : (unpack .binary64 v.toBitVec).isNaN = true) :
    float (FloatFormat.quietNaN v) = Floats.Float.unop_nan (float v) := by
  have hn := h
  rw [isNaN_toNat] at hn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hn
  rw [float_eq, float_eq]
  apply Floats.float.ext
  simp only [Floats.Float.unop_nan, Floats.Float.cons_pl, isNaN_float64, h, ↓reduceIte,
    CompCert4Lean.X86_64.Archi.choose_nan_64]
  exact (private% CompCert4Lean.Lib.Floats.Sqrt.quiet_nan64_bits_worker) v.toBitVec
    (by have := hn.1; simp only [Format.binary64] at this ⊢; omega) hn.2

/-- Our quieting of a NaN single is CompCert4Lean's `unop_nan`, at every NaN bit pattern. -/
theorem quiet32 {v : UInt32} (h : (unpack .binary32 v.toBitVec).isNaN = true) :
    single (FloatFormat.quietNaN v) = Floats.Float32.unop_nan (single v) := by
  rw [single_eq, single_eq]
  apply Floats.float32.ext
  exact (private% CompCert4Lean.Lib.Floats.Sqrt.test_quiet) v.toBitVec
    ((isNaN_float32 _).trans h)

/-- At a pattern that is not a NaN, our double unpacks to the unpacked pattern. -/
theorem model64 {v : UInt64} (h : (unpack .binary64 v.toBitVec).isNaN = false) :
    (Binary64.model v).unpack = unpack .binary64 v.toBitVec :=
  congrArg (unpack .binary64) (pack_unpack h)

/-- At a pattern that is not a NaN, our single unpacks to the unpacked pattern. -/
theorem model32 {v : UInt32} (h : (unpack .binary32 v.toBitVec).isNaN = false) :
    (Binary32.model v).unpack = unpack .binary32 v.toBitVec :=
  congrArg (unpack .binary32) (pack_unpack h)

/-- **Binary operations of doubles agree**, for every operation `op` of Lean's float model on
unpacked values and every pair of bit patterns: our `FloatFormat.binary` of `op` is CompCert4Lean's
`finishBinary` of its `modelBinary64` of `op` (the first NaN operand quieted, else the result of
`op`, a NaN result replaced by the default NaN). -/
theorem binary64 (op : UnpackedFloat → UnpackedFloat → UnpackedFloat) (l r : UInt64) :
    float (FloatFormat.binary (fun x y => Float.Model.pack (op x.unpack y.unpack)) l r) =
      (private% CompCert4Lean.Lib.Floats.Float.finishBinary) (float l) (float r)
        ((private% CompCert4Lean.Lib.Floats.modelBinary64) op (float l) (float r)) := by
  rw [finish64]
  unfold FloatFormat.binary
  rw [float_eq l, float_eq r]
  simp only [isNaN_word64, isNaN_float64, FloatFormat.model]
  by_cases hl : (unpack .binary64 l.toBitVec).isNaN = true
  · simp only [hl, ↓reduceIte, Bool.true_or, binop_nan64_left _ ((isNaN_float64 _).trans hl)]
    rw [quiet64 hl, float_eq]
  · rw [Bool.not_eq_true] at hl
    by_cases hr : (unpack .binary64 r.toBitVec).isNaN = true
    · simp only [hl, hr, ↓reduceIte, Bool.false_or, Bool.false_eq_true,
        binop_nan64_right _ ((isNaN_float64 _).trans hl)]
      rw [quiet64 hr, float_eq]
    · rw [Bool.not_eq_true] at hr
      simp only [hl, hr, Bool.false_eq_true, ↓reduceIte, Bool.or_false, model64 hl, model64 hr]
      show float (if (unpack .binary64 (Float.Model.UnpackedFloat.pack .binary64
          (op (unpack .binary64 l.toBitVec) (unpack .binary64 r.toBitVec)))).isNaN then _ else _) =
        if (private% CompCert4Lean.Lib.Floats.isNaN64) ⟨Float.Model.UnpackedFloat.pack .binary64
          (op (unpack .binary64 l.toBitVec) (unpack .binary64 r.toBitVec))⟩ then _ else _
      rw [isNaN_float64]
      split
      · rw [float_eq]; decide
      · rw [float_eq]; rfl

/-- **Binary operations of singles agree**, for every operation `op` of Lean's float model on
unpacked values and every pair of bit patterns: our `FloatFormat.binary` of `op` is CompCert4Lean's
`finishBinary` of its `modelBinary32` of `op` (the first NaN operand quieted, else the result of
`op`, a NaN result replaced by the default NaN). -/
theorem binary32 (op : UnpackedFloat → UnpackedFloat → UnpackedFloat) (l r : UInt32) :
    single (FloatFormat.binary (fun x y => Float32.Model.pack (op x.unpack y.unpack)) l r) =
      (private% CompCert4Lean.Lib.Floats.Float32.finishBinary) (single l) (single r)
        ((private% CompCert4Lean.Lib.Floats.modelBinary32) op (single l) (single r)) := by
  rw [finish32]
  unfold FloatFormat.binary
  rw [single_eq l, single_eq r]
  simp only [isNaN_word32, isNaN_float32, FloatFormat.model]
  by_cases hl : (unpack .binary32 l.toBitVec).isNaN = true
  · simp only [hl, ↓reduceIte, Bool.true_or, binop_nan32_left _ ((isNaN_float32 _).trans hl)]
    rw [quiet32 hl, single_eq]
  · rw [Bool.not_eq_true] at hl
    by_cases hr : (unpack .binary32 r.toBitVec).isNaN = true
    · simp only [hl, hr, ↓reduceIte, Bool.false_or, Bool.false_eq_true,
        binop_nan32_right _ ((isNaN_float32 _).trans hl)]
      rw [quiet32 hr, single_eq]
    · rw [Bool.not_eq_true] at hr
      simp only [hl, hr, Bool.false_eq_true, ↓reduceIte, Bool.or_false, model32 hl, model32 hr]
      show single (if (unpack .binary32 (Float.Model.UnpackedFloat.pack .binary32
          (op (unpack .binary32 l.toBitVec) (unpack .binary32 r.toBitVec)))).isNaN then _ else _) =
        if (private% CompCert4Lean.Lib.Floats.isNaN32) ⟨Float.Model.UnpackedFloat.pack .binary32
          (op (unpack .binary32 l.toBitVec) (unpack .binary32 r.toBitVec))⟩ then _ else _
      rw [isNaN_float32]
      split
      · rw [single_eq]; decide
      · rw [single_eq]; rfl

/-- Addition of doubles agrees, at every pair of bit patterns. -/
theorem floatAdd : ∀ a b, float (FloatFormat.add a b) = Floats.Float.add (float a) (float b) :=
  binary64 (UnpackedFloat.add .binary64)

/-- Subtraction of doubles agrees, at every pair of bit patterns. -/
theorem floatSub : ∀ a b, float (FloatFormat.sub a b) = Floats.Float.sub (float a) (float b) :=
  binary64 (UnpackedFloat.sub .binary64)

/-- Multiplication of doubles agrees, at every pair of bit patterns. -/
theorem floatMul : ∀ a b, float (FloatFormat.mul a b) = Floats.Float.mul (float a) (float b) :=
  binary64 (UnpackedFloat.mul .binary64)

/-- Division of doubles agrees, at every pair of bit patterns. -/
theorem floatDiv : ∀ a b, float (FloatFormat.div a b) = Floats.Float.div (float a) (float b) :=
  binary64 (UnpackedFloat.div .binary64)

/-- Addition of singles agrees, at every pair of bit patterns. -/
theorem singleAdd : ∀ a b, single (FloatFormat.add a b) = Floats.Float32.add (single a) (single b)
    :=
  binary32 (UnpackedFloat.add .binary32)

/-- Subtraction of singles agrees, at every pair of bit patterns. -/
theorem singleSub : ∀ a b, single (FloatFormat.sub a b) = Floats.Float32.sub (single a) (single b)
    :=
  binary32 (UnpackedFloat.sub .binary32)

/-- Multiplication of singles agrees, at every pair of bit patterns. -/
theorem singleMul : ∀ a b, single (FloatFormat.mul a b) = Floats.Float32.mul (single a) (single b)
    :=
  binary32 (UnpackedFloat.mul .binary32)

/-- Division of singles agrees, at every pair of bit patterns. -/
theorem singleDiv : ∀ a b, single (FloatFormat.div a b) = Floats.Float32.div (single a) (single b)
    :=
  binary32 (UnpackedFloat.div .binary32)

end Ops

end CertiLean.IEEE
