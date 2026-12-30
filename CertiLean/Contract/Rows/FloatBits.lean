/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.LeanFloat32

/-!
# The tests and the bits of a float, on bit patterns

The runtime library (`object.cpp`) defines the exported functions of `Float` and `Float32` by the C
tests `isnan`, `isfinite` and `isinf` and by the bits of the argument. Here are these tests on the
bits, once for both formats, and the proofs that Lean's functions are these tests:

* `FloatFormat.isFinite` (`isfinite`), `FloatFormat.isInf` (`isinf`), beside `FloatFormat.isNaN`
  (`isnan`), and `FloatFormat.canonical`, which replaces every NaN by the quiet NaN without sign
  and payload and keeps every other bit pattern. `lean_float_to_bits` and `lean_float_of_bits`
  return it.
* For every bit pattern `v`, in the namespaces `Binary64` and `Binary32` (`float_bits_theorems`):
  `isNaN_ofBits`, `isFinite_ofBits` and `isInf_ofBits` (`(Float.ofBits v).isNaN` is
  `FloatFormat.isNaN v`, …), `toBits_ofBits` (`(Float.ofBits v).toBits` is
  `FloatFormat.canonical v`) and `ofBits_model` (`Float.ofBits` of the bits of a `Float.Model` is
  `Float.ofModel` of it).

They follow from two facts for every format: which bit patterns unpack to a NaN, an infinity or a
finite number (`LeanFloat.unpack_tests`), and that a mask of consecutive ones tests the field under
it (`LeanFloat.and_mask_eq_iff`, `LeanFloat.and_mask_eq_zero_iff`).
-/

@[expose] public section

open Float.Model Float.Model.UnpackedFloat

namespace CertiLean.CompCert.V318.Concrete.FloatFormat

variable {Word Model : Type} [FloatModel Model] [FloatFormat Word Model]
  [AndOp Word] [OrOp Word] [DecidableEq Word] [OfNat Word 0]

/-- `isfinite` on the bits: the exponent field is not all ones. -/
def isFinite (value : Word) : Bool :=
  decide ((value &&& exponentMask) ≠ exponentMask)

/-- `isinf` on the bits: the exponent field is all ones and the fraction is zero. -/
def isInf (value : Word) : Bool :=
  decide ((value &&& exponentMask) = exponentMask ∧ (value &&& fractionMask) = 0)

/-- The bits with every NaN replaced by one, the quiet NaN without sign and payload:
`0x7ff8000000000000` for a `double` and `0x7fc00000` for a `float`. -/
def canonical (value : Word) : Word :=
  if isNaN value then exponentMask ||| quietMask else value

end CertiLean.CompCert.V318.Concrete.FloatFormat

namespace CertiLean.Tactic.Header.LeanFloat

/-- A mask of ones at the bits from `p` to `p + k - 1` keeps itself exactly in the words whose
field there is all ones. -/
theorem and_mask_eq_iff {n p k : Nat} {v m : BitVec n}
    (mask : ∀ i < n, m.getLsbD i = decide (p ≤ i ∧ i < p + k)) (fits : p + k ≤ n) :
    v &&& m = m ↔ v.extractLsb' p k = -1#k := by
  rw [BitVec.neg_one_eq_allOnes]
  constructor
  · intro same
    ext j hj
    have bit := congrArg (·.getLsbD (p + j)) same
    simp only [BitVec.getLsbD_and, mask (p + j) (by omega)] at bit
    rw [BitVec.getElem_extractLsb', BitVec.getElem_allOnes]
    simpa [hj] using bit
  · intro ones
    ext i hi
    rw [BitVec.getElem_and, ← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      mask i hi]
    by_cases inside : p ≤ i ∧ i < p + k
    · have bit := congrArg (·.getLsbD (i - p)) ones
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes] at bit
      rw [show p + (i - p) = i by omega] at bit
      simp only [show i - p < k by omega, decide_true, Bool.true_and] at bit
      simp [bit]
    · simp [inside]

/-- A mask of ones at the bits from `p` to `p + k - 1` gives zero exactly in the words whose field
there is zero. -/
theorem and_mask_eq_zero_iff {n p k : Nat} {v m : BitVec n}
    (mask : ∀ i < n, m.getLsbD i = decide (p ≤ i ∧ i < p + k)) (fits : p + k ≤ n) :
    v &&& m = 0#n ↔ v.extractLsb' p k = 0#k := by
  constructor
  · intro zero
    ext j hj
    have bit := congrArg (·.getLsbD (p + j)) zero
    simp only [BitVec.getLsbD_and, mask (p + j) (by omega), BitVec.getLsbD_zero] at bit
    rw [BitVec.getElem_extractLsb', BitVec.getElem_zero]
    simpa [hj] using bit
  · intro zero
    ext i hi
    rw [BitVec.getElem_and, ← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      mask i hi, BitVec.getElem_zero]
    by_cases inside : p ≤ i ∧ i < p + k
    · have bit := congrArg (·.getLsbD (i - p)) zero
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero] at bit
      rw [show p + (i - p) = i by omega] at bit
      simp only [show i - p < k by omega, decide_true, Bool.true_and] at bit
      simp [bit]
    · simp [inside]

/-- The class of the unpacked float of a bit pattern of any format, from its fields. -/
theorem unpack_tests {spec : Format} (b : BitVec spec.numBits) :
    (UnpackedFloat.unpack spec b).isNaN =
        decide (unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_) ∧
      (UnpackedFloat.unpack spec b).isFinite = decide (unpackExponent b ≠ -1#_) ∧
      (UnpackedFloat.unpack spec b).isInf =
        decide (unpackExponent b = -1#_ ∧ unpackMantissa b = 0#_) := by
  unfold UnpackedFloat.unpack
  simp only
  by_cases ones : unpackExponent b = -1#_
  · by_cases zero : unpackMantissa b = 0#_ <;>
      simp [ones, zero, UnpackedFloat.isNaN, UnpackedFloat.isFinite, UnpackedFloat.isInf]
  · simp only [ite_eq_right ones]
    split
    · split <;> simp [ones, UnpackedFloat.isNaN, UnpackedFloat.isFinite, UnpackedFloat.isInf]
    · simp [ones, UnpackedFloat.isNaN, UnpackedFloat.isFinite, UnpackedFloat.isInf]

end CertiLean.Tactic.Header.LeanFloat

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

set_option hygiene false in
/-- `float_bits_theorems L M F spec U W p k` declares the theorems of the module docstring for the
float type `F` with the model `M`, whose lemmas are in the namespace `L`, the format `spec`, the
unsigned type `U`, the word type `W`, and the widths `p` and `k` of the fraction and of the exponent.
It runs in the namespace of the masks (`Binary64` or `Binary32`). -/
elab "float_bits_theorems " L:ident M:ident F:ident spec:ident U:ident W:ident p:num k:num :
    command => do
  let lemma := nsIdent (mkIdent `CertiLean.Tactic.Header.LeanFloat)
  let ofBits := nsIdent F "ofBits"
  let cmds : Array Command := #[
    ← `(
    /-- The exponent test on the bits is the test of the exponent field. -/
    theorem exponent_iff (v : $W) : v &&& exponentMask = exponentMask ↔
        unpackExponent (spec := $spec) v.toBitVec = -1#_ := by
      rw [← $(nsIdent U "toBitVec_inj"):ident, $(nsIdent U "toBitVec_and"):ident]
      exact $(lemma "and_mask_eq_iff") (p := $p) (k := $k) (by decide) (by decide)),
    ← `(
    /-- The fraction test on the bits is the test of the mantissa field. -/
    theorem fraction_iff (v : $W) : v &&& fractionMask = 0 ↔
        unpackMantissa (spec := $spec) v.toBitVec = 0#_ := by
      rw [← $(nsIdent U "toBitVec_inj"):ident, $(nsIdent U "toBitVec_and"):ident]
      exact $(lemma "and_mask_eq_zero_iff") (p := 0) (k := $p) (by decide) (by decide)),
    ← `(
    /-- The model that `ofBits` reads from the bits unpacks to the unpacked bits. -/
    theorem unpack_ofBits (v : $W) :
        ($(nsIdent M "ofBits") v).unpack = UnpackedFloat.unpack $spec v.toBitVec := by
      show UnpackedFloat.unpack $spec (UnpackedFloat.pack $spec
        (UnpackedFloat.unpack $spec v.toBitVec)) = _
      by_cases nan : UnpackedFloat.unpack $spec v.toBitVec = .notANumber
      · rw [nan]; rfl
      · rw [$(lemma "pack_unpack"):ident ($(lemma "valid_of_unpack_ne") nan)]),
    ← `(
    $(docComment s!"`{F.getId}.isNaN` is the test `isnan` on the bits."):docComment
    theorem isNaN_ofBits (v : $W) : ($ofBits v).isNaN = FloatFormat.isNaN v := by
      show ($(nsIdent M "ofBits") v).unpack.isNaN = _
      rw [unpack_ofBits, ($(lemma "unpack_tests") _).1]
      exact decide_eq_decide.2 (and_congr (exponent_iff v).symm (not_congr (fraction_iff v).symm))),
    ← `(
    $(docComment s!"`{F.getId}.isFinite` is the test `isfinite` on the bits."):docComment
    theorem isFinite_ofBits (v : $W) : ($ofBits v).isFinite = FloatFormat.isFinite v := by
      show ($(nsIdent M "ofBits") v).unpack.isFinite = _
      rw [unpack_ofBits, ($(lemma "unpack_tests") _).2.1]
      exact decide_eq_decide.2 (not_congr (exponent_iff v).symm)),
    ← `(
    $(docComment s!"`{F.getId}.isInf` is the test `isinf` on the bits."):docComment
    theorem isInf_ofBits (v : $W) : ($ofBits v).isInf = FloatFormat.isInf v := by
      show ($(nsIdent M "ofBits") v).unpack.isInf = _
      rw [unpack_ofBits, ($(lemma "unpack_tests") _).2.2]
      exact decide_eq_decide.2 (and_congr (exponent_iff v).symm (fraction_iff v).symm)),
    ← `(
    $(docComment s!"The bits of the float that `{F.getId}.ofBits` reads: every NaN becomes the \
      canonical one, and every other bit pattern stays."):docComment
    theorem toBits_ofBits (v : $W) : ($ofBits v).toBits = FloatFormat.canonical v := by
      show $(nsIdent U "ofBitVec") (UnpackedFloat.pack $spec
        (UnpackedFloat.unpack $spec v.toBitVec)) = _
      unfold FloatFormat.canonical
      split
      · rename_i nan
        rw [unpack_of_isNaN nan]
        decide
      · rename_i number
        have valid : UnpackedFloat.unpack $spec v.toBitVec ≠ .notANumber := fun nan => by
          apply number
          rw [← isNaN_ofBits]
          show ($(nsIdent M "ofBits") v).unpack.isNaN = true
          rw [unpack_ofBits, nan]
          rfl
        rw [$(lemma "pack_unpack"):ident ($(lemma "valid_of_unpack_ne") valid)]),
    ← `(
    $(docComment s!"The float of a model is what `{F.getId}.ofBits` reads from the bits of the \
      model."):docComment
    theorem ofBits_model (m : $M) : $ofBits m.toBits = $(nsIdent F "ofModel") m :=
      congrArg $(nsIdent F "ofModel") ($(nsIdent L "model_ofBits_toBits") m))]
  for cmd in cmds do elabCommand cmd

end CertiLean.Tactic.Header.Generate

namespace CertiLean.CompCert.V318.Concrete

namespace Binary64

float_bits_theorems CertiLean.Tactic.Header.LeanFloat Float.Model Float Format.binary64 UInt64 Word
  52 11

end Binary64

namespace Binary32

float_bits_theorems CertiLean.Tactic.Header.LeanFloat32 Float32.Model Float32 Format.binary32 UInt32
  Word32.Word 23 8

end Binary32

end CertiLean.CompCert.V318.Concrete
