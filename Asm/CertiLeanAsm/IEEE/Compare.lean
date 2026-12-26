/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.IEEE.Decode

/-!
# IEEE floating point: the comparisons

At both widths and for every pair of bit patterns, CompCert4Lean's comparison of two floats
(Flocq's `SFcompare` of their decodings) is Lean's comparison of the unpacked patterns
(`UnpackedFloat.compare`), with Lean's orderings read as Rocq comparisons.
* `ofOrdering`: a Lean ordering as a Rocq comparison.
* `compare_toSF`: for every pair of unpacked floats, Flocq's `SFcompare` of their specification
  floats is `UnpackedFloat.compare` of them mapped by `ofOrdering` (none when either is the NaN).
* `unpack_model64`, `unpack_model32`: our float of every pattern unpacks to the unpacked pattern,
  a NaN pattern to the NaN.
* `compare64`, `compare32`: for every pair of patterns, CompCert4Lean's `compare` of the two floats
  is Lean's comparison of our floats of them, mapped by `ofOrdering`.

Each of the following theorems says that one of our floating-point operations is CompCert4Lean's, as
`CertiLeanAsm.Cast` uses it. Each holds for every comparison and every pair of patterns (every
pattern for the truth values), NaNs and signed zeros included, so for all programs:
* `floatCompare`, `singleCompare`: our six comparisons of doubles (singles) are CompCert4Lean's
  `cmp`;
* `floatTruth`, `singleTruth`: our truth value of a double (single) is CompCert4Lean's test that it
  does not compare equal to positive zero.

No premises.
-/

namespace CertiLean.IEEE

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (unpack Sign)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posOfNat posToNat intOfZ zOfInt intOfZ_zOfInt
  posToNat_posOfNat)
open CompCert4Lean.Flocq.IEEE754
open CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat (SFcompare zcompare posCompare)

local notation "RCmp" => CompCert4Lean.Foundation.Numbers.Rocq.Coq.comparison

/-- A Lean ordering as a Rocq comparison. -/
def ofOrdering : Ordering → RCmp
  | .lt => .Lt
  | .eq => .Eq
  | .gt => .Gt

section Order

private theorem zcmp (a b : Int) : zcompare (zOfInt a) (zOfInt b) = ofOrdering (compare a b) := by
  show (if intOfZ (zOfInt a) < intOfZ (zOfInt b) then .Lt
    else if intOfZ (zOfInt a) = intOfZ (zOfInt b) then .Eq else .Gt : RCmp) = _
  rw [intOfZ_zOfInt, intOfZ_zOfInt]
  by_cases h1 : a < b
  · simp [h1, ofOrdering, compare, compareOfLessAndEq]
  · by_cases h2 : a = b
    · simp [h2, ofOrdering, compare, compareOfLessAndEq]
    · simp [h1, h2, ofOrdering, compare, compareOfLessAndEq]

private theorem pcmp {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    posCompare .Eq (posOfNat m) (posOfNat n) = ofOrdering (compare m n) := by
  show (if posToNat (posOfNat m) < posToNat (posOfNat n) then .Lt
    else if posToNat (posOfNat m) = posToNat (posOfNat n) then .Eq else .Gt : RCmp) = _
  rw [posToNat_posOfNat hm, posToNat_posOfNat hn]
  by_cases h1 : m < n
  · simp [h1, ofOrdering, compare, compareOfLessAndEq]
  · by_cases h2 : m = n
    · simp [h2, ofOrdering, compare, compareOfLessAndEq]
    · simp [h1, h2, ofOrdering, compare, compareOfLessAndEq]

/-- **Comparisons agree on unpacked floats**: for every pair of unpacked floats, Flocq's
`SFcompare` of their specification floats is Lean's `UnpackedFloat.compare` of them, read as a
Rocq comparison. -/
theorem compare_toSF (x y : UnpackedFloat) :
    SFcompare (toSF x) (toSF y) = (x.compare y).map ofOrdering := by
  rcases x with s | _ | s | ⟨s, m, e, hm⟩ <;> rcases y with t | _ | t | ⟨t, n, f, hn⟩ <;>
    (try cases s) <;> (try cases t) <;> try rfl
  · rw [show (UnpackedFloat.finite .negative m e hm).compare (.finite .negative n f hn) =
      some ((compare e f).then (compare m n)).swap from rfl]
    simp only [toSF, SFcompare, zcmp, pcmp hm hn]
    cases compare e f <;> cases compare m n <;> rfl
  · rw [show (UnpackedFloat.finite .positive m e hm).compare (.finite .positive n f hn) =
      some ((compare e f).then (compare m n)) from rfl]
    simp only [toSF, SFcompare, zcmp, pcmp hm hn]
    cases compare e f <;> cases compare m n <;> rfl

end Order

section Words

open CertiLean.CompCert.V318.Concrete
open CompCert4Lean.Lib
open Translate (float single)
open Values (comparison)

private theorem nan_eq {x : UnpackedFloat} (h : x.isNaN = true) : x = .notANumber := by
  cases x <;> first | rfl | simp [UnpackedFloat.isNaN] at h

/-- Our double of every bit pattern unpacks to the unpacked pattern (a NaN pattern to the NaN). -/
theorem unpack_model64 (v : UInt64) :
    (Binary64.model v).unpack = unpack .binary64 v.toBitVec := by
  cases h : (unpack .binary64 v.toBitVec).isNaN
  · exact model64 h
  · show unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (unpack .binary64 v.toBitVec))).toBitVec = _
    rw [nan_eq h]; rfl

/-- Our single of every bit pattern unpacks to the unpacked pattern (a NaN pattern to the NaN). -/
theorem unpack_model32 (v : UInt32) :
    (Binary32.model v).unpack = unpack .binary32 v.toBitVec := by
  cases h : (unpack .binary32 v.toBitVec).isNaN
  · exact model32 h
  · show unpack .binary32 (UInt32.ofBitVec (UnpackedFloat.pack .binary32
      (unpack .binary32 v.toBitVec))).toBitVec = _
    rw [nan_eq h]; rfl

/-- CompCert4Lean's comparison of the doubles of two bit patterns is Lean's comparison of our
doubles of them, read as a Rocq comparison. -/
theorem compare64 (a b : UInt64) :
    Floats.Float.compare (float a) (float b) =
      ((Binary64.model a).unpack.compare (Binary64.model b).unpack).map ofOrdering := by
  have h : Binary.Bcompare ((private% CompCert4Lean.Lib.Floats.decode64) ⟨a.toBitVec⟩)
      ((private% CompCert4Lean.Lib.Floats.decode64) ⟨b.toBitVec⟩) =
      ((unpack .binary64 a.toBitVec).compare (unpack .binary64 b.toBitVec)).map ofOrdering := by
    rw [← compare_toSF, ← sf_decode64, ← sf_decode64]; rfl
  rw [float_eq, float_eq, unpack_model64, unpack_model64]
  unfold Floats.Float.compare
  rw [h]
  cases (unpack .binary64 a.toBitVec).compare (unpack .binary64 b.toBitVec) with
  | none => rfl
  | some o => cases o <;> rfl

/-- CompCert4Lean's comparison of the singles of two bit patterns is Lean's comparison of our
singles of them, read as a Rocq comparison. -/
theorem compare32 (a b : UInt32) :
    Floats.Float32.compare (single a) (single b) =
      ((Binary32.model a).unpack.compare (Binary32.model b).unpack).map ofOrdering := by
  have h : Binary.Bcompare ((private% CompCert4Lean.Lib.Floats.decode32) ⟨a.toBitVec⟩)
      ((private% CompCert4Lean.Lib.Floats.decode32) ⟨b.toBitVec⟩) =
      ((unpack .binary32 a.toBitVec).compare (unpack .binary32 b.toBitVec)).map ofOrdering := by
    rw [← compare_toSF, ← sf_decode32, ← sf_decode32]; rfl
  rw [single_eq, single_eq, unpack_model32, unpack_model32]
  unfold Floats.Float32.compare
  rw [h]
  cases (unpack .binary32 a.toBitVec).compare (unpack .binary32 b.toBitVec) with
  | none => rfl
  | some o => cases o <;> rfl

private theorem cmp_map (x : Option Ordering) :
    Floats.cmp_of_comparison .Ceq (x.map ofOrdering) = (x == some .eq) ∧
    Floats.cmp_of_comparison .Clt (x.map ofOrdering) = (x == some .lt) ∧
    Floats.cmp_of_comparison .Cle (x.map ofOrdering) = x.any (·.isLE) := by
  cases x with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some o => cases o <;> exact ⟨rfl, rfl, rfl⟩

private theorem base64 (a b : UInt64) :
    Floats.Float.cmp .Ceq (float a) (float b) = FloatFormat.equal a b ∧
    Floats.Float.cmp .Clt (float a) (float b) = FloatFormat.less a b ∧
    Floats.Float.cmp .Cle (float a) (float b) = FloatFormat.lessEqual a b := by
  unfold Floats.Float.cmp
  rw [compare64]
  exact cmp_map _

private theorem base32 (a b : UInt32) :
    Floats.Float32.cmp .Ceq (single a) (single b) = FloatFormat.equal a b ∧
    Floats.Float32.cmp .Clt (single a) (single b) = FloatFormat.less a b ∧
    Floats.Float32.cmp .Cle (single a) (single b) = FloatFormat.lessEqual a b := by
  unfold Floats.Float32.cmp
  rw [compare32]
  exact cmp_map _

/-- **The comparisons of doubles agree**, for each of the six comparisons and every pair of bit
patterns, NaNs and signed zeros included. -/
theorem floatCompare : ∀ c a b, Floats.Float.cmp (comparison c) (float a) (float b) =
    Scalar.compareFloat c a b := by
  intro c a b
  cases c with
  | equal => exact (base64 a b).1
  | notEqual => exact (Floats.Float.cmp_ne_eq _ _).trans (congrArg (!·) (base64 a b).1)
  | less => exact (base64 a b).2.1
  | lessEqual => exact (base64 a b).2.2
  | greater => exact (Floats.Float.cmp_swap .Clt _ _).trans (base64 b a).2.1
  | greaterEqual => exact (Floats.Float.cmp_swap .Cle _ _).trans (base64 b a).2.2

/-- **The comparisons of singles agree**, for each of the six comparisons and every pair of bit
patterns, NaNs and signed zeros included. -/
theorem singleCompare : ∀ c a b, Floats.Float32.cmp (comparison c) (single a) (single b) =
    Scalar.compareFloat c a b := by
  intro c a b
  cases c with
  | equal => exact (base32 a b).1
  | notEqual => exact (Floats.Float32.cmp_ne_eq _ _).trans (congrArg (!·) (base32 a b).1)
  | less => exact (base32 a b).2.1
  | lessEqual => exact (base32 a b).2.2
  | greater => exact (Floats.Float32.cmp_swap .Clt _ _).trans (base32 b a).2.1
  | greaterEqual => exact (Floats.Float32.cmp_swap .Cle _ _).trans (base32 b a).2.2

/-- **The truth values of doubles agree**, at every bit pattern: ours is CompCert4Lean's test that
the double does not compare equal to positive zero (so both zeros are false and NaNs true). -/
theorem floatTruth : ∀ b, FloatFormat.truth b = !Floats.Float.cmp .Ceq (float b) Floats.Float.zero
    :=
  fun b => by
    rw [show Floats.Float.zero = float 0 from (float_eq 0).symm]
    exact (congrArg (!·) (base64 b 0).1).symm

/-- **The truth values of singles agree**, at every bit pattern: ours is CompCert4Lean's test that
the single does not compare equal to positive zero (so both zeros are false and NaNs true). -/
theorem singleTruth :
    ∀ b, FloatFormat.truth b = !Floats.Float32.cmp .Ceq (single b) Floats.Float32.zero :=
  fun b => by
    rw [show Floats.Float32.zero = single 0 from (single_eq 0).symm]
    exact (congrArg (!·) (base32 b 0).1).symm

end Words

end CertiLean.IEEE
