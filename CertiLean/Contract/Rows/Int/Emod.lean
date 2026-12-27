/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.Arith

/-!
# `lean_int_emod` on small `Int`s: its word arithmetic

The 64-bit fast path of `lean_int_emod` (lean.h:2143-2156, Lean 4.37.0) on two scalar objects:

```c
int64_t n = lean_scalar_to_int64(a1);
int64_t d = lean_scalar_to_int64(a2);
if (d == 0) {
    return a1;
} else {
    int64_t r = n % d;
    if (r < 0)
        r = (d > 0) ? r + d : r - d;
    return lean_int64_to_int(r);
}
```

On the `int64_t` words `UInt64.ofNat (i % 2 ^ 64).toNat` of a small `a` and a small `b ≠ 0`
(`Source.Model.IntSmall`, as `Tactic.Header.IntArith.computes_intBinary_small`):

* `rem?_ofNat_emod`: the C remainder `n % d` (CompCert `mods`, `FixedWord.rem?` at `.signed`) is
  defined (`d` is not `0` and `n` is not `INT64_MIN`), and its signed value is `Int.tmod a b`;
* `emodCorrection_word`: the correction `r < 0 ? (0 < d ? r + d : r - d) : r` of that word is the
  word of `a % b`, for every `a`;
* `emodFastPath_word`: the two together, the word of `a % b` from the words of `a` and `b`;
* `emod_small`: `a % b` is small for every `a` and every small `b ≠ 0`, so `lean_int64_to_int`
  boxes it (`computes_int64ToInt_small`);
* `emod_eq_tmod_correction`: `a % b` is `Int.tmod a b`, plus `b.natAbs` when that is negative, for
  every `a` and `b`;
* `tmod_bounds`: `|Int.tmod a b| < |b|` for every `a` and every `b ≠ 0`.

The branch `d == 0` returns `a1`, the scalar object of `a = a % 0` (`Int.emod_zero`). These are
word arithmetic for all small values, not a statement about C.

The test `d == 0` of the fast path and its constant `0`, on these words:

* `equal_zero_ofNat_emod`: the test `d == 0` (CompCert `Ceq` at `long`, against the `int`
  constant `0` converted to `int64_t`) on the word of a small `b` is `decide (b = 0)`;
* `toLong_zero`: that converted `0` is the word `Word64.zero` of `emodFastPath_word`.

The header row of `lean_int_emod`, with those of the other three division functions of lean.h, is
`computes_intDivision_small` (`Contract.Rows.Int.Division`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (IntSmall)

/-- `Int.emod` (`%`) is `Int.tmod` corrected by `b.natAbs` when `Int.tmod` is negative, for every
`a` and `b`: the step `if (r < 0) r = (d > 0) ? r + d : r - d;` of `lean_int_emod`. -/
theorem emod_eq_tmod_correction (a b : Int) :
    a % b = if a.tmod b < 0 then a.tmod b + b.natAbs else a.tmod b := by
  rw [Int.emod_eq_tmod]
  by_cases h : 0 ≤ a ∨ b ∣ a
  · have notNeg : ¬ a.tmod b < 0 := by
      rcases h with h | h
      · exact Int.not_lt.mpr (Int.tmod_nonneg b h)
      · rw [Int.tmod_eq_zero_of_dvd h]; exact Int.lt_irrefl 0
    rw [ite_eq_left h, ite_eq_right notNeg]
    omega
  · rw [ite_eq_right h]
    have negative : a < 0 := by
      have := (not_or.mp h).1
      omega
    have neg : a.tmod b < 0 := by
      have nonpos : a.tmod b ≤ 0 := by
        have := Int.tmod_nonneg b (a := -a) (by omega)
        rw [Int.neg_tmod] at this
        omega
      have nonzero : a.tmod b ≠ 0 := fun zero =>
        (not_or.mp h).2 (Int.dvd_of_tmod_eq_zero zero)
      omega
    rw [ite_eq_left neg]

/-- `|Int.tmod a b| < |b|` for every `a` and every `b ≠ 0`. -/
theorem tmod_bounds {a b : Int} (nonzero : b ≠ 0) :
    a.tmod b < b.natAbs ∧ -(b.natAbs : Int) < a.tmod b := by
  rcases Int.lt_or_gt_of_ne nonzero with negative | positive
  · have upper := Int.tmod_lt_of_pos a (b := -b) (by omega)
    have lower := Int.lt_tmod_of_pos a (b := -b) (by omega)
    rw [Int.tmod_neg] at upper lower
    omega
  · have upper := Int.tmod_lt_of_pos a positive
    have lower := Int.lt_tmod_of_pos a positive
    omega

/-- `a % b` is small for every `a` and every small `b ≠ 0`: `0 ≤ a % b < |b| ≤ 2 ^ 31`. -/
theorem emod_small {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    IntSmall (a % b) := by
  have nonneg := Int.emod_nonneg a nonzero
  have lt := Int.emod_lt a nonzero
  unfold IntSmall at *
  omega

/-- The `int64_t` remainder `n % d` (CompCert `mods`, `FixedWidth.signedRem?`) of the words of a
small `a` and a small `b ≠ 0` is defined (`d` is not `0`, `n` is not `INT64_MIN`), and its signed
value is `Int.tmod a b`. -/
private theorem signedRem?_ofNat_emod {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    FixedWidth.signedRem? (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec
        (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec =
      some ((UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec.srem
        (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec) ∧
    ((UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec.srem
      (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec).toInt = a.tmod b := by
  have first := toInt_ofNat_emod firstSmall
  have second := toInt_ofNat_emod secondSmall
  refine ⟨?_, by rw [BitVec.toInt_srem, first, second]⟩
  have notZero : (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec ≠ FixedWidth.zero 64 := by
    intro equal
    have zero : (FixedWidth.zero 64).toInt = 0 := by decide
    rw [equal, zero] at second
    exact nonzero second.symm
  have notMinimum : (UInt64.ofNat (a % 2 ^ 64).toNat).toBitVec ≠
      FixedWidth.repr 64 (FixedWidth.minSigned 64) := by
    intro equal
    have minimum : (FixedWidth.repr 64 (FixedWidth.minSigned 64)).toInt = -2 ^ 63 := by
      decide
    rw [equal, minimum] at first
    unfold IntSmall at firstSmall
    omega
  unfold FixedWidth.signedRem?
  rw [ite_eq_right notZero, ite_eq_right (fun both => notMinimum both.1)]
  rfl

/-- The correction `r < 0 ? (0 < d ? r + d : r - d) : r` of the bits `r` of `Int.tmod a b` is
the bits of the word of `a % b`, for every `a` and every small `b ≠ 0`. -/
private theorem emodCorrection_ofNat_emod {a b : Int} (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) {r : BitVec 64} (remainder : r.toInt = a.tmod b) :
    (if r.toInt < 0 then
      (if 0 < b then r + (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec
       else r - (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec)
     else r) = (UInt64.ofNat ((a % b) % 2 ^ 64).toNat).toBitVec := by
  have second := toInt_ofNat_emod secondSmall
  have result := toInt_ofNat_emod (emod_small (a := a) secondSmall nonzero)
  have bounds := tmod_bounds (a := a) nonzero
  have correction := emod_eq_tmod_correction a b
  unfold IntSmall at secondSmall
  apply BitVec.toInt_inj.mp
  rw [result, correction, remainder]
  by_cases negative : a.tmod b < 0
  · rw [ite_eq_left negative, ite_eq_left negative]
    by_cases positive : 0 < b
    · rw [ite_eq_left positive, BitVec.toInt_add, remainder, second]
      simp only [Int.bmod]
      split <;> omega
    · rw [ite_eq_right positive, BitVec.toInt_sub, remainder, second]
      simp only [Int.bmod]
      split <;> omega
  · rw [ite_eq_right negative, ite_eq_right negative]
    exact remainder

/-- **The remainder of `lean_int_emod` on small `Int`s.** The C remainder `n % d` of two
`int64_t` (`FixedWord.rem?` at `.signed`, the `.mod` case of `Scalar.evaluateWord`) of the words
of a small `a` and a small `b ≠ 0` is defined, and the signed value of its word is `Int.tmod a b`. -/
theorem rem?_ofNat_emod {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    ∃ r, FixedWord.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat)
        (UInt64.ofNat (b % 2 ^ 64).toNat) = some r ∧
      r.toBitVec.toInt = a.tmod b := by
  obtain ⟨defined, value⟩ := signedRem?_ofNat_emod firstSmall secondSmall nonzero
  refine ⟨_, ?_, value⟩
  unfold FixedWord.rem? FixedWidth.rem?
  dsimp only [FixedWord.toBits]
  rw [defined]
  rfl

/-- **The correction of `lean_int_emod` on small `Int`s**, at the words of the model
(`FixedWord.signedLess`, `FixedWord.add` and `FixedWord.sub`): on a word `r` whose signed value is
`Int.tmod a b`, `r < 0 ? (0 < d ? r + d : r - d) : r` is the word of `a % b`, for every `a` and
every small `b ≠ 0`. -/
theorem emodCorrection_word {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0)
    {r : UInt64} (remainder : r.toBitVec.toInt = a.tmod b) :
    (if FixedWord.signedLess r Word64.zero then
      (if FixedWord.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) then
        FixedWord.add r (UInt64.ofNat (b % 2 ^ 64).toNat)
       else FixedWord.sub r (UInt64.ofNat (b % 2 ^ 64).toNat))
     else r) = UInt64.ofNat ((a % b) % 2 ^ 64).toNat := by
  have second := toInt_ofNat_emod secondSmall
  have zero : (Word64.zero).toBitVec.toInt = 0 := by decide
  have rLess : FixedWord.signedLess r Word64.zero = decide (r.toBitVec.toInt < 0) := by
    unfold FixedWord.signedLess FixedWidth.signedLess
    dsimp only [FixedWord.toBits]
    rw [BitVec.slt_eq_decide, zero]
  have bLess : FixedWord.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) =
      decide (0 < b) := by
    unfold FixedWord.signedLess FixedWidth.signedLess
    dsimp only [FixedWord.toBits]
    rw [BitVec.slt_eq_decide, zero, second]
  apply UInt64.toBitVec_inj.mp
  rw [← emodCorrection_ofNat_emod secondSmall nonzero remainder, rLess, bLess]
  by_cases negative : r.toBitVec.toInt < 0
  · simp only [negative, decide_true, ite_true]
    by_cases positive : 0 < b
    · simp only [positive, decide_true, ite_true]
      rfl
    · simp only [positive, decide_false, Bool.false_eq_true, ite_false]
      rfl
  · simp only [negative, decide_false, Bool.false_eq_true, ite_false]

/-- **The fast path of `lean_int_emod` on small `Int`s**, at the words of the model: on the words
of a small `a` and a small `b ≠ 0`, the C remainder `n % d` is defined, and its correction
`r < 0 ? (0 < d ? r + d : r - d) : r` is the word of `a % b` (`rem?_ofNat_emod` and
`emodCorrection_word`). -/
theorem emodFastPath_word {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    ∃ r, FixedWord.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat)
        (UInt64.ofNat (b % 2 ^ 64).toNat) = some r ∧
      (if FixedWord.signedLess r Word64.zero then
        (if FixedWord.signedLess Word64.zero (UInt64.ofNat (b % 2 ^ 64).toNat) then
          FixedWord.add r (UInt64.ofNat (b % 2 ^ 64).toNat)
         else FixedWord.sub r (UInt64.ofNat (b % 2 ^ 64).toNat))
       else r) = UInt64.ofNat ((a % b) % 2 ^ 64).toNat := by
  obtain ⟨r, defined, value⟩ := rem?_ofNat_emod firstSmall secondSmall nonzero
  exact ⟨r, defined, emodCorrection_word secondSmall nonzero value⟩

/-- The `int64_t` word of a small `b` is equal (`==`, CompCert `Ceq` at `long`) to the `int`
constant `0` converted to `int64_t` exactly when `b = 0`: the test `d == 0` of
`lean_int_emod`. -/
theorem equal_zero_ofNat_emod {b : Int} (small : IntSmall b) :
    FixedWord.equal (UInt64.ofNat (b % 2 ^ 64).toNat) (Word32.toLong .signed (UInt32.ofNat 0)) =
      decide (b = 0) := by
  by_cases h : b = 0
  · subst h
    first | decide | rfl
  · rw [decide_eq_false h]
    have zero : (Word32.toLong .signed (UInt32.ofNat 0)).toBitVec = 0#64 := by
      first | decide | rfl
    have different : (UInt64.ofNat (b % 2 ^ 64).toNat).toBitVec ≠
        (Word32.toLong .signed (UInt32.ofNat 0)).toBitVec := fun same => by
      have value := toInt_ofNat_emod small
      rw [same, zero] at value
      first | (rw [BitVec.toInt_zero] at value; omega) | (simp at value; omega)
    unfold FixedWord.equal FixedWidth.equal
    dsimp only [FixedWord.toBits]
    first
      | exact beq_false_of_ne different
      | exact decide_eq_false different
      | simpa using different

/-- The `int` constant `0` converted to `int64_t` (`Word32.toLong`, as CompCert converts the `0`
of `r < 0` and `d > 0` at `long`) is the word `Word64.zero` of `emodFastPath_word`. -/
theorem toLong_zero : Word32.toLong .signed (UInt32.ofNat 0) = Word64.zero := by
  first | decide | rfl

end CertiLean.Tactic.Header.IntArith
