/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Nat.Scalar
public import CertiLean.Contract.Number

/-!
# Scalar branches of the unary integer contracts

`lean_nat_trailing_zeros` counts the low zero bits of the unboxed word, returning zero on the zero
word. `lean_int_trailing_zeros` first casts a signed scalar to `size_t`. The cast preserves the count
for every width large enough to represent the magnitude.
`negativeFast` checks the nonallocating case of `lean_int_neg_succ_of_nat`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number

open CertiLean.Source.Model (IntSmall intPayload)

/-- Divisibility by any power of two up to the width survives taking the
unsigned remainder. Thus negative scalars and positive scalars use the same
word operation. -/
theorem trailingZeros_unsigned {i : Int} {w : Nat} (fits : i.natAbs < 2 ^ w) :
    (i % 2 ^ w).trailingZeros = i.trailingZeros := by
  by_cases zero : i = 0
  · simp [zero]
  have pow (a b : Nat) (le : a ≤ b) : (2 : Int) ^ a ∣ 2 ^ b := by
    refine ⟨2 ^ (b - a), ?_⟩
    rw [← Int.pow_add, Nat.add_sub_of_le le]
  have same {k : Nat} (le : k ≤ w) : (2 : Int) ^ k ∣ i % 2 ^ w ↔ (2 : Int) ^ k ∣ i := by
    have d : (2 : Int) ^ k ∣ 2 ^ w * (i / 2 ^ w) := Int.dvd_mul_of_dvd_left (pow k w le)
    exact (Int.dvd_add_left (b := i % 2 ^ w) d).symm.trans
      (by rw [Int.emod_add_mul_ediv])
  have lt : i.trailingZeros < w :=
    Nat.trailingZeros_lt_of_lt_two_pow (by omega) fits
  have nonzero : i % 2 ^ w ≠ 0 := by
    intro z
    apply Int.two_pow_trailingZeros_add_one_not_dvd zero
    apply (same lt).mp
    rw [z]
    exact Int.dvd_zero _
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact Int.two_pow_trailingZeros_add_one_not_dvd zero
      ((same lt).mp (Int.dvd_trans (pow _ _ h) (Int.two_pow_trailingZeros_dvd nonzero)))
  · apply Nat.le_of_not_gt
    intro h
    exact Int.two_pow_trailingZeros_add_one_not_dvd nonzero
      (Int.dvd_trans (pow _ _ h) ((same (Nat.le_of_lt lt)).mpr (Int.two_pow_trailingZeros_dvd zero)))

/-- On every tagged natural number the count of its word meets the contract and fits a tagged result.
The input memory is unchanged. -/
theorem natTrailing_model (ghost : MpzGhost) (m : Memory.State) {n : Nat} (small : n < 2 ^ 63) :
    trailing.Domain .nat ghost m [.long (taggedWord n)] n.trailingZeros ∧
      NatArith.Builds ghost m n.trailingZeros (.long (taggedWord n.trailingZeros)) m := by
  have lt : n.trailingZeros < 63 := by
    by_cases h : n = 0
    · rw [h]; decide
    exact Nat.trailingZeros_lt_of_lt_two_pow h small
  exact ⟨⟨_, n, rfl, congrArg (Option.map Int.ofNat) (MpzGhost.natOf_taggedWord ghost m small),
    Nat.lt_trans lt (by decide), rfl⟩, .inl ⟨Nat.lt_trans lt (by decide), rfl, rfl⟩⟩

/-- On every signed scalar the unsigned LP64 count meets the contract and
fits a tagged result. The input memory is unchanged. -/
theorem trailing_model (ghost : MpzGhost) (m : Memory.State) {i : Int} (small : IntSmall i) :
    let n := (i % 2 ^ 64).toNat.trailingZeros
    trailing.Domain .int ghost m [.long (taggedWord (intPayload i))] n ∧
      NatArith.Builds ghost m n (.long (taggedWord n)) m := by
  have fits : i.natAbs < 2 ^ 64 := by unfold IntSmall at small; omega
  have count : (i % 2 ^ 64).toNat.trailingZeros = i.trailingZeros := by
    have positive := Int.emod_nonneg i (show (2 : Int) ^ 64 ≠ 0 by decide)
    have eq : (i % 2 ^ 64).toNat = (i % 2 ^ 64).natAbs := by omega
    rw [eq, ← Int.trailingZeros_eq_natAbs, trailingZeros_unsigned fits]
  have lt : i.trailingZeros < 64 := by
    by_cases h : i = 0
    · rw [h]; decide
    exact Nat.trailingZeros_lt_of_lt_two_pow (by omega) fits
  dsimp only
  rw [count]
  exact ⟨⟨_, i, rfl, IntArith.intOf_tagged ghost m small, Nat.lt_trans lt (by decide), rfl⟩,
    .inl ⟨Nat.lt_trans lt (by decide), rfl, rfl⟩⟩

/-- The path of `lean_int_neg_succ_of_nat` on which the successor and the
signed conversion stay scalar. Neither `lean_dec` changes memory on this path. -/
def negativeFast : Value → Option Value
  | .long word =>
    let succ := (word >>> 1) + 1
    if succ.toNat < 2 ^ 31 then
      (IntArith.box (-IntArith.scalar (taggedWord succ.toNat))).map Value.long
    else none
  | _ => none

/-- Adding one to a tagged payload never overflows the unsigned word. The
intermediate positive integer must itself fit before negation can be inline. -/
theorem negativeFast_tagged {n : Nat} (small : n < Source.Model.bound) :
    negativeFast (.long (taggedWord n)) =
      if n + 1 < 2 ^ 31 then some (.long (taggedWord (intPayload (.negSucc n)))) else none := by
  have bound : Source.Model.bound = 2 ^ 63 := rfl
  have succ : ((taggedWord n >>> 1) + 1).toNat = n + 1 := by
    rw [UInt64.toNat_add, MpzGhost.taggedWord_shiftRight_toNat small]
    exact Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)
  simp only [negativeFast, succ]
  split
  · have fits : IntSmall ((n + 1 : Nat) : Int) := by unfold IntSmall; omega
    have payload : intPayload ((n + 1 : Nat) : Int) = n + 1 := by
      unfold intPayload
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rfl
    rw [← payload, IntArith.scalar_tagged fits, IntArith.box,
      ite_eq_left (by unfold IntSmall; omega)]
    rfl
  · rfl

/-- The scalar path returns the contract's signed result on every represented
input for which it succeeds, consuming no heap reference. -/
theorem negativeFast_model {ghost : MpzGhost} {m : Memory.State} {x result : Value} {n : Nat}
    (read : ghost.natOf m x = some n) (fast : negativeFast x = some result) :
    negative.Domain () ghost m [x] (Int.negSucc n) ∧
      IntArith.Returns ghost m (negativeEffect [x]) (.negSucc n) result m := by
  refine ⟨⟨x, n, rfl, read, rfl⟩, ?_⟩
  rcases NatCall.representation read with ⟨small, rfl⟩ | ⟨_, _, rfl⟩
  · rw [negativeFast_tagged small] at fast
    split at fast
    · exact .inl ⟨by unfold IntSmall; omega, (Option.some.inj fast).symm, rfl⟩
    · contradiction
  · contradiction

/-- The successful inline path satisfies the negative-successor contract itself:
the positive integer fits a tag, so no block is needed for the temporary. -/
theorem negativeFast_rule {ghost : MpzGhost} {m : Memory.State} {x result : Value} {n : Nat}
    (read : ghost.natOf m x = some n) (fast : negativeFast x = some result) :
    negative.Rule () ghost [x] m result m := by
  obtain ⟨domain, returns⟩ := negativeFast_model read fast
  refine ⟨_, domain, ?_⟩
  rcases NatCall.representation read with ⟨small, rfl⟩ | ⟨_, _, rfl⟩
  · rw [negativeFast_tagged small] at fast
    split at fast
    · refine ⟨m, .refl _, ?_, returns⟩
      unfold negativeFrontier
      exact (ite_eq_right fun pair => pair.1 (by unfold IntSmall; omega)).symm
    · contradiction
  · contradiction

/-- The scalar shortcut fails exactly when the positive intermediate needs
an MPZ. Negation brings its boundary value back into the tagged range.
For every larger input the result also needs an MPZ. -/
theorem negativeSlow_model {ghost : MpzGhost} {m : Memory.State} {x : Value} {n : Nat}
    (read : ghost.natOf m x = some n) (slow : negativeFast x = none) :
    negative.Domain () ghost m [x] (Int.negSucc n) ∧
      ¬IntSmall (↑(n + 1) : Int) ∧
      (IntSmall (Int.negSucc n) ↔ n + 1 = 2 ^ 31) := by
  have large : 2 ^ 31 ≤ n + 1 := by
    apply Nat.le_of_not_lt
    intro fits
    have small : n < Source.Model.bound :=
      Nat.lt_trans (Nat.lt_of_succ_lt fits) (by decide)
    rw [NatCall.tagged_of_small read small, negativeFast_tagged small, ite_eq_left fits] at slow
    contradiction
  exact ⟨⟨x, n, rfl, read, rfl⟩, by unfold IntSmall; omega, by unfold IntSmall; omega⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.Number
