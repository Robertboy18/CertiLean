/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Source.Claim.NumberCall

/-!
# Existence and values of number steps

The operations take a step on every represented input in their domain.
The negative successor consumes a reference. No other operation drops an input.
-/

@[expose] public section

open CertiLean.Runtime

namespace CertiLean.Source.Model.NumberOp

variable {s : State} {v : Value}

/-- Counting the zero bits of a natural number returns a natural number even when the count needs a
new MPZ. -/
theorem natTrailingZeros_step {n : Nat} (inv : Inv s) (arg : NatRep s n v)
    (fits : n.trailingZeros < 2 ^ 64) :
    ∃ t r, Step .natTrailingZeros [v] s t r ∧ NatRep t n.trailingZeros r ∧ Inv t := by
  obtain ⟨t, r, eval⟩ := natLiteral_exists s n.trailingZeros
  obtain ⟨rep, -, kept, -⟩ := natLiteral_frame inv eval
  exact ⟨t, r, ⟨n, v, rfl, arg, fits, eval⟩, rep, kept⟩

/-- Counting the zero bits of an integer returns a natural number even when the count needs a new
MPZ. -/
theorem trailingZeros_step {i : Int} (inv : Inv s) (arg : IntRep s i v)
    (fits : i.trailingZeros < 2 ^ 64) :
    ∃ t r, Step .trailingZeros [v] s t r ∧ NatRep t i.trailingZeros r ∧ Inv t := by
  obtain ⟨t, r, eval⟩ := natLiteral_exists s i.trailingZeros
  obtain ⟨rep, -, kept, -⟩ := natLiteral_frame inv eval
  exact ⟨t, r, ⟨i, v, rfl, arg, fits, eval⟩, rep, kept⟩

/-- Conversion preserves the signed interpretation of all input bits, at every width. -/
theorem toInt_step {kind : Source.ScalarKind} (inv : Inv s) (w : kind.Word) :
    ∃ t r, Step (.toInt kind) [.scalar (kind.scalar w)] s t r ∧ IntRep t (signedInt kind w) r ∧
      Inv t := by
  obtain ⟨t, r, result⟩ := IntResult.exists s (signedInt kind w)
  obtain ⟨rep, -, kept, -⟩ := IntResult.frame inv result
  exact ⟨t, r, ⟨w, rfl, result⟩, rep, kept⟩

/-- The heap case of the negative successor releases one reference to the old MPZ
before representing the result. Its payload has no child objects. -/
theorem negSucc_step {n : Nat} {limits : RuntimeLimits} (valid : State.WellFormed limits s)
    (arg : NatRep s n v) :
    ∃ t r, Step .negSucc [v] s t r ∧ IntRep t (Int.negSucc n) r ∧ Inv t := by
  have drop : ∃ k, ReferenceDecrement v 1 true false none s k := by
    rcases arg with ⟨_, rfl⟩ | ⟨_, a, o, rfl, found, value⟩
    · exact ⟨s, .taggedChecked _ _ rfl _⟩
    · exact ReferenceDecrement.leaf_exists found (by rw [value]; rfl)
        (valid.validObjects _ _ found).1
  obtain ⟨k, release⟩ := drop
  obtain ⟨t, r, result⟩ := IntResult.exists k (Int.negSucc n)
  obtain ⟨rep, -, kept, -⟩ := IntResult.frame (release.preserves_heapBelowNext valid.heapBelowNext) result
  exact ⟨t, r, ⟨n, v, k, rfl, arg, release, result⟩, rep, kept⟩

/-- For every proof argument, a conversion with a bound returns a machine word and keeps the heap. -/
theorem ofNatLT_step {w : BoundedWord} {n : Nat} (arg : NatRep s n v) (bound : w.Bound n)
    (proof : Value) :
    Step (.ofNatLT w) [v, proof] s s (.scalar (w.kind.scalar (w.value n bound))) :=
  ⟨n, v, proof, rfl, arg, bound, rfl, rfl⟩

/-- Every pair of hashes has a mix, and the heap is kept. -/
theorem mixHash_step (w : HashWord) (a b : w.kind.Word) :
    Step (.mixHash w) [w.scalar a, w.scalar b] s s (w.scalar (w.mix a b)) :=
  ⟨a, b, rfl, rfl, rfl⟩

end CertiLean.Source.Model.NumberOp
