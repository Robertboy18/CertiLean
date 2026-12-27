/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean

import all CertiLean

/-!
# What survives compilation of bubble sort?

`bubbleSort_correct` proves sortedness and preservation of elements in Lean.
`certilean` checks the generated C against the optimized code of both loops.
`CertiLeanExamples.BubbleSort.Correctness` combines those certificates with
the list ownership and execution proofs to transfer the property to C.
-/

@[expose] public section

namespace CertiLean.Examples.BubbleSort

/-- Compare adjacent values. Equal values stay in their original order. -/
def outOfOrder (a b : UInt32) : Bool := a > b

/-- Emit the smaller value and carry the larger one to the next comparison. -/
def bubblePass (a : UInt32) : List UInt32 → List UInt32
  | [] => [a]
  | b :: rest =>
    if outOfOrder a b then b :: bubblePass a rest
    else a :: bubblePass b rest

/-- Run one pass per input element. Each pass settles another value on the right. -/
def bubbleSort (xs : List UInt32) : List UInt32 :=
  xs.foldl (fun ys _ =>
    match ys with
    | [] => []
    | a :: rest => bubblePass a rest) xs

-- Check the generated C for the comparison, one pass and the full loop.
certilean outOfOrder
certilean bubblePass
certilean bubbleSort

open CertiLean.EndToEnd

/-- Whenever the left value is larger, the compiled comparison returns 1 (true). -/
theorem swapWhenLarger (a b : UInt32) (h : a > b) :
    Returns outOfOrder.certified.program outOfOrder.certified.function
      [.uint32 a, .uint32 b] (.uint8 1) := by
  certified_run
  simp [outOfOrder, h]
  rfl

/-- One pass through a nonempty prefix carries a maximum to its right edge.
The continuation equation lets us leave any already sorted suffix in place. -/
private theorem carryMax (a : UInt32) (xs : List UInt32) :
    ∃ front m, (front ++ [m]).Perm (a :: xs) ∧
      (∀ x ∈ a :: xs, x ≤ m) ∧
      ∀ tail, bubblePass a (xs ++ tail) = front ++ bubblePass m tail := by
  induction xs generalizing a with
  | nil => exact ⟨[], a, .refl _, by simp, by simp⟩
  | cons b xs ih =>
    -- Compare the adjacent pair, emit the smaller value and carry the larger one.
    have pair : ∃ lo hi, lo ≤ hi ∧ (lo :: hi :: xs).Perm (a :: b :: xs) ∧
        ∀ rest, bubblePass a (b :: rest) = lo :: bubblePass hi rest := by
      by_cases h : a > b
      · exact ⟨b, a, Nat.le_of_lt h, .swap a b xs, by simp [bubblePass, outOfOrder, h]⟩
      · exact ⟨a, b, UInt32.not_lt.mp h, .refl _, by simp [bubblePass, outOfOrder, h]⟩
    obtain ⟨lo, hi, ordered, perm, step⟩ := pair
    obtain ⟨front, m, kept, bound, eq⟩ := ih hi
    refine ⟨lo :: front, m, (kept.cons lo).trans perm, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp (perm.mem_iff.mpr hx) with rfl | h
      · exact UInt32.le_trans ordered (bound hi (by simp))
      · exact bound x h
    · intro tail
      rw [List.cons_append, step, eq, List.cons_append]

/-- Once the carry reaches a sorted suffix with no smaller elements, no swap occurs. -/
private theorem keepTail (xs : List UInt32) (sorted : xs.Pairwise (· ≤ ·))
    (a : UInt32) (bound : ∀ b ∈ xs, a ≤ b) :
    bubblePass a xs = a :: xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨least, rest⟩ := List.pairwise_cons.mp sorted
    have le := bound b (by simp)
    have h : ¬a > b := UInt32.not_lt.mpr le
    simp [bubblePass, outOfOrder, h, ih rest b least]

/-- The unsorted prefix has one element per pass left. A pass moves its maximum
to the front of the sorted suffix, preserving every element and its multiplicity. -/
private theorem finish (fuel front back : List UInt32)
    (len : front.length = fuel.length) (sorted : back.Pairwise (· ≤ ·))
    (bound : ∀ a ∈ front, ∀ b ∈ back, a ≤ b) :
    let result := fuel.foldl (fun ys _ =>
      match ys with
      | [] => []
      | a :: rest => bubblePass a rest) (front ++ back)
    result.Pairwise (· ≤ ·) ∧ result.Perm (front ++ back) := by
  induction fuel generalizing front back with
  | nil =>
    have : front = [] := by simpa using len
    subst front
    exact ⟨sorted, .refl _⟩
  | cons _ fuel ih =>
    cases front with
    | nil => simp at len
    | cons a xs =>
      obtain ⟨ys, m, kept, top, step⟩ := carryMax a xs
      have short : ys.length = fuel.length := by
        have := kept.length_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at this len
        omega
      have after := bound m (kept.mem_iff.mp (by simp))
      have before : ∀ x ∈ ys, ∀ y ∈ m :: back, x ≤ y := by
        intro x hx y hy
        have mem := kept.mem_iff.mp (List.mem_append_left [m] hx)
        rcases List.mem_cons.mp hy with rfl | hy
        · exact top x mem
        · exact bound x mem y hy
      have perm : (ys ++ m :: back).Perm ((a :: xs) ++ back) := by
        simpa using kept.append_right back
      obtain ⟨order, same⟩ := ih ys (m :: back) short
        (List.pairwise_cons.mpr ⟨after, sorted⟩) before
      simp only [List.foldl_cons, List.cons_append, step, keepTail back sorted m after]
      exact ⟨order, same.trans perm⟩

/-- Bubble sort orders every list of unsigned words and preserves duplicates. -/
theorem bubbleSort_correct (xs : List UInt32) :
    (bubbleSort xs).Pairwise (· ≤ ·) ∧ (bubbleSort xs).Perm xs := by
  simpa [bubbleSort] using finish xs xs [] rfl (by simp) (by simp)

#assert_axioms bubbleSort_correct swapWhenLarger
#assert_axioms bubbleSort.certified.refines bubblePass.certified.refines outOfOrder.certified.total

end CertiLean.Examples.BubbleSort
