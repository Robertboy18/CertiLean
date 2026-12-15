/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ArraySwapIfInBounds
import CertiLean.Runtime.Contract.ArrayPush

/-!
# The contracts of `lean_array_fswap` and `lean_array_swap` on literals

* The contract row of `Array.swap` gives `Contract.arraySwapEntry` alone, and that of
  `Array.swapIfInBounds` gives `Contract.arraySwapIfInBoundsEntry` alone.
* `swap_pair`: on the two-element literal of every two scalar objects `lean_box(p)` and
  `lean_box(q)`, built from every memory through the contracts of
  `lean_mk_empty_array_with_capacity` and `lean_array_push` (`Contract.arrayLiteral_exists`), the
  model `Contract.arraySwapModel` at the indices 0 and 1 gives a call that the rule admits, and
  the result represents the literal of `lean_box(q)` and `lean_box(p)`.
* `swapIfInBounds_pair`: on the same literal and every two indices below `2 ^ 63`, the model
  `Contract.arraySwapIfInBoundsModel` gives a call that the rule admits, and the result
  represents the list of `Array.swapIfInBounds` at these indices: the swapped literal when both
  are below 2, the literal itself otherwise.
-/

namespace CertiLeanTest.Runtime.ArraySwap

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset arrayRep valueRep arrayAllocationMemory)

example : contract_rows% [Array.swap] = [Contract.arraySwapEntry] := rfl

example : contract_rows% [Array.swapIfInBounds] = [Contract.arraySwapIfInBoundsEntry] := rfl

theorem swap_pair (memory : Memory.State) (p q : Nat) :
    ∃ allocated pushed result finalMemory,
      arrayAllocationMemory memory 2 = some allocated ∧
        Contract.ArrayPushes (.pointer memory.nextBlock Offset.zero)
          [.long (taggedWord p), .long (taggedWord q)] allocated pushed ∧
        Contract.ArraySwapInPlace [.pointer memory.nextBlock Offset.zero, .long (taggedWord 0),
          .long (taggedWord 1)] pushed result finalMemory ∧
        (arrayRep valueRep).holds finalMemory [.long (taggedWord q), .long (taggedWord p)]
          result := by
  obtain ⟨allocated, pushed, allocation, pushes, holds, -, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists memory [.long (taggedWord p), .long (taggedWord q)]
      (by simp [arrayDataOffset, UInt64.size]) (by simp; exact ⟨trivial, trivial⟩)
  simp only [List.length_cons, List.length_nil] at fields writable
  have slot : ∀ k (hk : k < 2), pushed.load .int64 memory.nextBlock
      ((arrayDataOffset + 8 * k : Nat) : Int) =
        some ([Value.long (taggedWord p), .long (taggedWord q)][k]'(by simpa using hk)) := by
    intro k hk
    obtain ⟨block, capacity, elements, same, -, length, slots, all⟩ := holds
    obtain rfl : memory.nextBlock = block := by simpa using same
    have element := all k (by simpa using hk) (by simp [length]; omega)
    rw [show ([Value.long (taggedWord p), .long (taggedWord q)][k]'(by simpa using hk)) =
      elements[k]'(by simp [length]; omega) from element.symm]
    exact slots k (by simp [length]; omega)
  obtain ⟨result, finalMemory, -, call⟩ :=
    Contract.arraySwap_model fields (by omega) (by omega) exclusive (slot 0 (by omega))
      (slot 1 (by omega)) trivial trivial (writable.2 0 (by omega)) (writable.2 1 (by omega))
  exact ⟨allocated, pushed, result, finalMemory, allocation, pushes, call,
    call.result_rep holds (by simp) (by simp) fun same => same⟩

theorem swapIfInBounds_pair (memory : Memory.State) (p q i j : Nat)
    (hi : i < CertiLean.Source.Model.bound) (hj : j < CertiLean.Source.Model.bound) :
    ∃ allocated pushed result finalMemory,
      arrayAllocationMemory memory 2 = some allocated ∧
        Contract.ArrayPushes (.pointer memory.nextBlock Offset.zero)
          [.long (taggedWord p), .long (taggedWord q)] allocated pushed ∧
        Contract.ArraySwapIfInBounds [.pointer memory.nextBlock Offset.zero,
          .long (taggedWord i), .long (taggedWord j)] pushed result finalMemory ∧
        (arrayRep valueRep).holds finalMemory
          ([Value.long (taggedWord p), .long (taggedWord q)].toArray.swapIfInBounds i j).toList
          result := by
  obtain ⟨allocated, pushed, allocation, pushes, holds, -, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists memory [.long (taggedWord p), .long (taggedWord q)]
      (by simp [arrayDataOffset, UInt64.size]) (by simp; exact ⟨trivial, trivial⟩)
  simp only [List.length_cons, List.length_nil] at fields writable
  have slot : ∀ k (hk : k < 2), pushed.load .int64 memory.nextBlock
      ((arrayDataOffset + 8 * k : Nat) : Int) =
        some ([Value.long (taggedWord p), .long (taggedWord q)][k]'(by simpa using hk)) := by
    intro k hk
    obtain ⟨block, capacity, elements, same, -, length, slots, all⟩ := holds
    obtain rfl : memory.nextBlock = block := by simpa using same
    have element := all k (by simpa using hk) (by simp [length]; omega)
    rw [show ([Value.long (taggedWord p), .long (taggedWord q)][k]'(by simpa using hk)) =
      elements[k]'(by simp [length]; omega) from element.symm]
    exact slots k (by simp [length]; omega)
  have canonical : ∀ k (hk : k < 2),
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        ([Value.long (taggedWord p), .long (taggedWord q)][k]'(by simpa using hk)) := by
    intro k hk
    match k, hk with
    | 0, _ => trivial
    | 1, _ => trivial
  obtain ⟨result, finalMemory, -, call⟩ :=
    Contract.arraySwapIfInBounds_model fields hi hj fun hi' hj' =>
      ⟨_, _, exclusive, slot i hi', slot j hj', canonical i hi', canonical j hj',
        writable.2 i hi', writable.2 j hj'⟩
  exact ⟨allocated, pushed, result, finalMemory, allocation, pushes, call,
    call.result_rep holds hi hj fun same => same⟩

end CertiLeanTest.Runtime.ArraySwap
