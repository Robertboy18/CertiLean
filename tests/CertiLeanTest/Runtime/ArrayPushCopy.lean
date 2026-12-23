/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.ArrayReplicate
import CertiLean.Tactic.Certify.ArrayPersistent.PushMemory

/-!
# The capacity of the copy that `lean_array_push` makes

`lean_array_push` of Lean 4.37 copies an array that is not exclusive into a larger one only when
its capacity is below twice its size plus one (`object.cpp`). `Contract.pushCapacity` is that
capacity.

* The capacities of the arrays that nine pushes in a row give, each on the persistent result of the
  one before, from the empty array on. These are the numbers that the runtime library of Lean 4.37
  gives (`lean_array_capacity` after each `lean_array_push`, on persistent arrays and on arrays with
  two references). The third push copies two elements out of six slots and keeps the six slots.
* `keepsSpare`: a closed instance of that push. After every memory there is a persistent array of
  two tagged elements and six slots, the contract admits a push on it, and the copy is an exclusive
  array of three elements and six slots.
-/

namespace CertiLeanTest.Runtime.ArrayPushCopy

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source.Claim
open CertiLean.Tactic.Certify.ArrayCall
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush

/-- The capacities after `n` pushes in a row, the last one first. -/
def capacities : Nat → List Nat
  | 0 => [0]
  | n + 1 => match capacities n with
    | [] => []
    | c :: cs => pushCapacity n c :: c :: cs

example : (capacities 9).reverse = [0, 2, 6, 6, 14, 14, 14, 14, 30, 30] := by decide

/-- A full array is always copied into a larger one, exclusive or not. -/
example (capacity : Nat) : pushCapacity capacity capacity = (capacity + 1) * 2 :=
  ite_eq_left (by omega)

/-- The copy of an array with at least twice its size plus one slots keeps the capacity. -/
example {size capacity : Nat} (spare : 2 * size + 1 ≤ capacity) :
    pushCapacity size capacity = capacity :=
  ite_eq_right (by omega)

theorem keepsSpare (memory : Memory.State) :
    ∃ m block n,
      Readable m block 6 [.long (taggedWord 1), .long (taggedWord 2)] ∧
      ArrayPushCopy [.pointer block Offset.zero, .long (taggedWord 3)] m
        (.pointer m.nextBlock Offset.zero) n ∧
      ArrayBlock n m.nextBlock (.singleThreaded 1) 3 6
        [.long (taggedWord 1), .long (taggedWord 2), .long (taggedWord 3)] := by
  obtain ⟨allocated, equation, fields, one, writable, valid⟩ :=
    arrayAllocationMemory_exists memory (capacity := 6) (by decide)
  obtain ⟨pushed, pushes, holds, fields, -, -⟩ :=
    arrayPushes_exists [.long (taggedWord 1), .long (taggedWord 2)] (arrayRep_nil valueRep fields)
      fields one writable (by simp) (by simp; trivial)
  obtain ⟨m, store⟩ := Memory.State.store_exists_of_validAccess pushed .int32 memory.nextBlock 0
    (.int 0) (by rw [pushes.validAccess]; exact arrayAllocationMemory_countWritable equation)
  have high := fun chunk (offset : Int) (above : 4 ≤ offset) =>
    Memory.State.load_store_count store memory.nextBlock chunk above
  have array : Readable m memory.nextBlock 6 [.long (taggedWord 1), .long (taggedWord 2)] := by
    obtain ⟨⟨carrier, header⟩, size, capacity, le, fits⟩ := fields
    obtain ⟨_, _, elements, same, -, length, slots, all⟩ := holds
    cases same
    refine ⟨?_, DecRef.CountAt.of_store store,
      ⟨⟨carrier, (high _ _ (by decide)).trans header⟩, (high _ _ (by decide)).trans size,
        (high _ _ (by decide)).trans capacity, le, fits⟩, fun i h => ?_, fun x mem => ?_⟩
    · unfold Memory.State.validBlock at valid ⊢
      rw [Memory.State.nextBlock_store store, pushes.nextBlock_eq]
      exact valid
    · rw [high _ _ (by simp only [arrayDataOffset]; omega), slots i (by rw [length]; exact h)]
      exact congrArg some (all i h (by rw [length]; exact h))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact .inl ⟨_, rfl, IsScalarRuntimeLayer.taggedWord_odd _⟩
  obtain ⟨n, call, -, -, -, block⟩ := array.push (x := .long (taggedWord 3)) trivial (by decide)
  exact ⟨m, memory.nextBlock, n, array, call, block⟩

end CertiLeanTest.Runtime.ArrayPushCopy
