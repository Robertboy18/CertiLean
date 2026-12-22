/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.ArrayEmpty
import CertiLean.Tactic.Certify.ArrayPersistent.Copy

/-!
# Fresh array after a persistent push

A persistent input needs readable fields and slots. It can be a read-only static.
The returned array has an exclusive count, a writable header and slots, and extends
the original memory with precisely the pushed sequence.
-/

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- The input fields, slots and persistent words needed by a copying push. -/
structure Readable (m : Memory.State) (b : Block) (capacity : Nat) (xs : List Value) : Prop where
  valid : m.validBlock b
  zero : DecRef.CountAt m b Offset.zero 0
  fields : ArrayFields m b xs.length capacity
  slots : ArraySlots m b xs
  words : ∀ x ∈ xs, Word m x

variable {m n : Memory.State} {b : Block} {capacity : Nat} {xs : List Value}

/-- The old array and any static variables remain available after the call.
The new count can be cleared by the subsequent publication walk. -/
theorem Readable.push (a : Readable m b capacity xs) {x : Value} (object : Canonical x)
    (fits : arrayDataOffset + 8 * expandedCapacity capacity < UInt64.size) :
    ∃ n, ArrayPushCopy [.pointer b Offset.zero, x] m (.pointer m.nextBlock Offset.zero) n ∧
      m.PreservesExistingBlocks n ∧ n.validBlock m.nextBlock ∧
      n.validAccess .int32 m.nextBlock 0 .writable = true ∧
      ArrayBlock n m.nextBlock (.singleThreaded 1) (xs.length + 1)
        (expandedCapacity capacity) (xs ++ [x]) := by
  obtain ⟨allocated, alloc, fields, one, writable, valid⟩ := arrayAllocationMemory_exists m fits
  have room : xs.length < expandedCapacity capacity := by
    have le := a.fields.2.2.2.1
    unfold expandedCapacity
    omega
  have kept := arrayAllocationMemory_preservesExistingBlocks alloc
  obtain ⟨copied, slots, frame, frontier, count, access⟩ :=
    copy xs 0 kept a.words fun i h => writable.2 _ (by omega)
  obtain ⟨n, stores⟩ := arrayPushStores_exists (size := xs.length) (block := m.nextBlock)
    (memory := copied) x (by rw [access]; exact writable.2 _ room)
      (by rw [access]; exact writable.1)
  have shared : ¬ DecRef.CountAt m b Offset.zero 1 := by
    intro one
    have zero := a.zero
    unfold DecRef.CountAt at zero one
    rw [zero] at one
    cases one
  have old : DecRef.CountAt copied b Offset.zero 0 := by
    unfold DecRef.CountAt
    rw [← (frame.agrees _ a.valid).load]
    exact a.zero
  have call : ArrayPushCopy [.pointer b Offset.zero, x] m (.pointer m.nextBlock Offset.zero) n :=
    ⟨b, xs.length, capacity, x, xs, allocated, copied, copied, rfl, a.valid, a.fields,
      a.slots, rfl, object, fits, alloc, .inr ⟨shared, slots, .inr ⟨old, rfl⟩⟩, stores, rfl⟩
  obtain ⟨filled, fill, store⟩ := Option.bind_eq_some_iff.mp stores
  have next : n.nextBlock = allocated.nextBlock := by
    rw [Memory.State.nextBlock_store store, Memory.State.nextBlock_store fill, frontier]
  have permissions : ∀ c i p, n.validAccess c m.nextBlock i p =
      allocated.validAccess c m.nextBlock i p := by
    intro c i p
    rw [Memory.State.validAccess_store store, Memory.State.validAccess_store fill, access]
  have after : m.PreservesExistingBlocks n := by
    refine ⟨by rw [next]; exact kept.frontierMonotone, fun block h => ?_⟩
    have ne : block ≠ m.nextBlock := by intro eq; subst block; exact Nat.lt_irrefl _ h
    exact ((frame.agrees block h).trans (Memory.State.store_agreesAt_of_ne ne fill)).trans
      (Memory.State.store_agreesAt_of_ne ne store)
  obtain ⟨below, copiedSlots⟩ := slots.loads fun y h => (a.words y h).canonical
  obtain ⟨size, low, high, last⟩ := arrayPushStores_loads stores object
  obtain ⟨⟨carrier, header⟩, _, cap, _, _⟩ := fields
  have d : arrayDataOffset = 24 := rfl
  refine ⟨n, call, after, by unfold Memory.State.validBlock; rw [next]; exact valid,
    by rw [permissions]; exact arrayAllocationMemory_countWritable alloc,
    ⟨⟨⟨carrier, ?_⟩, size, ?_, room, fits⟩, by simp, ?_,
      fun _ => ⟨by rw [permissions]; exact writable.1,
        fun i h => by rw [permissions]; exact writable.2 i h⟩,
      fun _ => ?_⟩⟩
  · rw [low .int32 4 (by simp [Memory.chunkSize]),
      below .int32 4 (by omega) (by simp [Memory.chunkSize, d])]
    exact header
  · rw [high 16 (by omega) (by rw [d]; push_cast; omega),
      below .int64 16 (by omega) (by simp [Memory.chunkSize, d])]
    exact cap
  · intro i hi
    by_cases old : i < xs.length
    · rw [high _ (by rw [d]; push_cast; omega) (by rw [d]; push_cast; omega),
        List.getElem_append_left old]
      simpa using copiedSlots i old
    · have eq : i = xs.length := by simp at hi; omega
      subst i
      rw [List.getElem_concat_length rfl]
      exact last
  · rw [low .int32 0 (by simp [Memory.chunkSize]), count, one]

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
