/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Header.Alloc
import CertiLean.Contract.MallocGhost
import CertiLean.Simulation.Concrete.HeapImage

/-!
# The header tag of a heap of a big number and a string

The premises of `Heap/HeaderAlloc.lean` hold together, from every memory: from the empty heap,
the fresh big number of `Contract.mallocHeaded_allocates` gives the header relation of the heap
that holds it, by `EmbeddedHeaderHeapRelation.allocate` and by `EmbeddedHeaderHeapRelation.ofTies`
from the tie of the malloc ghost, and a fresh empty string of `stringAllocationMemory` after it
gives the relation of the heap that holds both (`EmbeddedHeaderHeapRelation.allocate`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

private theorem oneMpz_lookup {n : Nat} {address : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    (lookup :
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap address = some object) :
    address = 0 ∧ object = CertiLean.Runtime.HeapObject.initialMPZ n := by
  by_cases zero : address = 0
  · subst zero
    have fresh := CertiLean.Runtime.State.allocate_lookup CertiLean.Runtime.State.empty
      (CertiLean.Runtime.HeapObject.initialMPZ n)
    exact ⟨rfl, Option.some.inj (lookup.symm.trans fresh)⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ zero] at lookup
    simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup

/-- From every memory, a fresh big number and then a fresh empty string give the header relation
of the heap of both; `ofTies` gives the relation of the heap of the big number alone. -/
example (ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value)
    (memory : Memory.State) (n : Nat) :
    ∃ finalMemory stringMemory,
      EmbeddedHeaderHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding
        (CertiLean.Runtime.State.empty.allocate
          (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap finalMemory ∧
      EmbeddedHeaderHeapRelation (BlockAllocation.entry memory.nextBlock).extend.extend.embedding
        ((CertiLean.Runtime.State.empty.allocate
          (CertiLean.Runtime.HeapObject.initialMPZ n)).1.allocate
            (CertiLean.Runtime.HeapObject.initialString "")).1.heap stringMemory := by
  let entry := BlockAllocation.entry memory.nextBlock
  obtain ⟨result, finalMemory, allocates⟩ :=
    Contract.mallocHeaded_allocates (entry := entry) (entryHeap := CertiLean.Runtime.Heap.empty)
      (memory := memory) (fun _ below => absurd below (Nat.not_lt_zero _)) (n : Int)
  have empty : EmbeddedHeaderHeapRelation entry.embedding
      CertiLean.Runtime.State.empty.heap memory := EmbeddedHeaderHeapRelation.empty
  obtain ⟨_, transition, read, _⟩ := allocates
  have one := empty.allocate (object := CertiLean.Runtime.HeapObject.initialMPZ n)
    (fun _ _ lookup => by
      simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup)
    rfl rfl transition.preservesExistingBlocks
    (.ofMpzHeader (MpzGhost.headed_mpzHeader read) transition.freshBlockValid)
  have block_eq : entry.extend.embedding 0 = memory.nextBlock := BlockAllocation.extend_new entry
  have ofTies : EmbeddedHeaderHeapRelation entry.extend.embedding
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap finalMemory := by
    refine EmbeddedHeaderHeapRelation.ofTies (ids := ids) (code := code)
      (ghost := MpzGhost.withMalloc entry CertiLean.Runtime.Heap.empty)
      (limits := RuntimeLimits.lean64) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro address object _ _ _ lookup payload
      obtain ⟨_, rfl⟩ := oneMpz_lookup lookup
      cases payload
    · intro address object _ _ _ lookup payload
      obtain ⟨_, rfl⟩ := oneMpz_lookup lookup
      cases payload
    · intro address object value _ lookup payload
      obtain ⟨rfl, rfl⟩ := oneMpz_lookup lookup
      cases payload
      rw [block_eq]
      exact read
    · intro address object lookup
      obtain ⟨rfl, -⟩ := oneMpz_lookup lookup
      exact Nat.zero_lt_one
    · intro address below
      have zero : address = 0 := Nat.lt_one_iff.mp below
      subst zero
      rw [block_eq]
      exact transition.freshBlockValid
    · intro address object lookup
      obtain ⟨-, rfl⟩ := oneMpz_lookup lookup
      exact CertiLean.Runtime.HeapObject.initialMPZ_valid n
    · intro address object lookup
      obtain ⟨-, rfl⟩ := oneMpz_lookup lookup
      exact Or.inr (Or.inr ⟨_, rfl⟩)
  obtain ⟨stringMemory, allocated⟩ :=
    exists_stringAllocationMemory (memory := finalMemory) (source := memory.nextBlock)
      (sourceOffset := 0) (byteCount := 0) (by decide) transition.freshBlockValid rfl 0
  refine ⟨finalMemory, stringMemory, ofTies, ?_⟩
  exact one.allocate
    (fun address object lookup => by
      obtain ⟨rfl, -⟩ := oneMpz_lookup lookup
      exact Nat.zero_lt_one)
    rfl transition.nextBlock.symm (stringAllocationMemory_preservesExistingBlocks allocated)
    (.stringAllocation allocated)

end CertiLean.CompCert.V318.Concrete.Runtime
