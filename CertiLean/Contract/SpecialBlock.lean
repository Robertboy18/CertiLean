/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Array.Held
import CertiLean.Simulation.Claim.ImageList

/-! # The block of a special object of fixed size

A thunk, a reference, a task, a promise and an external object have a header and a fixed number of
words. `lean_alloc_small_object` gives their block, `lean_set_st_header` the header and a store each
word. This module says what the block holds then: a count of one that can be written, the tag, the
header that a release reads when the block also has what the release of its kind reads
(`RefCountRuntimeLayer.SizedBlock`), and the words, which can be written.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **The block of a new special object of fixed size**, after the allocation and one store for each of
`words`. What the release of the kind reads for the size or the class of the block
(`RefCountRuntimeLayer.SizedBlock`) is a premise of its header: nothing for a thunk, a reference, a
task and a promise, and the word of a plain class for an external object. -/
theorem ConstructorAllocationMemory.specialBlock {memory allocated : Memory.State}
    {kind : CertiLean.Runtime.SpecialTag} {words : List Value}
    (transition : ConstructorAllocationMemory memory allocated kind.encode 0 words.length 0) :
    ObjectAllocationMemory memory (storeObjectFields memory.nextBlock 0 words allocated) ∧
      DecRef.CountAt (storeObjectFields memory.nextBlock 0 words allocated) memory.nextBlock
        Offset.zero 1 ∧
      (storeObjectFields memory.nextBlock 0 words allocated).validAccess .int32 memory.nextBlock 0
        .writable = true ∧
      Memory.dereference ProjectionHeaderClight.signedIntType
        (storeObjectFields memory.nextBlock 0 words allocated) memory.nextBlock
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat kind.encode)) ∧
      (RefCountRuntimeLayer.SizedBlock kind (storeObjectFields memory.nextBlock 0 words allocated)
          memory.nextBlock →
        SpecialHeader kind (storeObjectFields memory.nextBlock 0 words allocated)
          memory.nextBlock) ∧
      ∀ index word, words[index]? = some word →
        (storeObjectFields memory.nextBlock 0 words allocated).validAccess .int64 memory.nextBlock
            (Int.ofNat (8 + 8 * index)) .writable = true ∧
          (Memory.decode .int64 (Memory.encode .int64 word) = word →
            (storeObjectFields memory.nextBlock 0 words allocated).load .int64 memory.nextBlock
              (Int.ofNat (8 + 8 * index)) = some word) := by
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have large := Int.le_trans (eight_le_constructorAllocationBytes 0 words.length 0)
    (constructorAllocationBytes_le_blockBytes 0 words.length 0)
  let Headed (later : Memory.State) : Prop :=
    Memory.dereference ProjectionHeaderClight.signedIntType later memory.nextBlock
        Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat kind.encode)) ∧
      ∃ size : UInt64, later.load .int64 memory.nextBlock (-8) = some (.long size) ∧
        later.rangePermission .current memory.nextBlock (-8) (Int.ofNat size.toNat) .freeable = true
  have header : Headed allocated :=
    ⟨transition.tagRead (by cases kind <;> decide), _, transition.sizeWordRead,
      Memory.State.rangePermission_of_subrange _ _ _ _ _ (-8) _ _
        transition.rangePermission_nextBlock (by omega) (Int.le_refl _)
        (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)
        (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)⟩
  have headed : Headed (storeObjectFields memory.nextBlock 0 words allocated) := by
    refine storeSlots_induction Headed 0 words allocated
      (fun index word earlier stored _ _ held store => ?_) header
    obtain ⟨tagRead, size, sizeRead, freeable⟩ := held
    have load {chunk : Clight.MemoryChunk} {offset : Int}
        (below : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8) :
        stored.load chunk memory.nextBlock offset = earlier.load chunk memory.nextBlock offset :=
      Memory.State.load_store_other_same_block store
        (.inr (by simp only [Int.ofNat_eq_natCast] at below ⊢; omega))
    refine ⟨?_, size, (load (by decide)).trans sizeRead,
      (Memory.State.rangePermission_store store ..).trans freeable⟩
    unfold Memory.dereference at tagRead ⊢
    rw [← tagRead]
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
    rw [load (by decide)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, headed.1, fun sized => ⟨headed.1, headed.2, sized⟩,
    fun index word found => ?_⟩
  · exact preservesExistingBlocks_storeObjectFields fresh 0 words _
      transition.preservesExistingBlocks
  · unfold Memory.State.validBlock
    rw [nextBlock_storeObjectFields]
    exact transition.validBlock
  · rw [nextBlock_storeObjectFields]
    exact transition.nextBlock
  · exact (HeapImage.load_count_storeObjectFields 0 words allocated).trans
      transition.referenceCountRead
  · refine validAccess_storeObjectFields 0 words allocated ?_
    rw [transition.validAccess_nextBlock]
    exact memory.allocate_validAccess (-8) _ .int32 0 .writable (by omega)
      (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega) (by decide)
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    have writable := transition.scalarSuffixWritable .int64 (8 * index)
      (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
      (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int64)
      (offset := fun index => 8 + 8 * index) 0 index words allocated word found
      (by simpa using writable)
      (fun later above => by simp only [Memory.chunkSize]; omega)
    exact ⟨validAccess_storeObjectFields 0 words allocated (by simpa using writable),
      fun kept => by rw [Nat.zero_add, kept] at read; exact read⟩

end CertiLean.CompCert.V318.Concrete.Runtime
