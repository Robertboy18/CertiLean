/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarHeap

/-!
# The scalar area of a fresh constructor

The source `allocateConstructor` (`HeapObject.initialConstructor`) creates a
constructor whose `size_t` fields and scalar bytes are all `0`, while
`lean_alloc_ctor` (`ConstructorAllocationMemory`) leaves that area of the C
block undefined, except that `lean_alloc_ctor_memory` stores `0` in the last
8-byte word of the block when the rounded size `constructorBlockBytes`
exceeds the requested size (`lean.h:536-548`,
`ConstructorAllocationMemory.lastWordRead`).

A constructor without `size_t` fields and with fewer than 8 scalar bytes has
its whole scalar area inside that zeroed word, so the readback relation
`ConstructorScalarRelation` of the fresh source object holds in the fresh
block right after the allocation
(`ConstructorScalarRelation.ofConstructorAllocation`). This is the case of
every constructor whose scalar fields together take at most 7 bytes, such as
`Pair32.mk` with one `UInt32` field (`EndToEnd.MkPair32`). The
`lean_ctor_set` stores of the object fields that follow the allocation lie
below the scalar area and keep the relation
(`ConstructorScalarRelation.objectFieldAssignment`). Over the whole source
heap, the allocation of such a constructor in the extended world keeps
`EmbeddedConstructorScalarHeapRelation`
(`EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation`): the other
objects' blocks exist before the allocation, which preserves them; the
object-field stores keep it as well
(`EmbeddedConstructorScalarHeapRelation.objectFieldAssignment`). For a constructor
with `size_t` fields or with 8 or more scalar bytes the area is undefined
after the allocation and the relation is established only once the setters
fill it (`ScalarInitRun.scalarRelation` in `Data.ScalarArea`).
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- `lean_align(8 + 8 * n + s, 8) = 8 + 8 * n + 8` for `0 < s < 8`. -/
theorem constructorBlockBytes_of_scalarBytes_lt
    {objectFields scalarBytes : Nat}
    (positive : 0 < scalarBytes) (small : scalarBytes < 8) :
    constructorBlockBytes objectFields 0 scalarBytes =
      Int.ofNat (8 + 8 * objectFields + 8) := by
  unfold constructorBlockBytes alignObjectSize constructorAllocationBytes
    constructorScalarBytes
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

/-- The 64-bit zero word is encoded as eight zero bytes. -/
theorem encode_int64_zero :
    Memory.encode .int64 (.long 0) =
      Memory.injectBytes (List.replicate 8 0) := by
  rfl

/--
Right after `lean_alloc_ctor(tag, n, s)` for a constructor with `n` object
fields, no `size_t` field and `s < 8` scalar bytes, the fresh block
`memory.nextBlock` reads the `size_t` and scalar area of the fresh source
constructor (`List.replicate 0 0` and `List.replicate s 0`, as
`HeapObject.initialConstructor` creates them): every scalar byte is the
unsigned byte `0` at `8 + 8 * n + index`.
-/
theorem ConstructorScalarRelation.ofConstructorAllocation
    {memory finalMemory : Memory.State}
    {tag scalarBytes : Nat}
    {objectFields : List SourceValue}
    (transition :
      ConstructorAllocationMemory memory finalMemory tag objectFields.length 0
        scalarBytes)
    (small : scalarBytes < 8) :
    ConstructorScalarRelation objectFields (List.replicate 0 0)
      (List.replicate scalarBytes 0) finalMemory memory.nextBlock where
  usizeRead index word field := by
    simp at field
  scalarRead index byte field := by
    obtain ⟨inside, rfl⟩ : index < scalarBytes ∧ (0 : UInt8) = byte := by
      simpa [List.getElem?_replicate] using field
    obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
      headerStore⟩ := transition.exists_stores
    have blockBytes :=
      constructorBlockBytes_of_scalarBytes_lt (objectFields := objectFields.length)
        (by omega : 0 < scalarBytes) small
    have padded :
        constructorAllocationBytes objectFields.length 0 scalarBytes <
          alignObjectSize
            (constructorAllocationBytes objectFields.length 0 scalarBytes) := by
      have unfolded : alignObjectSize
          (constructorAllocationBytes objectFields.length 0 scalarBytes) =
            Int.ofNat (8 + 8 * objectFields.length + 8) := blockBytes
      rw [unfolded]
      unfold constructorAllocationBytes constructorScalarBytes
      simp only [Int.ofNat_eq_natCast]
      omega
    have lastWordStore :
        ∃ sized : Memory.State,
          sized.store .int64 memory.nextBlock
              (Int.ofNat (8 + 8 * objectFields.length)) (.long 0) =
            some blockMemory := by
      have unfolded : alignObjectSize
          (constructorAllocationBytes objectFields.length 0 scalarBytes) =
            Int.ofNat (8 + 8 * objectFields.length + 8) := blockBytes
      simp only [constructorBlockMemory, Option.bind_eq_some_iff] at allocated
      obtain ⟨sized, -, rest⟩ := allocated
      rw [ite_eq_left padded, unfolded] at rest
      refine ⟨sized, ?_⟩
      have offset :
          Int.ofNat (8 + 8 * objectFields.length + 8) - 8 =
            Int.ofNat (8 + 8 * objectFields.length) := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [offset] at rest
      exact rest
    obtain ⟨sized, lastStore⟩ := lastWordStore
    have position :
        Int.ofNat (8 + 8 * (objectFields.length + (List.replicate 0 0 :
            List UInt64).length) + index) =
          Int.ofNat (8 + 8 * objectFields.length) + (index : Int) := by
      simp only [List.length_replicate, Int.ofNat_eq_natCast]
      omega
    rw [position,
      Memory.State.load_store_other_same_block headerStore
        (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block referenceCountStore
        (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_int8Unsigned_store lastStore encode_int64_zero index
        (by simp; omega)]
    simp only [List.getElem_replicate]

/--
The `lean_ctor_set` assignment of object field `index < n` of a constructor
with `n` object fields stores 8 bytes at `8 + 8 * index`, below the `size_t`
and scalar area, and keeps `ConstructorScalarRelation` of the block.
-/
theorem ConstructorScalarRelation.objectFieldAssignment
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    (relation :
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory
        block)
    (inside : index < objectFields.length)
    (indexFit : index < 256)
    (assignment :
      Memory.assign composites (ProjectionHeaderClight.objectPointerType ids)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assigned) :
    ConstructorScalarRelation objectFields usizeFields scalarBytes assigned
      block where
  usizeRead slot word field := by
    rw [Memory.State.load_store_other_same_block
      (objectFieldAssignment_store indexFit assignment)
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact relation.usizeRead slot word field
  scalarRead position byte field := by
    rw [Memory.State.load_store_other_same_block
      (objectFieldAssignment_store indexFit assignment)
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact relation.scalarRead position byte field

/--
Allocating a source constructor `info` with the object fields
`sourceArguments` at the world's source frontier, together with
`lean_alloc_ctor` of a block with `info.size = sourceArguments.length` object
fields, no `size_t` field and `info.ssize < 8` scalar bytes at the target
frontier, keeps `EmbeddedConstructorScalarHeapRelation` in the extended world.
-/
theorem EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation
    {allocation : BlockAllocation}
    {source : LeanCodegen.Runtime.State}
    {memory finalMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding source.heap memory)
    (heapBelow :
      ∀ address object, source.heap address = some object →
        address < allocation.sourceNext)
    (sourceFrontier : source.next = allocation.sourceNext)
    (targetFrontier : allocation.targetNext = memory.nextBlock)
    (transition :
      ConstructorAllocationMemory memory finalMemory info.cidx info.size
        info.usize info.ssize)
    (fieldCount : sourceArguments.length = info.size)
    (noUSize : info.usize = 0)
    (small : info.ssize < 8) :
    EmbeddedConstructorScalarHeapRelation allocation.extend.embedding
      (source.allocateConstructor info sourceArguments).1.heap finalMemory := by
  intro address object objectFields usizeFields scalarBytes lookup payload
  simp only [LeanCodegen.Runtime.State.allocateConstructor,
    LeanCodegen.Runtime.State.allocate] at lookup
  by_cases same : address = source.next
  · subst same
    rw [LeanCodegen.Runtime.Heap.insert_self] at lookup
    cases lookup
    simp only [LeanCodegen.Runtime.HeapObject.initialConstructor] at payload
    cases payload
    rw [noUSize]
    have fresh : allocation.extend.embedding source.next = memory.nextBlock := by
      rw [sourceFrontier, BlockAllocation.extend_new, targetFrontier]
    rw [fresh]
    rw [← fieldCount, noUSize] at transition
    exact ConstructorScalarRelation.ofConstructorAllocation transition small
  · rw [LeanCodegen.Runtime.Heap.insert_other _ _ _ _ same] at lookup
    have below := heapBelow address object lookup
    have old :
        allocation.extend.embedding address = allocation.embedding address :=
      allocation.embedding.extend_old below
    rw [old]
    have valid : memory.validBlock (allocation.embedding address) := by
      have mapped := allocation.embedding.maps_below below
      unfold Memory.State.validBlock
      rw [← targetFrontier]
      exact mapped
    exact
      (scalarHeap address object objectFields usizeFields scalarBytes lookup
          payload).ofAgreesAt
        (transition.preservesExistingBlocks.agrees _ valid)

/--
The `lean_ctor_set` assignment of object field `index < n` in the block of a
source constructor with `n` object fields keeps
`EmbeddedConstructorScalarHeapRelation` of an unchanged source heap: the
stored block keeps its relation by
`ConstructorScalarRelation.objectFieldAssignment`, and the other objects'
blocks differ from it.
-/
theorem EmbeddedConstructorScalarHeapRelation.objectFieldAssignment
    {sourceNext : SourceAddress}
    {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : LeanCodegen.Runtime.Heap}
    {address : SourceAddress}
    {object : SourceHeapObject}
    {objectFields : List SourceValue}
    {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {memory assigned : Memory.State}
    {index : Nat}
    {value : Value}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject →
        other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload :
      object.payload = .constructor objectFields usizeFields scalarBytes)
    (inside : index < objectFields.length)
    (indexFit : index < 256)
    (assignment :
      Memory.assign composites (ProjectionHeaderClight.objectPointerType ids)
        memory (embedding address) (Layout.constructorObjectFieldOffset index)
        .full value assigned) :
    EmbeddedConstructorScalarHeapRelation embedding sourceHeap assigned := by
  have stored := objectFieldAssignment_store indexFit assignment
  intro other otherObject otherFields otherUsize otherBytes otherLookup
    otherPayload
  by_cases same : other = address
  · subst same
    rw [lookup] at otherLookup
    cases otherLookup
    rw [payload] at otherPayload
    cases otherPayload
    exact
      (scalarHeap other object objectFields usizeFields scalarBytes lookup
          payload).objectFieldAssignment inside indexFit assignment
  · exact
      (scalarHeap other otherObject otherFields otherUsize otherBytes
          otherLookup otherPayload).ofAgreesAt
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same)
          stored)

end LeanCodegen.CompCert.V318.Concrete.Runtime
