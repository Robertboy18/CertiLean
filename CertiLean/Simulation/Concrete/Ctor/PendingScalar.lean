/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Filled

/-!
# The scalar heap relation across a pending constructor

While a constructor is initialized, its source state is fixed: the source
heap already holds the fresh object, and only the target memory changes. This
module shows that each target transition of the initialization keeps
`EmbeddedConstructorScalarHeapRelation` of that fixed source heap:

* the `lean_alloc_ctor` transition of a constructor with no `size_t` field
  and fewer than eight scalar bytes
  (`PendingConstructorRelationCore.scalarHeap_ofAllocation`);
* a memory transition that preserves the existing blocks, in any extension of
  the world (`PendingConstructorRelationCore.scalarHeap_transport`);
* the `lean_ctor_set` assignment of the next object field of the fresh block
  (`PendingConstructorRelationCore.scalarHeap_fieldAssignment`);
* an assignment into a generated local block
  (`PendingConstructorRelationCore.scalarHeap_assignLocal`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace EmbeddedConstructorScalarHeapRelation

/--
`EmbeddedConstructorScalarHeapRelation` survives a world extension and a
memory transition that preserves the existing blocks, for a heap allocated
below the world's source frontier and a memory whose next block is the
world's target frontier.
-/
theorem transportFrontier
    {allocation laterAllocation : BlockAllocation}
    {sourceHeap : CertiLean.Runtime.Heap}
    {memory laterMemory : Memory.State}
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceHeap memory)
    (heapBelow :
      ∀ address object, sourceHeap address = some object →
        address < allocation.sourceNext)
    (targetFrontier : memory.nextBlock = allocation.targetNext)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorScalarHeapRelation laterAllocation.embedding sourceHeap
      laterMemory :=
  EmbeddedConstructorScalarHeapRelation.transport scalarHeap heapBelow
    (fun address object lookup => by
      have mapped :=
        allocation.embedding.maps_below (heapBelow address object lookup)
      unfold Memory.State.validBlock
      rw [targetFrontier]
      exact mapped)
    extension preservation

end EmbeddedConstructorScalarHeapRelation

namespace PendingConstructorRelationCore

variable
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory : Memory.State}

/-- Every object of a pending constructor's source heap is below the world's
source frontier. -/
theorem sourceHeapBelow
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory) :
    ∀ address object, sourceState.heap address = some object →
      address < allocation.sourceNext := by
  intro address object lookup
  rw [← relation.sourceNext_eq]
  exact relation.sourceWellFormed.heapBelowNext address object lookup

/--
The `lean_alloc_ctor` transition from `initialMemory`, whose next block is the
fresh constructor block, establishes `EmbeddedConstructorScalarHeapRelation`
of the pending constructor's source heap in the extended world from that of
the heap before allocation, for a constructor with no `size_t` field and fewer
than eight scalar bytes.
-/
theorem scalarHeap_ofAllocation
    {initialMemory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation
        baseAllocation.extend baseState sourceState sourceResult info
        sourceArguments (.pointer initialMemory.nextBlock Offset.zero)
        initialized memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation baseAllocation.embedding baseState.heap
        initialMemory)
    (transition :
      ConstructorAllocationMemory initialMemory memory info.cidx info.size
        info.usize info.ssize)
    (noUSize : info.usize = 0)
    (small : info.ssize < 8) :
    EmbeddedConstructorScalarHeapRelation baseAllocation.extend.embedding
      sourceState.heap memory := by
  have targetFrontier : baseAllocation.targetNext = initialMemory.nextBlock := by
    have related := relation.resultRelation
    rw [relation.sourceResult_eq] at related
    have target_eq := (EmbeddedValueRelation.heap_iff.mp related).2
    rw [relation.baseNext_eq, baseAllocation.extend_new] at target_eq
    injection target_eq with block_eq
    exact block_eq.symm
  rw [relation.sourceHeap_eq]
  exact
    EmbeddedConstructorScalarHeapRelation.ofConstructorAllocation scalarHeap
      (fun address object lookup => by
        rw [← relation.baseNext_eq]
        exact relation.baseWellFormed.heapBelowNext address object lookup)
      relation.baseNext_eq targetFrontier transition relation.arity noUSize
      small

/--
A world extension and a memory transition that preserves the existing blocks
keep `EmbeddedConstructorScalarHeapRelation` of a pending constructor's source
heap.
-/
theorem scalarHeap_transport
    {laterAllocation : BlockAllocation}
    {laterMemory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory) :
    EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
      sourceState.heap laterMemory :=
  EmbeddedConstructorScalarHeapRelation.transportFrontier scalarHeap
    relation.sourceHeapBelow relation.targetNext_eq extension preservation

/--
The `lean_ctor_set` assignment of the next object field
`initialized < sourceArguments.length` in the fresh constructor block keeps
`EmbeddedConstructorScalarHeapRelation` of a pending constructor's source
heap.
-/
theorem scalarHeap_fieldAssignment
    {value : Value}
    {assigned : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        memory)
    (inside : initialized < sourceArguments.length)
    (assignment :
      Memory.assign composites ids.objectPointerType
        memory baseAllocation.targetNext
        (Layout.constructorObjectFieldOffset initialized) .full value
        assigned) :
    EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
      assigned := by
  have freshAddressExtended :
      baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have freshImage : allocation.embedding baseState.next = baseAllocation.targetNext := by
    rw [relation.baseNext_eq,
      relation.allocationExtension.toBlock_eq freshAddressExtended]
    exact baseAllocation.extend_new
  have lookup :
      sourceState.heap baseState.next =
        some (Runtime.HeapObject.initialConstructor info sourceArguments) := by
    rw [relation.sourceHeap_eq]
    exact Runtime.State.allocateConstructor_lookup baseState info
      sourceArguments
  have initializedFit : initialized < 256 := by
    have fieldLimit := relation.readiness.2.1
    have insideSize := inside
    rw [relation.arity] at insideSize
    simpa [RuntimeLimits.lean64] using Nat.lt_trans insideSize fieldLimit
  rw [← freshImage] at assignment
  exact
    EmbeddedConstructorScalarHeapRelation.objectFieldAssignment
      (objectFields := sourceArguments) scalarHeap relation.sourceHeapBelow
      lookup rfl inside initializedFit assignment

/--
An assignment into a generated local block keeps
`EmbeddedConstructorScalarHeapRelation` of a pending constructor's source
heap: no source object maps to a local block.
-/
theorem scalarHeap_assignLocal
    {composites' : CompositeEnvironment}
    {type : Clight.CType}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    {assigned : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (scalarHeap :
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
        memory)
    (destinationLocal : LocalBlock locals block)
    (assignment :
      Memory.assign composites' type memory block offset bitfield value
        assigned) :
    EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
      assigned :=
  EmbeddedConstructorScalarHeapRelation.assignOther scalarHeap
    (fun address object lookup same =>
      relation.avoidsReserved address
        (relation.sourceHeapBelow address object lookup)
        (same ▸ destinationLocal))
    assignment


theorem freshValid
    (p : PendingConstructorRelationCore ids composites locals baseAllocation allocation
      baseState sourceState sourceResult info sourceArguments targetResult initialized memory) :
    memory.validBlock baseAllocation.targetNext := by
  have below : baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have lt := allocation.embedding.maps_below
    (show baseAllocation.sourceNext < allocation.sourceNext by rw [p.sourceNext_eq_extend]; exact below)
  rw [p.allocationExtension.toBlock_eq below, BlockAllocation.extend_new] at lt
  unfold Memory.State.validBlock
  rwa [p.targetNext_eq]

theorem initialized_fieldAssignment {assigned : Memory.State} {v : Value}
    (p : PendingConstructorRelationCore ids composites locals baseAllocation allocation
      baseState sourceState sourceResult info sourceArguments targetResult initialized memory)
    (reads : ScalarReads (.initial info.ssize) sourceArguments (List.replicate info.usize 0)
      (List.replicate info.ssize 0) memory baseAllocation.targetNext)
    (inside : initialized < sourceArguments.length)
    (assignment : Memory.assign composites ids.objectPointerType memory baseAllocation.targetNext
      (Layout.constructorObjectFieldOffset initialized) .full v assigned) :
    ScalarReads (.initial info.ssize) sourceArguments (List.replicate info.usize 0)
      (List.replicate info.ssize 0) assigned baseAllocation.targetNext := by
  have fit : initialized < 256 := by
    have h := inside
    rw [p.arity] at h
    simpa [RuntimeLimits.lean64] using Nat.lt_trans h p.readiness.2.1
  constructor
  · intro i w found known
    rw [Memory.State.load_store_other_same_block (objectFieldAssignment_store fit assignment)
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact reads.word i w found known
  · intro i b found known
    rw [Memory.State.load_store_other_same_block (objectFieldAssignment_store fit assignment)
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact reads.byte i b found known

end PendingConstructorRelationCore

end CertiLean.CompCert.V318.Concrete.Runtime
