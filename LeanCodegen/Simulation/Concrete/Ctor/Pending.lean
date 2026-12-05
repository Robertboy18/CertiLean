/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.State

/-!
# Pending constructors

Generated C allocates a constructor header before its fields are set. This module
relates the source allocation to a pending constructor in an evolving world, binds
it to its generated local, and completes it once every field is set.
-/

/-!
## Pending constructors in an evolving allocation world

Lean allocates a complete constructor atomically. Generated C first allocates
the header and writable field slots, then initializes object fields one at a
time. A pending relation therefore lives in the paired successor of the world
that preceded allocation and retains enough evidence to reconstruct the full
world-indexed function state after the last setter.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

/-- Intermediate state for one constructor allocated in `baseAllocation`. -/
structure PendingConstructorRelationCore
    (ids : ProjectionHeaderClight.Identifiers)
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (baseAllocation : BlockAllocation)
    (allocation : BlockAllocation)
    (baseState : Runtime.State)
    (sourceState : Runtime.State)
    (sourceResult : SourceValue)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List SourceValue)
    (targetResult : Value)
    (initialized : Nat)
    (memory : Memory.State) : Prop where
  allocationExtension :
    baseAllocation.extend.Extends allocation
  sourceNext_eq_extend :
    allocation.sourceNext = baseAllocation.extend.sourceNext
  baseNext_eq :
    baseState.next = baseAllocation.sourceNext
  baseWellFormed :
    baseState.WellFormed RuntimeLimits.lean64
  sourceWellFormed :
    sourceState.WellFormed RuntimeLimits.lean64
  sourceHeap_eq :
    sourceState.heap =
      (baseState.allocateConstructor info sourceArguments).1.heap
  sourceNext_eq :
    sourceState.next = allocation.sourceNext
  sourceResult_eq :
    sourceResult = .heap baseState.next
  readiness :
    CtorReady RuntimeLimits.lean64 info
  arity :
    sourceArguments.length = info.size
  objectArguments :
    Runtime.allObjectValues sourceArguments
  avoidsReserved :
    allocation.embedding.Avoids (LocalBlock locals)
  previousConstructors :
    EmbeddedConstructorHeapRelation ids allocation.embedding
      baseState.heap memory
  callerLocals :
    Memory.LocalAllocationInvariant composites locals memory
  targetNext_eq :
    memory.nextBlock = allocation.targetNext
  resultRelation :
    allocation.ValueRelation sourceResult targetResult
  constructorPrefix :
    EmbeddedConstructorPrefixRelation ids allocation.embedding
      info.cidx sourceArguments initialized memory baseAllocation.targetNext
  constructorHeader :
    ConstructorHeaderRelation
      (Runtime.HeapObject.initialConstructor info sourceArguments).header
      info.size info.usize info.ssize memory baseAllocation.targetNext
  scalarSuffixWritable :
    ConstructorScalarSuffixWritable info.size info.usize info.ssize memory
      baseAllocation.targetNext

namespace PendingConstructorRelationCore

/-- Every old constructor block differs from the fresh allocation block. -/
theorem freshBlock_ne_previous
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    {address : SourceAddress}
    {object : SourceHeapObject}
    (lookup : baseState.heap address = some object) :
    baseAllocation.targetNext ≠ allocation.embedding address := by
  have addressBelowState :=
    relation.baseWellFormed.heapBelowNext address object lookup
  have addressBelow : address < baseAllocation.sourceNext := by
    simpa [← relation.baseNext_eq] using addressBelowState
  have addressBelowExtended :
      address < baseAllocation.extend.sourceNext := by
    simpa [BlockAllocation.extend] using
      Nat.lt_trans addressBelow
        (Nat.lt_succ_self baseAllocation.sourceNext)
  rw [relation.allocationExtension.toBlock_eq addressBelowExtended]
  have mappedBelow :=
    baseAllocation.embedding.maps_below addressBelow
  change
    baseAllocation.targetNext ≠
      baseAllocation.embedding.extend address
  rw [baseAllocation.embedding.extend_old addressBelow]
  intro equal
  exact
    (Nat.ne_of_lt mappedBelow)
      (congrArg Clight.Positive.toNat equal).symm

/-- The paired allocation block is outside all generated local blocks. -/
theorem freshBlock_not_local
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory) :
    ¬ LocalBlock locals baseAllocation.targetNext := by
  have freshAddress :
      baseAllocation.sourceNext < allocation.sourceNext := by
    rw [relation.sourceNext_eq_extend]
    simp [BlockAllocation.extend]
  have freshAddressExtended :
      baseAllocation.sourceNext < baseAllocation.extend.sourceNext := by
    simp [BlockAllocation.extend]
  have freshImage :
      allocation.embedding baseAllocation.sourceNext =
        baseAllocation.targetNext := by
    rw [relation.allocationExtension.toBlock_eq freshAddressExtended]
    exact baseAllocation.extend_new
  rw [← freshImage]
  exact relation.avoidsReserved baseAllocation.sourceNext freshAddress

/--
Transport a pending constructor through a target-only world extension and a
memory transition that preserves all pre-existing blocks.
-/
theorem transport
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation laterAllocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory laterMemory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (extension : allocation.Extends laterAllocation)
    (sameSourceFrontier :
      laterAllocation.sourceNext = allocation.sourceNext)
    (preservation :
      memory.PreservesExistingBlocks laterMemory)
    (targetNext_eq :
      laterMemory.nextBlock = laterAllocation.targetNext) :
    PendingConstructorRelationCore ids composites locals baseAllocation
      laterAllocation baseState sourceState sourceResult info sourceArguments
      targetResult initialized laterMemory where
  allocationExtension :=
    relation.allocationExtension.trans extension
  sourceNext_eq_extend :=
    sameSourceFrontier.trans relation.sourceNext_eq_extend
  baseNext_eq := relation.baseNext_eq
  baseWellFormed := relation.baseWellFormed
  sourceWellFormed := relation.sourceWellFormed
  sourceHeap_eq := relation.sourceHeap_eq
  sourceNext_eq :=
    relation.sourceNext_eq.trans sameSourceFrontier.symm
  sourceResult_eq := relation.sourceResult_eq
  readiness := relation.readiness
  arity := relation.arity
  objectArguments := relation.objectArguments
  avoidsReserved := by
    intro address below
    have earlierBelow :
        address < allocation.sourceNext := by
      simpa [sameSourceFrontier] using below
    rw [extension.toBlock_eq earlierBelow]
    exact relation.avoidsReserved address earlierBelow
  previousConstructors :=
    relation.previousConstructors.transport
      (by
        intro address object lookup
        have belowBase : address < baseAllocation.sourceNext := by
          simpa [relation.baseNext_eq] using
            relation.baseWellFormed.heapBelowNext address object lookup
        rw [relation.sourceNext_eq_extend]
        simpa [BlockAllocation.extend] using
          Nat.lt_trans belowBase
            (Nat.lt_succ_self baseAllocation.sourceNext))
      extension
      preservation
  callerLocals :=
    relation.callerLocals.ofPreservesExistingBlocks preservation
  targetNext_eq := targetNext_eq
  resultRelation :=
    relation.resultRelation.transport extension
  constructorPrefix :=
    relation.constructorPrefix.transport extension preservation
  constructorHeader :=
    relation.constructorHeader.transport
      relation.constructorPrefix.validBlock preservation
  scalarSuffixWritable :=
    relation.scalarSuffixWritable.ofAgreesAt
      (preservation.agrees _ relation.constructorPrefix.validBlock)

/--
Specialize pending-constructor transport to one target-only allocation.
-/
theorem growTarget
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {memory laterMemory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (preservation :
      memory.PreservesExistingBlocks laterMemory)
    (nextBlock_eq :
      laterMemory.nextBlock =
        FrontendHelpers.positiveSucc memory.nextBlock) :
    PendingConstructorRelationCore ids composites locals baseAllocation
      allocation.growTarget baseState sourceState sourceResult info sourceArguments
      targetResult initialized laterMemory := by
  apply relation.transport
      allocation.growTarget_extends
      rfl
      preservation
  calc
    laterMemory.nextBlock =
        FrontendHelpers.positiveSucc memory.nextBlock :=
      nextBlock_eq
    _ = FrontendHelpers.positiveSucc allocation.targetNext :=
      congrArg FrontendHelpers.positiveSucc relation.targetNext_eq
    _ = allocation.growTarget.targetNext := rfl

/-- Writable-slot preservation provides the next concrete setter assignment. -/
theorem nextFieldAssignment
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult sourceArgument : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult targetArgument : Value}
    {initialized : Nat}
    {memory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (field : sourceArguments[initialized]? = some sourceArgument) :
    ∃ assignedMemory,
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory baseAllocation.targetNext
        (Layout.constructorObjectFieldOffset initialized)
        .full targetArgument assignedMemory := by
  have inside := (List.getElem?_eq_some_iff.mp field).1
  have initializedFit : initialized < 256 := by
    have fieldLimit := relation.readiness.2.1
    rw [relation.arity] at inside
    simpa [RuntimeLimits.lean64] using
      Nat.lt_trans inside fieldLimit
  have writable :=
    relation.constructorPrefix.objectFieldWritable initialized
      (List.getElem?_eq_some_iff.mp field).1
  obtain ⟨assignedMemory, assignment⟩ :=
    memory.store_exists_of_validAccess .int64 baseAllocation.targetNext
      (Int.ofNat (8 + 8 * initialized)) targetArgument writable
  refine ⟨assignedMemory, ?_⟩
  unfold Memory.assign
  simp only [Memory.assignLocation, Memory.State.storePointer_eq,
    ProjectionHeaderClight.objectPointerType, accessMode]
  rw [constructorObjectFieldOffset_intOfNat initialized initializedFit]
  exact assignment

/--
One exact constructor-field assignment preserves the successor world and
advances its initialized prefix.
-/
theorem advance
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {sourceResult : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    {initialized : Nat}
    {sourceArgument : SourceValue}
    {targetArgument : Value}
    {memory assignedMemory : Memory.State}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (field : sourceArguments[initialized]? = some sourceArgument)
    (represented :
      allocation.ValueRelation sourceArgument targetArgument)
    (assignment :
      Memory.assign composites
        (ProjectionHeaderClight.objectPointerType ids)
        memory baseAllocation.targetNext
        (Layout.constructorObjectFieldOffset initialized)
        .full targetArgument assignedMemory) :
    PendingConstructorRelationCore ids composites locals baseAllocation allocation
      baseState sourceState sourceResult info sourceArguments targetResult
      (initialized + 1) assignedMemory where
  allocationExtension := relation.allocationExtension
  sourceNext_eq_extend := relation.sourceNext_eq_extend
  baseNext_eq := relation.baseNext_eq
  baseWellFormed := relation.baseWellFormed
  sourceWellFormed := relation.sourceWellFormed
  sourceHeap_eq := relation.sourceHeap_eq
  sourceNext_eq := relation.sourceNext_eq
  sourceResult_eq := relation.sourceResult_eq
  readiness := relation.readiness
  arity := relation.arity
  objectArguments := relation.objectArguments
  avoidsReserved := relation.avoidsReserved
  previousConstructors := by
    intro address object objectFields usizeFields scalarBytes lookup payload
    apply
      (relation.previousConstructors address object objectFields usizeFields
        scalarBytes lookup payload).assignOther
    · exact relation.freshBlock_ne_previous lookup
    · exact assignment
  callerLocals :=
    localAllocationInvariant_assignConcrete
      relation.callerLocals assignment
  targetNext_eq := by
    rw [Memory.nextBlock_assignLocation assignment]
    exact relation.targetNext_eq
  resultRelation := relation.resultRelation
  constructorPrefix := by
    apply relation.constructorPrefix.advance
    · have fieldInBounds := (List.getElem?_eq_some_iff.mp field).1
      have fieldLimit := relation.readiness.2.1
      rw [relation.arity] at fieldInBounds
      simpa [RuntimeLimits.lean64] using
        Nat.lt_trans fieldInBounds fieldLimit
    · exact field
    · exact represented
    · exact relation.objectArguments sourceArgument
        (List.mem_of_getElem? field)
    · exact assignment
  constructorHeader := by
    apply relation.constructorHeader.objectFieldAssignment (ids := ids)
    · have fieldInBounds := (List.getElem?_eq_some_iff.mp field).1
      have fieldLimit := relation.readiness.2.1
      rw [relation.arity] at fieldInBounds
      simpa [RuntimeLimits.lean64] using
        Nat.lt_trans fieldInBounds fieldLimit
    · exact assignment
  scalarSuffixWritable :=
    relation.scalarSuffixWritable.ofAssign assignment

end PendingConstructorRelationCore

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Paired source and generated-C constructor allocation

This module proves the exact transition from a world-indexed generated
function state to a pending constructor. One source heap address and one
CompCert block are allocated together, so the resulting relation is indexed
by `baseAllocation.extend`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

namespace PendingConstructorRelationCore

/--
One concrete `lean_alloc_ctor` transition establishes the empty constructor
prefix in the paired successor world.
-/
theorem ofAllocation
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation : BlockAllocation}
    {baseState : Runtime.State}
    {memory allocatedMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    (relation :
      GeneratedFunctionStateRelation ids composites locals baseAllocation
        baseState memory)
    (readiness : CtorReady RuntimeLimits.lean64 info)
    (arity : sourceArguments.length = info.size)
    (objectArguments : Runtime.allObjectValues sourceArguments)
    (argumentsAllocated :
      ∀ (index : Nat) (sourceValue : SourceValue),
        sourceArguments[index]? = some sourceValue →
          ValueAllocatedBelow baseAllocation.sourceNext sourceValue)
    (transition :
      ConstructorAllocationMemory memory allocatedMemory
        info.cidx info.size info.usize info.ssize) :
    PendingConstructorRelationCore ids composites locals baseAllocation
      baseAllocation.extend
      baseState
      (baseState.allocateConstructor info sourceArguments).1
      (baseState.allocateConstructor info sourceArguments).2
      info sourceArguments
      (.pointer memory.nextBlock Offset.zero)
      0 allocatedMemory where
  allocationExtension := BlockAllocation.Extends.refl baseAllocation.extend
  sourceNext_eq_extend := rfl
  baseNext_eq := relation.runtime.sourceNext_eq
  baseWellFormed := relation.runtime.sourceWellFormed
  sourceWellFormed :=
    baseState.allocateConstructor_wellFormed
      RuntimeLimits.lean64 info sourceArguments
      relation.runtime.sourceWellFormed
      readiness arity objectArguments
  sourceHeap_eq := rfl
  sourceNext_eq := by
    change baseState.next + 1 = baseAllocation.sourceNext + 1
    exact
      congrArg (fun next => next + 1)
        relation.runtime.sourceNext_eq
  sourceResult_eq := rfl
  readiness := readiness
  arity := arity
  objectArguments := objectArguments
  avoidsReserved := by
    apply
      baseAllocation.embedding.extend_avoids
        relation.runtime.avoidsReserved
    intro localBlock
    rcases localBlock with ⟨identifier, type, lookup⟩
    have valid := relation.callerLocals.blockValid lookup
    have different :=
      memory.validBlock_ne_nextBlock baseAllocation.targetNext valid
    exact different relation.runtime.targetNext_eq.symm
  previousConstructors :=
    relation.runtime.constructors.transport
      (fun address object lookup =>
        relation.runtime.heapAddressBelow lookup)
      baseAllocation.extend_extends
      transition.preservesExistingBlocks
  callerLocals :=
    relation.callerLocals.ofPreservesExistingBlocks
      transition.preservesExistingBlocks
  targetNext_eq := by
    simpa [BlockAllocation.extend, relation.runtime.targetNext_eq] using
      transition.nextBlock
  resultRelation := by
    change
      EmbeddedValueRelation baseAllocation.extend.embedding
        (.heap baseState.next)
        (.pointer memory.nextBlock Offset.zero)
    rw [EmbeddedValueRelation.heap_iff]
    constructor
    · rw [relation.runtime.sourceNext_eq]
      simp [BlockAllocation.extend]
    · rw [relation.runtime.sourceNext_eq,
        BlockAllocation.extend_new,
        ← relation.runtime.targetNext_eq]
  constructorPrefix := {
    validBlock := by
      rw [← relation.runtime.targetNext_eq]
      exact transition.validBlock
    tagFits :=
      Nat.lt_of_le_of_lt readiness.1 (by decide)
    tagRead := by
      rw [← relation.runtime.targetNext_eq]
      exact
        transition.tagRead
          (Nat.lt_of_le_of_lt readiness.1 (by decide))
    initialized_le := Nat.zero_le _
    objectFieldWritable := by
      intro index inside
      rw [← relation.runtime.targetNext_eq]
      apply transition.objectFieldWritable index
      simpa [arity] using inside
    objectFieldRead := by
      intro index sourceValue before _field
      omega
    objectFieldsAllocated := by
      intro index sourceValue field
      apply ValueAllocatedBelow.mono
        (earlier := baseAllocation.sourceNext)
        (later := baseAllocation.extend.sourceNext)
      · simp [BlockAllocation.extend]
      · exact argumentsAllocated index sourceValue field
  }
  constructorHeader := {
    rcRead := by
      refine ⟨1, ?_, ?_⟩
      · have one_eq : (1 : Int32).toUInt32 = Word32.one := by decide
        rw [← relation.runtime.targetNext_eq, one_eq]
        exact transition.referenceCountRead
      · exact
          (⟨by decide, by decide⟩ :
            LeanCodegen.Runtime.RefCount.Encodes (.singleThreaded 1) 1)
    headerWordRead := by
      rw [← relation.runtime.targetNext_eq]
      exact transition.headerRead
    storage := by
      rw [← relation.runtime.targetNext_eq]
      exact .heap transition.rangePermission_nextBlock transition.sizeWordRead
  }
  scalarSuffixWritable := by
    rw [← relation.runtime.targetNext_eq]
    exact transition.scalarSuffixWritable

end PendingConstructorRelationCore

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Completing a constructor in an evolving allocation world

After every `lean_ctor_set` call has initialized its field, the pending
constructor becomes the representation of the fresh source heap object. Old
heap objects were already transported into the paired successor world, so the
ordinary world-indexed generated-function invariant is restored directly.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

namespace PendingConstructorRelationCore

/--
A fully initialized pending constructor restores the generated-function state
relation in the exact paired successor world.
-/
theorem stateRelation_and_valueRelation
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
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (allInitialized : initialized = sourceArguments.length) :
    GeneratedFunctionStateRelation ids composites locals
        allocation sourceState memory ∧
      allocation.ValueRelation sourceResult targetResult := by
  refine ⟨?_, relation.resultRelation⟩
  exact {
    runtime := {
      sourceNext_eq := relation.sourceNext_eq
      targetNext_eq := relation.targetNext_eq
      sourceWellFormed := relation.sourceWellFormed
      avoidsReserved := relation.avoidsReserved
      constructors := by
        intro address object objectFields usizeFields scalarBytes
          lookup payload
        rw [relation.sourceHeap_eq] at lookup
        by_cases fresh : address = baseState.next
        · subst address
          have object_eq :
              object =
                Runtime.HeapObject.initialConstructor
                  info sourceArguments := by
            apply Option.some.inj
            exact
              lookup.symm.trans
                (Runtime.State.allocateConstructor_lookup
                  baseState info sourceArguments)
          subst object
          change
            Runtime.Payload.constructor sourceArguments
                (List.replicate info.usize 0)
                (List.replicate info.ssize 0) =
              Runtime.Payload.constructor objectFields usizeFields
                scalarBytes at payload
          injection payload with fields_eq usize_eq scalar_eq
          subst objectFields
          subst usizeFields
          subst scalarBytes
          have freshAddressExtended :
              baseAllocation.sourceNext <
                baseAllocation.extend.sourceNext := by
            simp [BlockAllocation.extend]
          have freshImage :
              allocation.embedding baseAllocation.sourceNext =
                baseAllocation.targetNext := by
            rw [relation.allocationExtension.toBlock_eq
              freshAddressExtended]
            exact baseAllocation.extend_new
          rw [relation.baseNext_eq, freshImage]
          refine { toEmbeddedConstructorRelation := ?_, headerRead := ?_ }
          · simpa [Runtime.HeapObject.initialConstructor] using
              relation.constructorPrefix.embeddedConstructorRelation allInitialized
          · simpa only [List.length_replicate, relation.arity] using
              relation.constructorHeader
        · have previousLookup :
              baseState.heap address = some object := by
            simpa [Runtime.State.allocateConstructor,
              Runtime.State.allocate, Runtime.Heap.insert, fresh] using
              lookup
          exact
            relation.previousConstructors address object objectFields
              usizeFields scalarBytes previousLookup payload
    }
    callerLocals := relation.callerLocals
  }

end PendingConstructorRelationCore

end LeanCodegen.CompCert.V318.Concrete.Runtime

/-!
## Binding a world-indexed pending constructor to a generated local

After `lean_alloc_ctor` returns, generated Clight stores the fresh pointer in
the automatic variable for the enclosing LCNF let. The atomic source
allocation performs the matching source-local write at the same boundary.

This module proves that the store preserves the pending-constructor invariant
in the paired successor world. The generated local block is reserved by the
caller frame, so it is distinct from the fresh constructor block and every
previously represented heap block.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC

namespace PendingConstructorRelationCore

/--
One generated-local assignment and the matching source-local write preserve a
partially initialized constructor in the paired successor world.
-/
theorem writeAssignLocal
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : Runtime.State}
    {sourceResult sourceValue : SourceValue}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult assignedValue : Value}
    {initialized : Nat}
    {memory assignedMemory : Memory.State}
    {identifier : Clight.Ident}
    {block : Block}
    {type : Clight.CType}
    {offset : Offset}
    {bitfield : Bitfield}
    (relation :
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
        baseState sourceState sourceResult info sourceArguments targetResult
        initialized memory)
    (lookup : locals identifier = some (block, type))
    (fvarId : Lean.FVarId)
    (assignment :
      Memory.assign composites type memory block offset bitfield assignedValue
        assignedMemory) :
    PendingConstructorRelationCore ids composites locals baseAllocation allocation
      baseState (sourceState.write fvarId sourceValue)
      sourceResult info sourceArguments targetResult initialized
      assignedMemory where
  allocationExtension := relation.allocationExtension
  sourceNext_eq_extend := relation.sourceNext_eq_extend
  baseNext_eq := relation.baseNext_eq
  baseWellFormed := relation.baseWellFormed
  sourceWellFormed := relation.sourceWellFormed.write fvarId sourceValue
  sourceHeap_eq := relation.sourceHeap_eq
  sourceNext_eq := relation.sourceNext_eq
  sourceResult_eq := relation.sourceResult_eq
  readiness := relation.readiness
  arity := relation.arity
  objectArguments := relation.objectArguments
  avoidsReserved := relation.avoidsReserved
  previousConstructors :=
    relation.previousConstructors.assignReserved
      (by
        intro address object lookup
        have belowBase : address < baseAllocation.sourceNext := by
          simpa [relation.baseNext_eq] using
            relation.baseWellFormed.heapBelowNext address object lookup
        rw [relation.sourceNext_eq_extend]
        simpa [BlockAllocation.extend] using
          Nat.lt_trans belowBase (Nat.lt_succ_self baseAllocation.sourceNext))
      relation.avoidsReserved
      ⟨identifier, type, lookup⟩
      assignment
  callerLocals :=
    localAllocationInvariant_assignConcrete
      relation.callerLocals assignment
  targetNext_eq := by
    rw [Memory.nextBlock_assignLocation assignment]
    exact relation.targetNext_eq
  resultRelation := relation.resultRelation
  constructorPrefix := by
    apply relation.constructorPrefix.assignOther
    · intro equal
      apply relation.freshBlock_not_local
      exact ⟨identifier, type, equal ▸ lookup⟩
    · exact assignment
  constructorHeader := by
    apply relation.constructorHeader.assignOther
    · intro equal
      apply relation.freshBlock_not_local
      exact ⟨identifier, type, equal ▸ lookup⟩
    · exact assignment
  scalarSuffixWritable :=
    relation.scalarSuffixWritable.ofAssign assignment

end PendingConstructorRelationCore

end LeanCodegen.CompCert.V318.Concrete.Runtime
