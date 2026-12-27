/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Locals
public import CertiLean.Passes.Boxing.Basic
public import CertiLean.Runtime.Concrete.Ctor
public import CertiLean.Simulation.Locals.Declared

import all CertiLean.Runtime.Box

/-!
# Concrete world state

The world-indexed state relation and its parts: the generated local frame, value
types, the state inside one generated function with its local cleanup, object
destinations, and the paired allocations of boxed scalars, MPZ naturals, strings
and other objects.
-/

@[expose] public section

/-!
## Generated local-frame blocks

This small shared module identifies the CompCert blocks owned by one generated
Clight local environment. Both the legacy fixed-map relation and the evolving
world-indexed relation use the same predicate.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318

/-- Blocks owned by one Clight local environment. -/
def LocalBlock
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (block : Block) : Prop :=
  ∃ identifier type, locals identifier = some (block, type)

/--
Every block enumerated by Clight's exact `blocks_of_env` list belongs to the
generated local frame.
-/
theorem localBlock_of_mem_blocksOfLocals
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {range : Block × Int × Int}
    (member : range ∈ Concrete.blocksOfLocals composites locals) :
    LocalBlock locals range.1 := by
  simp only [Concrete.blocksOfLocals] at member
  obtain ⟨binding, bindingMember, rangeEquation⟩ :=
    List.mem_map.mp member
  subst range
  exact
    ⟨binding.1, binding.2.2,
      (locals.elementsLookup binding.1 binding.2).mp bindingMember⟩

/--
One concrete assignment preserves a generated frame's allocation invariant
for an arbitrary composite environment.
-/
theorem localAllocationInvariant_assignConcrete
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory assignedMemory : Memory.State}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (invariant :
      Memory.LocalAllocationInvariant composites locals memory)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield
        assignedValue assignedMemory) :
    Memory.LocalAllocationInvariant composites locals assignedMemory where
  blockValid := by
    intro identifier block type lookup
    have before := invariant.blockValid lookup
    rw [Memory.State.validBlock,
      Memory.nextBlock_assignLocation assignment]
    exact before
  rangeFreeable := by
    intro identifier block type lookup
    rw [Memory.rangePermission_assignLocation assignment]
    exact invariant.rangeFreeable lookup
  scalarWritable := by
    intro identifier block type chunk lookup accessEquation
    rw [Memory.validAccess_assignLocation assignment]
    exact invariant.scalarWritable lookup accessEquation
  arrayElementWritable := by
    intro identifier block elementType length attributes chunk index
      lookup accessEquation inside indexFit
    rw [Memory.validAccess_assignLocation assignment]
    exact
      invariant.arrayElementWritable lookup accessEquation inside indexFit

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Generated-C types of runtime values

Case dispatch may observe tagged and heap values independently of the local's
declared type. Returning a local has a stronger requirement: its concrete
value must already use the representation selected by that type.

`GeneratedValueType` records exactly that representation invariant. Object
values require a source type that emits to `lean_object *`; direct scalars use
their canonical impure LCNF type. The relation implies the weaker case-typing
judgment and proves that the related concrete value is canonical for the exact
Clight type generated from the source type.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- Source type of one value stored in a generated C local. -/
inductive GeneratedValueType : Runtime.Value → Expr → Prop where
  | tagged
      (payload : Nat)
      (sourceType : Expr)
      (emission :
        Direct.ofImpureType sourceType =
          .ok Surface.CType.leanObjectPointer) :
      GeneratedValueType (.tagged payload) sourceType
  | heap
      (address : Runtime.Address)
      (sourceType : Expr)
      (emission :
        Direct.ofImpureType sourceType =
          .ok Surface.CType.leanObjectPointer) :
      GeneratedValueType (.heap address) sourceType
  | scalar
      (value : Runtime.Scalar) :
      GeneratedValueType (.scalar value) value.impureType

namespace GeneratedValueType

/-- Generated-local typing entails the weaker fact needed by case dispatch. -/
theorem caseTypeCompatible
    {value : Runtime.Value}
    {sourceType : Expr}
    (typed : GeneratedValueType value sourceType) :
    value.CaseTypeCompatible sourceType := by
  cases typed with
  | tagged payload _ _ =>
      exact .tagged payload
  | heap address _ _ =>
      exact .heap address
  | scalar value =>
      exact value.caseTypeCompatible

/-- A direct scalar's generated-local type is its canonical impure type. -/
theorem scalarType
    {value : Runtime.Scalar}
    {sourceType : Expr}
    (typed : GeneratedValueType (.scalar value) sourceType) :
    sourceType = value.impureType := by
  cases typed
  rfl

/--
The concrete value related to a generated local is canonical for the exact
Clight type obtained from that local's source type.
-/
theorem canonicalFor
    {blocks : SourceAddress → Block}
    {sourceValue : Runtime.Value}
    {sourceType : Expr}
    {surfaceType : Surface.CType}
    {targetType : Clight.CType}
    {targetValue : Value}
    (typed : GeneratedValueType sourceValue sourceType)
    (sourceEmission :
      Direct.ofImpureType sourceType = .ok surfaceType)
    (targetEmission :
      ToClight.ofType LP64ClightContext.context surfaceType =
        .ok targetType)
    (related :
      ValueRelation blocks sourceValue targetValue) :
    Scalar.CanonicalFor targetType targetValue := by
  cases typed with
  | tagged payload sourceType objectEmission =>
      have surfaceType_eq :
          surfaceType = Surface.CType.leanObjectPointer :=
        Except.ok.inj (sourceEmission.symm.trans objectEmission)
      subst surfaceType
      have targetType_eq :
          targetType =
            RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context :=
        Except.ok.inj
          (targetEmission.symm.trans
            (CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer
              LP64ClightContext.context))
      subst targetType
      simpa [RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType, ToClight.pointerType] using
        related.canonicalFor_objectPointer (by trivial)
          LP64ClightContext.context.leanObjectType Clight.noAttr
  | heap address sourceType objectEmission =>
      have surfaceType_eq :
          surfaceType = Surface.CType.leanObjectPointer :=
        Except.ok.inj (sourceEmission.symm.trans objectEmission)
      subst surfaceType
      have targetType_eq :
          targetType =
            RuntimeHeaderClight.objectPointerType
              LP64ClightContext.context :=
        Except.ok.inj
          (targetEmission.symm.trans
            (CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer
              LP64ClightContext.context))
      subst targetType
      simpa [RuntimeHeaderClight.objectPointerType,
        InitializationHeaderClight.objectPointerType, ToClight.pointerType] using
        related.canonicalFor_objectPointer (by trivial)
          LP64ClightContext.context.leanObjectType Clight.noAttr
  | scalar value =>
      cases value <;> cases related
      all_goals
        -- Over `ofImpureType?`'s own match; the `ImpureType` patterns' match equations stay out of the closure.
        unfold Direct.ofImpureType Direct.ofImpureType? at sourceEmission
        supported_cases at sourceEmission
        cases sourceEmission
        simp [ToClight.ofType, LP64ClightContext.context,
          Surface.TargetModel.lp64, ToClight.sizeType, ToClight.intType,
          Pure.pure, Except.pure] at targetEmission
        subst targetType
        subst_vars
        simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits,
          FixedWidth.zeroExtend]

end GeneratedValueType

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Concrete object destinations for lets

This module identifies the exact Clight type of any object-represented local
created by the declaration pass. It is shared by every world-indexed
let proof whose generated assignment stores a Lean object value.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
An object-represented let local has exactly the concrete runtime
object-pointer type.
-/
theorem letObjectDestinationType
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration)
    (objectType : Direct.isObjectType declaration.type = true) :
    destination.generatedLocal.binding.type =
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context := by
  have surfaceType :
      Direct.ofImpureType declaration.type =
        .ok .leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectType
  have destinationSurfaceType :
      destination.destinationSurfaceType = .leanObjectPointer :=
    Except.ok.inj (destination.typeEmission.symm.trans surfaceType)
  have translatedObject :
      ToClight.ofType LP64ClightContext.context
          destination.destinationSurfaceType =
        .ok
          (RuntimeHeaderClight.objectPointerType
            LP64ClightContext.context) := by
    rw [destinationSurfaceType]
    exact
      CertiLean.EmitC.RuntimeHeaderClight.ofType_leanObjectPointer
        LP64ClightContext.context
  exact
    Except.ok.inj
      (destination.generatedLocal.typeTranslation.symm.trans
        translatedObject)

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Runtime states indexed by an allocation world

This relation ties the abstract Lean heap frontier, the concrete CompCert
block frontier, and the finite address embedding together. Target-only helper
allocation advances only the concrete side and therefore produces a later
world with the same source frontier.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- Direct source-state to generated-C memory correspondence in one world. -/
structure AllocationStateRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (reserved : Block → Prop)
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (memory : Memory.State) : Prop where
  sourceNext_eq :
    source.next = allocation.sourceNext
  targetNext_eq :
    memory.nextBlock = allocation.targetNext
  sourceWellFormed :
    source.WellFormed RuntimeLimits.lean64
  avoidsReserved :
    allocation.embedding.Avoids reserved
  constructors :
    EmbeddedConstructorHeapRelation ids allocation.embedding source.heap memory

namespace AllocationStateRelation

section HeapAddressBelow

variable
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (relation :
      AllocationStateRelation ids reserved allocation source memory)
    {address : SourceAddress}
    {object : Runtime.HeapObject}

include ids reserved allocation source memory relation address object

/-- Every allocated source object address belongs to the current world. -/
theorem heapAddressBelow
    (lookup : source.heap address = some object) :
    address < allocation.sourceNext := by
  rw [← relation.sourceNext_eq]
  exact relation.sourceWellFormed.heapBelowNext address object lookup

/-- Every allocated source object maps to a valid concrete block. -/
theorem heapBlockValid
    (lookup : source.heap address = some object) :
    memory.validBlock (allocation.embedding address) := by
  unfold Memory.State.validBlock
  rw [relation.targetNext_eq]
  exact
    allocation.embedding.maps_below
      (relation.heapAddressBelow lookup)

/-- Every allocated source heap block is outside reserved generated storage. -/
theorem heapBlock_not_reserved
    (lookup : source.heap address = some object) :
    ¬ reserved (allocation.embedding address) :=
  relation.avoidsReserved address
    (relation.heapAddressBelow lookup)

end HeapAddressBelow

/--
A matching source-local write and target assignment to reserved generated
storage preserve the same allocation world.
-/
theorem writeAssignReserved
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory assignedMemory : Memory.State}
    {assignedBlock : Block}
    {composites : CompositeEnvironment}
    {assignedType : Clight.CType}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      AllocationStateRelation ids reserved allocation source memory)
    (fvarId : Lean.FVarId)
    (sourceValue : Runtime.Value)
    (assignedReserved : reserved assignedBlock)
    (assignment :
      Memory.assign composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    AllocationStateRelation ids reserved allocation
      (source.write fvarId sourceValue) assignedMemory where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := by
    rw [Memory.nextBlock_assignLocation assignment]
    exact relation.targetNext_eq
  sourceWellFormed :=
    relation.sourceWellFormed.write fvarId sourceValue
  avoidsReserved := relation.avoidsReserved
  constructors := by
    change
      EmbeddedConstructorHeapRelation ids allocation.embedding source.heap
        assignedMemory
    apply relation.constructors.assignReserved
      (fun address object lookup =>
        relation.heapAddressBelow lookup)
      relation.avoidsReserved assignedReserved assignment

/--
Freeing ranges wholly contained in reserved generated storage preserves the
same source state and allocation world.
-/
theorem freeListReserved
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory freed : Memory.State}
    {ranges : List (Block × Int × Int)}
    (relation :
      AllocationStateRelation ids reserved allocation source memory)
    (rangesReserved :
      ∀ range ∈ ranges, reserved range.1)
    (freedEquation :
      memory.freeList ranges = some freed) :
    AllocationStateRelation ids reserved allocation source freed where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := by
    rw [memory.nextBlock_freeList freedEquation]
    exact relation.targetNext_eq
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors :=
    relation.constructors.freeListReserved
      (fun address object lookup =>
        relation.heapAddressBelow lookup)
      relation.avoidsReserved rangesReserved freedEquation

/--
Preservation through arbitrary target-only activity. The later world uses the
final concrete frontier while retaining every source-address image.
-/
theorem preserveTarget
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {earlier later : Memory.State}
    (relation :
      AllocationStateRelation ids reserved allocation source earlier)
    (preservation :
      earlier.PreservesExistingBlocks later) :
    ∃ laterAllocation,
      allocation.Extends laterAllocation ∧
        laterAllocation.sourceNext = allocation.sourceNext ∧
        AllocationStateRelation ids reserved laterAllocation source later := by
  have bound :
      allocation.targetNext.toNat ≤ later.nextBlock.toNat := by
    rw [← relation.targetNext_eq]
    exact preservation.frontierMonotone
  let laterAllocation := allocation.weakenTarget later.nextBlock bound
  refine
    ⟨laterAllocation,
      allocation.weakenTarget_extends later.nextBlock bound,
      rfl,
      ?_⟩
  exact {
    sourceNext_eq := relation.sourceNext_eq
    targetNext_eq := rfl
    sourceWellFormed := relation.sourceWellFormed
    avoidsReserved :=
      allocation.embedding.weakenTarget_avoids
        bound relation.avoidsReserved
    constructors :=
      relation.constructors.transport
        (by
          intro address object lookup
          exact relation.heapAddressBelow lookup)
        (allocation.weakenTarget_extends later.nextBlock bound)
        preservation
  }

end AllocationStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed state inside one generated function

This is the direct pre-`SimplLocals` state relation. It combines the evolving
Lean-address to CompCert-block world with the allocation invariant for the
generated function's concrete local blocks.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- World-indexed state carried during generated function execution. -/
structure GeneratedFunctionStateRelation
    (ids : ProjectionHeaderClight.Identifiers)
    (composites : CompositeEnvironment)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (allocation : BlockAllocation)
    (source : Runtime.State)
    (memory : Memory.State) : Prop where
  runtime :
    AllocationStateRelation ids (LocalBlock locals) allocation source memory
  callerLocals :
    Memory.LocalAllocationInvariant composites locals memory

namespace GeneratedFunctionStateRelation

/-- A local lookup witnesses ownership by the generated function frame. -/
theorem localBlock
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (_relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        source memory)
    {identifier : Clight.Ident}
    {block : Block}
    {type : Clight.CType}
    (lookup : locals identifier = some (block, type)) :
    LocalBlock locals block :=
  ⟨identifier, type, lookup⟩

/-- Expose the exact constructor heap used by case and projection execution. -/
theorem constructors
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        source memory) :
    EmbeddedConstructorHeapRelation ids allocation.embedding source.heap memory :=
  relation.runtime.constructors

/--
One assignment to a generated local and the matching source-local write
preserve the complete relation in the same allocation world.
-/
theorem writeAssignLocal
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {memory assignedMemory : Memory.State}
    {identifier : Clight.Ident}
    {block : Block}
    {type : Clight.CType}
    {offset : Offset}
    {bitfield : Bitfield}
    {assignedValue : Value}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        source memory)
    (lookup : locals identifier = some (block, type))
    (fvarId : Lean.FVarId)
    (sourceValue : Runtime.Value)
    (assignment :
      Memory.assign composites type memory block offset bitfield assignedValue
        assignedMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation
      (source.write fvarId sourceValue) assignedMemory where
  runtime :=
    relation.runtime.writeAssignReserved fvarId sourceValue
      (relation.localBlock lookup) assignment
  callerLocals :=
    localAllocationInvariant_assignConcrete
      relation.callerLocals assignment

/--
Transport the complete generated-function relation through target-only helper
activity, returning the concrete later allocation world.
-/
theorem preserveTarget
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source : Runtime.State}
    {earlier later : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        source earlier)
    (preservation :
      earlier.PreservesExistingBlocks later) :
    ∃ laterAllocation,
      allocation.Extends laterAllocation ∧
        laterAllocation.sourceNext = allocation.sourceNext ∧
        GeneratedFunctionStateRelation ids composites locals laterAllocation
          source later := by
  rcases relation.runtime.preserveTarget preservation with
    ⟨laterAllocation, extension, sourceNext, runtime⟩
  exact
    ⟨laterAllocation, extension, sourceNext,
      {
        runtime := runtime
        callerLocals :=
          relation.callerLocals.ofPreservesExistingBlocks preservation
      }⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Paired source and target allocation for an allocating scalar box

The specialized scalar-boxing helpers allocate one source heap object and one
CompCert block together. The ordinary world relation records the new object as
a tag-zero constructor with no object fields. A separate boxed-scalar relation
records the exact initialized scalar suffix used by unboxing.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace GeneratedFunctionStateRelation

/--
Pair one abstract boxed-scalar allocation with the exact concrete helper
transition and extend both allocation frontiers once.
-/
theorem allocateBoxedScalar
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        sourceState memory)
    (scalar : AllocatingBoxedScalar)
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    GeneratedFunctionStateRelation ids composites locals allocation.extend
        (sourceState.allocate
          (Runtime.HeapObject.initialBoxedScalar .little
            scalar.sourceScalar)).1
        finalMemory ∧
      allocation.extend.ValueRelation
        (sourceState.allocate
          (Runtime.HeapObject.initialBoxedScalar .little
            scalar.sourceScalar)).2
        (.pointer memory.nextBlock Offset.zero) ∧
      BoxedScalarRelation scalar finalMemory memory.nextBlock := by
  have sourceAllocatedWellFormed :
      (sourceState.allocate
          (Runtime.HeapObject.initialBoxedScalar .little
            scalar.sourceScalar)).1
        |>.WellFormed RuntimeLimits.lean64 :=
    sourceState.allocate_wellFormed
      (Runtime.HeapObject.initialBoxedScalar .little scalar.sourceScalar)
      relation.runtime.sourceWellFormed
      (Runtime.HeapObject.initialBoxedScalar_valid .little
        scalar.sourceScalar)
  have constructorsTransported :
      EmbeddedConstructorHeapRelation ids allocation.extend.embedding
        sourceState.heap finalMemory :=
    relation.runtime.constructors.transport
      (fun address previousObject lookup =>
        relation.runtime.heapAddressBelow lookup)
      allocation.extend_extends
      transition.preservesExistingBlocks
  have freshBlock_eq :
      allocation.extend.embedding sourceState.next =
        memory.nextBlock := by
    rw [relation.runtime.sourceNext_eq, BlockAllocation.extend_new,
      ← relation.runtime.targetNext_eq]
  refine ⟨?_, ?_, BoxedScalarRelation.ofAllocation transition⟩
  · exact {
      runtime := {
        sourceNext_eq := by
          change sourceState.next + 1 = allocation.sourceNext + 1
          exact
            congrArg (fun next => next + 1)
              relation.runtime.sourceNext_eq
        targetNext_eq := by
          simpa [BlockAllocation.extend, relation.runtime.targetNext_eq] using
            transition.nextBlock
        sourceWellFormed := sourceAllocatedWellFormed
        avoidsReserved := by
          apply
            allocation.embedding.extend_avoids
              relation.runtime.avoidsReserved
          intro localBlock
          rcases localBlock with ⟨identifier, type, lookup⟩
          have blockValid := relation.callerLocals.blockValid lookup
          have different :=
            memory.validBlock_ne_nextBlock allocation.targetNext blockValid
          exact different relation.runtime.targetNext_eq.symm
        constructors := by
          intro address candidate objectFields usizeFields scalarBytes
            lookup payload
          by_cases fresh : address = sourceState.next
          · subst address
            have object_eq :
                candidate =
                  Runtime.HeapObject.initialBoxedScalar .little
                    scalar.sourceScalar := by
              apply Option.some.inj
              exact
                lookup.symm.trans
                  (Runtime.State.allocate_lookup sourceState
                    (Runtime.HeapObject.initialBoxedScalar .little
                      scalar.sourceScalar))
            subst candidate
            have objectFields_eq :
                objectFields = [] :=
              scalar.initialObject_objectFields_eq payload
            subst objectFields
            have lengths :
                usizeFields.length = scalar.usizeFields ∧
                  scalarBytes.length = scalar.scalarBytes := by
              rw [scalar.initialObject_eq] at payload
              cases scalar <;>
                (injection payload with _objectFields_eq usize_eq scalar_eq
                 subst usize_eq
                 subst scalar_eq
                 exact ⟨rfl, rfl⟩)
            have initialHeader :
                (Runtime.HeapObject.initialBoxedScalar .little
                    scalar.sourceScalar).header =
                  { references := .singleThreaded 1, tag := 0, other := 0 } := by
              cases scalar <;>
                rfl
            exact {
              layout := {
                validBlock := by
                  rw [freshBlock_eq]
                  exact transition.validBlock
                tagFits := by
                  rw [scalar.initialObject_tag]
                  decide
                tagRead := by
                  rw [scalar.initialObject_tag, freshBlock_eq]
                  have zero_eq :
                      UInt32.ofNat 0 = Word32.zero := by
                    decide
                  simpa only [zero_eq] using transition.tagRead
                objectFieldRead := by
                  intro index sourceValue field
                  simp at field
              }
              objectFieldsAllocated := by
                intro index sourceValue field
                simp at field
              headerRead := {
                rcRead := by
                  refine ⟨1, ?_, ?_⟩
                  · have one_eq : (1 : Int32).toUInt32 = Word32.one := by
                      decide
                    rw [freshBlock_eq, one_eq]
                    exact transition.referenceCountRead
                  · rw [initialHeader]
                    exact
                      (⟨by decide, by decide⟩ :
                        CertiLean.Runtime.RefCount.Encodes
                          (.singleThreaded 1) 1)
                headerWordRead := by
                  have word :
                      packedConstructorHeader
                          (Runtime.HeapObject.initialBoxedScalar .little
                            scalar.sourceScalar).header.tag
                          (Runtime.HeapObject.initialBoxedScalar .little
                            scalar.sourceScalar).header.other
                          (constructorBlockBytes
                            ([] : List SourceValue).length
                            usizeFields.length scalarBytes.length) =
                        0x00000010 := by
                    rw [lengths.1, lengths.2, initialHeader]
                    exact scalar.header_eq
                  rw [freshBlock_eq, word]
                  exact transition.headerRead
                storage := by
                  have bytes :
                      constructorBlockBytes ([] : List SourceValue).length
                          usizeFields.length scalarBytes.length =
                        16 := by
                    rw [lengths.1, lengths.2]
                    exact scalar.blockBytes_eq
                  refine .heap ?_ ?_
                  · rw [freshBlock_eq, bytes]
                    exact transition.rangePermission_nextBlock
                  · rw [freshBlock_eq, bytes]
                    exact transition.sizeWordRead
              }
            }
          · have previousLookup :
                sourceState.heap address = some candidate := by
              simpa [Runtime.State.allocate, Runtime.Heap.insert, fresh] using
                lookup
            exact
              constructorsTransported address candidate objectFields
                usizeFields scalarBytes previousLookup payload
      }
      callerLocals :=
        relation.callerLocals.ofPreservesExistingBlocks
          transition.preservesExistingBlocks
    }
  · change
      EmbeddedValueRelation allocation.extend.embedding
        (.heap sourceState.next)
        (.pointer memory.nextBlock Offset.zero)
    rw [EmbeddedValueRelation.heap_iff]
    constructor
    · rw [relation.runtime.sourceNext_eq]
      simp [BlockAllocation.extend]
    · exact
        congrArg
          (fun block => Value.pointer block Offset.zero)
          freshBlock_eq.symm

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Local cleanup for a world-indexed generated function

Returning from a generated Clight function frees its automatic-variable
blocks. Those blocks are reserved by the current world relation, so cleanup
preserves every represented source-heap object and both allocation frontiers.
The post-cleanup relation intentionally omits the live-local allocation
invariant.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- Memory and world relation after generated local cleanup. -/
structure GeneratedFunctionLocalCleanup
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State) : Type where
  finalMemory : Memory.State
  freeLocals :
    (clightModel program runtime).freeLocals
      ((clightModel program runtime).blocksOfLocals targetLocals)
      initialMemory finalMemory
  state :
    AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation
      sourceState finalMemory

namespace GeneratedFunctionStateRelation

/--
Free every generated local block while retaining the exact world-indexed
source heap relation.
-/
theorem cleanup
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    (blocksInjective : targetLocals.BlocksInjective) :
    Nonempty
      (GeneratedFunctionLocalCleanup program runtime projectionIds
        targetLocals allocation sourceState initialMemory) := by
  obtain ⟨finalMemory, freedEquation⟩ :=
    relation.callerLocals.freeLocalsExists
      (program := program) (runtime := runtime) blocksInjective
  refine
    ⟨{
      finalMemory := finalMemory
      freeLocals := ?_
      state := relation.runtime.freeListReserved
        (fun range member =>
          localBlock_of_mem_blocksOfLocals member)
        freedEquation
    }⟩
  change
    initialMemory.freeList
        (blocksOfLocals program.composites targetLocals) =
      some finalMemory
  exact freedEquation

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Paired source and target allocation for one non-constructor object

This module proves the world extension shared by runtime helpers that allocate
one string, MPZ, or other special object. The source object must be valid and
must not be a constructor payload, because the generated-function invariant
tracks constructor layouts exactly and treats other runtime-private layouts
through their dedicated refinement layer.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace AllocationStateRelation

/--
Allocate one valid non-constructor source object and one target object at the
fresh block `memory.nextBlock`, which no reserved block is (`fresh`): both
frontiers extend once, the world stays related at the same reserved blocks, and
the returned source address is related to the pointer to the fresh block. Every
world, every reserved set and every such object.
-/
theorem allocateNonConstructorObject
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    (relation :
      AllocationStateRelation ids reserved allocation sourceState memory)
    (fresh : ¬ reserved allocation.targetNext)
    (object : Runtime.HeapObject)
    (valid :
      object.Valid RuntimeLimits.lean64)
    (nonConstructor :
      ∀ objectFields usizeFields scalarBytes,
        object.payload ≠
          .constructor objectFields usizeFields scalarBytes)
    (transition :
      ObjectAllocationMemory memory finalMemory) :
    AllocationStateRelation ids reserved allocation.extend
        (sourceState.allocate object).1 finalMemory ∧
      allocation.extend.ValueRelation
        (sourceState.allocate object).2
        (.pointer memory.nextBlock Offset.zero) := by
  have constructorsTransported :
      EmbeddedConstructorHeapRelation ids allocation.extend.embedding
        sourceState.heap finalMemory :=
    relation.constructors.transport
      (fun address previousObject lookup => relation.heapAddressBelow lookup)
      allocation.extend_extends
      transition.preservesExistingBlocks
  refine ⟨{
      sourceNext_eq := by
        change sourceState.next + 1 = allocation.sourceNext + 1
        exact congrArg (fun next => next + 1) relation.sourceNext_eq
      targetNext_eq := by
        simpa [BlockAllocation.extend, relation.targetNext_eq] using
          transition.nextBlock
      sourceWellFormed :=
        sourceState.allocate_wellFormed object relation.sourceWellFormed valid
      avoidsReserved :=
        allocation.embedding.extend_avoids relation.avoidsReserved fresh
      constructors := by
        intro address candidate objectFields usizeFields scalarBytes lookup payload
        by_cases isFresh : address = sourceState.next
        · subst address
          have object_eq : candidate = object :=
            Option.some.inj
              (lookup.symm.trans (Runtime.State.allocate_lookup sourceState object))
          subst candidate
          exact False.elim ((nonConstructor objectFields usizeFields scalarBytes) payload)
        · have previousLookup : sourceState.heap address = some candidate := by
            simpa [Runtime.State.allocate, Runtime.Heap.insert, isFresh] using lookup
          exact constructorsTransported address candidate objectFields usizeFields
            scalarBytes previousLookup payload }, ?_⟩
  change
    EmbeddedValueRelation allocation.extend.embedding
      (.heap sourceState.next)
      (.pointer memory.nextBlock Offset.zero)
  rw [EmbeddedValueRelation.heap_iff]
  constructor
  · rw [relation.sourceNext_eq]
    simp [BlockAllocation.extend]
  · rw [relation.sourceNext_eq, BlockAllocation.extend_new, ← relation.targetNext_eq]

/--
Allocate a list of valid non-constructor objects one after another, each at
its own fresh memory block (`ObjectAllocationMemory.exists_transition`),
in a related world whose reserved blocks are valid: the world stays related at
the same reserved blocks, which stay valid, the allocation extends, the memory
preserves its existing blocks, every object of the source state stays in place,
and each listed object gets its own source address, holding it, related to the
pointer to its own block. Every world, every reserved set and every list.
-/
theorem allocateNonConstructorObjects
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} :
    ∀ (objects : List Runtime.HeapObject)
      {allocation : BlockAllocation}
      {sourceState : Runtime.State}
      {memory : Memory.State},
      AllocationStateRelation ids reserved allocation sourceState memory →
      (∀ block, reserved block → memory.validBlock block) →
      (∀ object ∈ objects, object.Valid RuntimeLimits.lean64) →
      (∀ object ∈ objects, ∀ objectFields usizeFields scalarBytes,
        object.payload ≠
          .constructor objectFields usizeFields scalarBytes) →
      ∃ (finalAllocation : BlockAllocation)
        (finalSource : Runtime.State)
        (finalMemory : Memory.State),
        AllocationStateRelation ids reserved finalAllocation finalSource
          finalMemory ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesExistingBlocks finalMemory ∧
        (∀ block, reserved block → finalMemory.validBlock block) ∧
        (∀ address object, sourceState.heap address = some object →
          finalSource.heap address = some object) ∧
        ∃ placed : List (Runtime.HeapObject × SourceAddress × Block),
          placed.map Prod.fst = objects ∧
          ∀ entry ∈ placed,
            finalSource.heap entry.2.1 = some entry.1 ∧
              finalAllocation.ValueRelation (.heap entry.2.1)
                (.pointer entry.2.2 Offset.zero)
  | [], allocation, sourceState, memory, relation, reservedValid, _, _ =>
    ⟨allocation, sourceState, memory, relation,
      BlockAllocation.Extends.refl allocation,
      Memory.State.PreservesExistingBlocks.refl memory, reservedValid,
      fun _ _ lookup => lookup, [], rfl, fun _ member => nomatch member⟩
  | object :: rest, allocation, sourceState, memory, relation, reservedValid, valid,
      nonConstructor => by
    obtain ⟨nextMemory, transition⟩ := ObjectAllocationMemory.exists_transition memory
    obtain ⟨nextRelation, related⟩ :=
      relation.allocateNonConstructorObject
        (fun reservedBlock =>
          memory.validBlock_ne_nextBlock allocation.targetNext
            (reservedValid _ reservedBlock) relation.targetNext_eq.symm)
        object (valid object (by simp)) (nonConstructor object (by simp)) transition
    obtain ⟨finalAllocation, finalSource, finalMemory, finalRelation, extension,
        preserves, finalValid, keeps, placed, placedObjects, placedRelated⟩ :=
      allocateNonConstructorObjects rest nextRelation
        (fun block reservedBlock =>
          transition.preservesExistingBlocks.validBlock (reservedValid block reservedBlock))
        (fun candidate member => valid candidate (by simp [member]))
        (fun candidate member => nonConstructor candidate (by simp [member]))
    refine ⟨finalAllocation, finalSource, finalMemory, finalRelation,
      (BlockAllocation.extend_extends allocation).trans extension,
      transition.preservesExistingBlocks.trans preserves, finalValid,
      fun address previous lookup => keeps address previous
        ((Runtime.State.allocate_preserves_lookup sourceState object address
          (Nat.ne_of_lt
            (relation.sourceWellFormed.heapBelowNext address previous lookup))).trans
          lookup),
      (object, sourceState.next, memory.nextBlock) :: placed,
      by simp [placedObjects], ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨keeps _ _ (Runtime.State.allocate_lookup sourceState object),
        BlockAllocation.ValueRelation.transport extension related⟩
    · exact placedRelated entry member

end AllocationStateRelation

namespace GeneratedFunctionStateRelation

/--
Allocate one valid non-constructor source object and one target object,
extend both frontiers once, and relate the returned pointers
(`AllocationStateRelation.allocateNonConstructorObject`: no local block of the
frame is the fresh block, and the frame's locals stay allocated).
-/
theorem allocateNonConstructorObject
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        sourceState memory)
    (object : Runtime.HeapObject)
    (valid :
      object.Valid RuntimeLimits.lean64)
    (nonConstructor :
      ∀ objectFields usizeFields scalarBytes,
        object.payload ≠
          .constructor objectFields usizeFields scalarBytes)
    (transition :
      ObjectAllocationMemory memory finalMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation.extend
        (sourceState.allocate object).1 finalMemory ∧
      allocation.extend.ValueRelation
        (sourceState.allocate object).2
        (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨runtime, related⟩ :=
    relation.runtime.allocateNonConstructorObject
      (fun ⟨_, _, lookup⟩ =>
        memory.validBlock_ne_nextBlock allocation.targetNext
          (relation.callerLocals.blockValid lookup) relation.runtime.targetNext_eq.symm)
      object valid nonConstructor transition
  exact ⟨⟨runtime,
    relation.callerLocals.ofPreservesExistingBlocks transition.preservesExistingBlocks⟩, related⟩

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Paired source and target allocation for a natural MPZ

A large natural literal allocates one fresh source heap object, while
`lean_cstr_to_nat` returns the old CompCert allocation frontier as a fresh
object pointer. This module proves that the two allocations extend the block
world together and restore the complete generated-function state relation.

The state invariant currently reads exact layouts only for
constructor objects. Consequently the private MPZ payload remains abstract,
while allocation, pointer identity, old-block preservation, and source
well-formedness are all proved exactly.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace GeneratedFunctionStateRelation

/--
One source MPZ allocation and one target MPZ allocation establish the paired
successor world and relate their returned object pointers.
-/
theorem allocateMPZ
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        sourceState memory)
    (value : Nat)
    (transition :
      ObjectAllocationMemory memory finalMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation.extend
        (sourceState.allocate (Runtime.HeapObject.initialMPZ value)).1
        finalMemory ∧
      allocation.extend.ValueRelation
        (sourceState.allocate (Runtime.HeapObject.initialMPZ value)).2
        (.pointer memory.nextBlock Offset.zero) :=
  relation.allocateNonConstructorObject
    (Runtime.HeapObject.initialMPZ value)
    (Runtime.HeapObject.initialMPZ_valid value)
    (by
      intro objectFields usizeFields scalarBytes
      simp [Runtime.HeapObject.initialMPZ])
    transition

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Paired source and target allocation for one string

The source literal model and the pinned runtime both allocate exactly one
string object. This module specializes the generic non-constructor allocation
theorem to `HeapObject.initialString`, retaining the exact source payload and
the paired returned pointers.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace GeneratedFunctionStateRelation

/--
One source string allocation and one target string allocation establish the
paired successor world and relate their returned object pointers.
-/
theorem allocateString
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation
        sourceState memory)
    (text : String)
    (transition :
      ObjectAllocationMemory memory finalMemory) :
    GeneratedFunctionStateRelation ids composites locals allocation.extend
        (sourceState.allocate (Runtime.HeapObject.initialString text)).1
        finalMemory ∧
      allocation.extend.ValueRelation
        (sourceState.allocate (Runtime.HeapObject.initialString text)).2
        (.pointer memory.nextBlock Offset.zero) :=
  relation.allocateNonConstructorObject
    (Runtime.HeapObject.initialString text)
    (Runtime.HeapObject.initialString_valid text)
    (by
      intro objectFields usizeFields scalarBytes
      simp [Runtime.HeapObject.initialString])
    transition

end GeneratedFunctionStateRelation

end CertiLean.CompCert.V318.Concrete.Runtime
