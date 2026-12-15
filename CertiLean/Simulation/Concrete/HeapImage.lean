/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Ctor.Pending

/-!
# Heap images at a function entry

A `HeapImage` lists the constructor objects that the arguments of a generated
function point to, children before parents. Each `ConstructorImage` has a tag
and object fields; a field is a boxed scalar or a reference to an earlier
object of the image. The image has no scalar or `usize` fields, and every
object keeps the reference count 1 of `lean_alloc_ctor`.

`HeapImage.source` allocates the objects in order from the empty source
state: the `i`-th object is at source address `i`. `HeapImage.target` builds
the C memory from an initial memory: for each object the memory of
`lean_alloc_ctor(tag, n, 0)` on the `LEAN_MIMALLOC` runtime
(`ConstructorImage.allocate_transition`) followed by the stores of its object
fields at offsets `8 + 8 * j`, in a fresh block; it also returns the pointers
to the objects.

`HeapImage.exists_stateRelation` relates the two in some world, for every
well-formed image and every initial memory, and relates the source and C
value of every image value. `GeneratedFunctionStateRelation.ofHeapImage`
transports this to the entry of a generated function called on the image
memory.

The module also holds the lemmas about the empty world and the concrete
`function_entry1` that these entries use.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The world of a source state with no allocated object. -/
def BlockAllocation.entry (targetNext : Block) : BlockAllocation where
  sourceNext := 0
  targetNext := targetNext
  embedding := {
    toBlock := fun _ => .one
    maps_below := fun below => absurd below (Nat.not_lt_zero _)
    injective_below := fun below => absurd below (Nat.not_lt_zero _) }

/--
A source state with an empty heap is related, in the entry world, to every
memory whose generated local blocks are allocated.
-/
theorem GeneratedFunctionStateRelation.ofEmptyHeap
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {source : Runtime.State}
    {memory : Memory.State}
    (heap_eq : source.heap = CertiLean.Runtime.Heap.empty)
    (next_eq : source.next = 0)
    (allocation : Memory.LocalAllocationInvariant composites locals memory) :
    GeneratedFunctionStateRelation ids composites locals
      (BlockAllocation.entry memory.nextBlock) source memory where
  runtime := {
    sourceNext_eq := next_eq
    targetNext_eq := rfl
    sourceWellFormed := {
      heapBelowNext := by
        intro address object found
        simp [heap_eq, CertiLean.Runtime.Heap.empty] at found
      validObjects := by
        intro address object found
        simp [heap_eq, CertiLean.Runtime.Heap.empty] at found }
    avoidsReserved := fun _ below => absurd below (Nat.not_lt_zero _)
    constructors := by
      intro address object objectFields usizeFields scalarBytes found
      simp [heap_eq, CertiLean.Runtime.Heap.empty] at found }
  callerLocals := allocation

/-- A state relation holds for every source state with the same heap and frontier. -/
theorem AllocationStateRelation.ofSameHeap
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source other : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (heap_eq : other.heap = source.heap)
    (next_eq : other.next = source.next) :
    AllocationStateRelation ids reserved allocation other memory where
  sourceNext_eq := next_eq.trans relation.sourceNext_eq
  targetNext_eq := relation.targetNext_eq
  sourceWellFormed := {
    heapBelowNext := by
      intro address object found
      rw [heap_eq] at found
      rw [next_eq]
      exact relation.sourceWellFormed.heapBelowNext address object found
    validObjects := by
      intro address object found
      rw [heap_eq] at found
      exact relation.sourceWellFormed.validObjects address object found }
  avoidsReserved := relation.avoidsReserved
  constructors := by
    rw [heap_eq]
    exact relation.constructors

/--
Every source address of a state relation maps below the memory frontier, so the
relation also avoids every block at or beyond that frontier.
-/
theorem AllocationStateRelation.reserveFrontier
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory) :
    AllocationStateRelation ids
      (fun block => memory.nextBlock.toNat ≤ block.toNat) allocation source
      memory where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := relation.targetNext_eq
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := by
    intro address below reserved
    have mapped := allocation.embedding.maps_below below
    have frontier :
        memory.nextBlock.toNat = allocation.targetNext.toNat :=
      congrArg Clight.Positive.toNat relation.targetNext_eq
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le mapped (frontier ▸ reserved))
  constructors := relation.constructors

/--
The concrete `function_entry1` preserves every block of its initial memory and
allocates every local block at or beyond the initial frontier.
-/
theorem functionEntry1_frame
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime)
        (allocator program runtime) function arguments initialMemory locals
        temps finalMemory) :
    initialMemory.PreservesExistingBlocks finalMemory ∧
      ∀ {block : Block}, LocalBlock locals block →
        initialMemory.nextBlock.toNat ≤ block.toNat := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      have blocks :=
        Memory.LocalBlockInvariant.ofAllocateVariables program runtime
          allocation
          (Memory.LocalBlockInvariant.empty program runtime initialMemory)
      refine ⟨?_, ?_⟩
      · exact
          Memory.State.PreservesExistingBlocks.ofBindParameters program
            runtime parameters
            (fun lookup valid =>
              Nat.lt_irrefl _
                (Nat.lt_of_lt_of_le valid (blocks.blockFresh lookup)))
            (Memory.State.PreservesExistingBlocks.ofAllocateVariables program
              runtime allocation)
      · rintro block ⟨identifier, type, lookup⟩
        exact blocks.blockFresh lookup

/-- The memory after `lean_alloc_ctor` is determined by the memory before it. -/
theorem ConstructorAllocationMemory.unique
    {memory left right : Memory.State}
    {tag objectFields usizeFields scalarBytes : Nat}
    (leftTransition :
      ConstructorAllocationMemory memory left tag objectFields usizeFields
        scalarBytes)
    (rightTransition :
      ConstructorAllocationMemory memory right tag objectFields usizeFields
        scalarBytes) :
    left = right := by
  obtain ⟨leftBlock, leftCounted, leftAllocated, leftCount, leftHeader⟩ :=
    leftTransition.exists_stores
  obtain ⟨rightBlock, rightCounted, rightAllocated, rightCount,
    rightHeader⟩ := rightTransition.exists_stores
  have block_eq : leftBlock = rightBlock :=
    Option.some.inj (leftAllocated.symm.trans rightAllocated)
  subst block_eq
  have counted_eq : leftCounted = rightCounted :=
    Option.some.inj (leftCount.symm.trans rightCount)
  subst counted_eq
  exact Option.some.inj (leftHeader.symm.trans rightHeader)

/-! ## Images -/

/--
A value of a heap image: the boxed scalar `lean_box(payload)`, or a pointer to
the `index`-th object of the image.
-/
inductive ImageValue where
  | tagged (payload : Nat)
  | ref (index : Nat)

namespace ImageValue

/-- The source value: `.tagged payload`, or the source address `index`. -/
def source : ImageValue → SourceValue
  | .tagged payload => .tagged payload
  | .ref index => .heap index

/--
The C value, given the pointers to the image objects: the word
`2 * payload + 1`, or the `index`-th pointer.
-/
def target (objects : List Value) : ImageValue → Value
  | .tagged payload => .long (taggedWord payload)
  | .ref index => objects[index]?.getD .undefined

/--
A boxed scalar fits `lean_box` on LP64, and a reference names one of the first
`objects` objects.
-/
def WellFormed (objects : Nat) : ImageValue → Prop
  | .tagged payload =>
      payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
  | .ref index => index < objects

end ImageValue

/-- One constructor object of a heap image: its tag and its object fields. -/
structure ConstructorImage where
  tag : Nat
  objectFields : List ImageValue

namespace ConstructorImage

/-- The constructor information of the object: no `usize` or scalar fields. -/
def info (object : ConstructorImage) : CtorInfo where
  name := .anonymous
  cidx := object.tag
  size := object.objectFields.length
  usize := 0
  ssize := 0

/--
The memory after `lean_alloc_ctor(tag, n, 0)` with `n` object fields returns,
from `memory`: the block of `constructorBlockMemory`, the reference count 1 at
offset 0, and the header word `packedConstructorHeader tag n` at offset 4. Each
step succeeds (`allocate_transition`); `getD` keeps the definition total.
-/
def allocate (object : ConstructorImage) (memory : Memory.State) :
    Memory.State :=
  let block := memory.nextBlock
  let fields := object.objectFields.length
  let blockMemory :=
    (constructorBlockMemory memory (constructorAllocationBytes fields 0 0)).getD
      memory
  let counted :=
    (blockMemory.store .int32 block 0 (.int Word32.one)).getD blockMemory
  (counted.store .int32 block 4
      (.int
        (packedConstructorHeader object.tag fields
          (constructorBlockBytes fields 0 0)))).getD counted

/-- `allocate` is the memory transition of `lean_alloc_ctor(tag, n, 0)`. -/
theorem allocate_transition (object : ConstructorImage)
    (memory : Memory.State) :
    ConstructorAllocationMemory memory (object.allocate memory) object.tag
      object.objectFields.length 0 0 := by
  obtain ⟨finalMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory object.tag
      object.objectFields.length 0 0
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  have allocate_eq : object.allocate memory = finalMemory := by
    simp only [allocate, allocated, Option.getD_some, referenceCountStore,
      headerStore]
  rw [allocate_eq]
  exact transition

/--
The tag and the number of object fields fit `lean_alloc_ctor`, and every field
is well-formed among the first `objects` objects.
-/
def WellFormed (objects : Nat) (object : ConstructorImage) : Prop :=
  object.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
    object.objectFields.length <
      CertiLean.RuntimeLimits.lean64.maxCtorFields ∧
    ∀ value ∈ object.objectFields, value.WellFormed objects

end ConstructorImage

/--
The memory after storing `values` in the object-field slots `start`,
`start + 1`, … of `block`, at offsets `8 + 8 * j`.
-/
def storeObjectFields (block : Block) :
    Nat → List Value → Memory.State → Memory.State
  | _, [], memory => memory
  | start, value :: values, memory =>
      storeObjectFields block (start + 1) values
        ((memory.store .int64 block (Int.ofNat (8 + 8 * start)) value).getD
          memory)

/-- The field stores of `storeObjectFields block` keep every typed-access decision. -/
theorem validAccess_storeObjectFields {block : Block} {chunk : Clight.MemoryChunk}
    {trackedBlock : Block} {offset : Int} {permission : Memory.Permission} :
    ∀ (start : Nat) (values : List Value) (memory : Memory.State),
      memory.validAccess chunk trackedBlock offset permission = true →
        (storeObjectFields block start values memory).validAccess chunk trackedBlock offset
          permission = true
  | _, [], _, valid => valid
  | start, value :: values, memory, valid => by
      refine validAccess_storeObjectFields (start + 1) values _ ?_
      cases stored : memory.store .int64 block (Int.ofNat (8 + 8 * start)) value with
      | none => simpa [stored] using valid
      | some later =>
          simp only [Option.getD_some]
          rw [Memory.State.validAccess_store stored]
          exact valid

/-- The field stores of `storeObjectFields block` keep the allocation frontier. -/
theorem nextBlock_storeObjectFields {block : Block} :
    ∀ (start : Nat) (values : List Value) (memory : Memory.State),
      (storeObjectFields block start values memory).nextBlock = memory.nextBlock
  | _, [], _ => rfl
  | start, value :: values, memory => by
      show (storeObjectFields block (start + 1) values
        ((memory.store .int64 block (Int.ofNat (8 + 8 * start)) value).getD memory)).nextBlock = _
      rw [nextBlock_storeObjectFields (start + 1) values]
      cases stored : memory.store .int64 block (Int.ofNat (8 + 8 * start)) value with
      | none => rfl
      | some later => exact Memory.State.nextBlock_store stored

/--
The field stores of `storeObjectFields block` preserve the blocks of `earlier` when `block` is
not one of them.
-/
theorem preservesExistingBlocks_storeObjectFields {earlier : Memory.State} {block : Block}
    (fresh : ¬ earlier.validBlock block) :
    ∀ (start : Nat) (values : List Value) (memory : Memory.State),
      earlier.PreservesExistingBlocks memory →
        earlier.PreservesExistingBlocks (storeObjectFields block start values memory)
  | _, [], _, preservation => preservation
  | start, value :: values, memory, preservation => by
      refine preservesExistingBlocks_storeObjectFields fresh (start + 1) values _ ?_
      cases stored : memory.store .int64 block (Int.ofNat (8 + 8 * start)) value with
      | none => simpa [stored] using preservation
      | some later =>
          simp only [Option.getD_some]
          exact preservation.store fresh stored

/-- Constructor objects allocated in order; fields refer to earlier objects. -/
abbrev HeapImage := List ConstructorImage

namespace HeapImage

/-- The source state after allocating `image` in order from `state`. -/
def sourceFrom (state : CertiLean.Runtime.State) :
    HeapImage → CertiLean.Runtime.State
  | [] => state
  | object :: rest =>
      sourceFrom
        (state.allocateConstructor object.info
          (object.objectFields.map ImageValue.source)).1
        rest

/-- The source state of the image: object `i` is at source address `i`. -/
def source (image : HeapImage) : CertiLean.Runtime.State :=
  sourceFrom CertiLean.Runtime.State.empty image

/--
The memory and object pointers after allocating `image` in order from
`memory`, after the objects whose pointers are `objects`: each object is
`ConstructorImage.allocate` in the fresh block `memory.nextBlock` followed by
the stores of its fields.
-/
def targetFrom (memory : Memory.State) (objects : List Value) :
    HeapImage → Memory.State × List Value
  | [] => (memory, objects)
  | object :: rest =>
      targetFrom
        (storeObjectFields memory.nextBlock 0
          (object.objectFields.map (ImageValue.target objects))
          (object.allocate memory))
        (objects ++ [Value.pointer memory.nextBlock Offset.zero])
        rest

/--
The memory of the image built from `initialMemory`, and the pointers to its
objects in order.
-/
def target (image : HeapImage) (initialMemory : Memory.State) :
    Memory.State × List Value :=
  targetFrom initialMemory [] image

/-- Every object is well-formed among the objects before it, after `objects` others. -/
def WellFormedFrom : Nat → HeapImage → Prop
  | _, [] => True
  | objects, object :: rest =>
      object.WellFormed objects ∧ WellFormedFrom (objects + 1) rest

/--
Every tag and field count fits `lean_alloc_ctor`, every boxed scalar fits
`lean_box`, and every reference names an earlier object.
-/
def WellFormed (image : HeapImage) : Prop :=
  WellFormedFrom 0 image

/-- The image returns one pointer per object. -/
theorem length_targetFrom (memory : Memory.State) (objects : List Value)
    (image : HeapImage) :
    (targetFrom memory objects image).2.length =
      objects.length + image.length := by
  induction image generalizing memory objects with
  | nil => simp [targetFrom]
  | cons object rest restLength =>
      simp only [targetFrom, restLength, List.length_append, List.length_cons,
        List.length_nil]
      omega

/-- The image returns one pointer per object. -/
theorem length_target (image : HeapImage) (initialMemory : Memory.State) :
    (image.target initialMemory).2.length = image.length := by
  simp [target, length_targetFrom]

/--
Every pointer that `targetFrom memory objects image` returns names a valid block whose 32-bit
word at byte 0 is writable, when every pointer of `objects` does in `memory`.
-/
theorem writable_targetFrom :
    ∀ (image : HeapImage) (memory : Memory.State) (objects : List Value),
      (∀ value ∈ objects, ∃ block, value = .pointer block Offset.zero ∧
        memory.validBlock block ∧ memory.validAccess .int32 block 0 .writable = true) →
      ∀ value ∈ (targetFrom memory objects image).2, ∃ block,
        value = .pointer block Offset.zero ∧
          (targetFrom memory objects image).1.validBlock block ∧
          (targetFrom memory objects image).1.validAccess .int32 block 0
            .writable = true
  | [], _, _, objectsWritable => objectsWritable
  | object :: rest, memory, objects, objectsWritable => by
      refine writable_targetFrom rest _ _ ?_
      have transition := ConstructorImage.allocate_transition object memory
      have fresh : ¬ memory.validBlock memory.nextBlock := by
        simp [Memory.State.validBlock]
      have preservation :=
        preservesExistingBlocks_storeObjectFields fresh 0
          (object.objectFields.map (ImageValue.target objects)) _
          transition.preservesExistingBlocks
      intro value member
      rcases List.mem_append.mp member with old | new
      · obtain ⟨block, rfl, valid, writable⟩ := objectsWritable value old
        refine ⟨block, rfl, preservation.validBlock valid, ?_⟩
        rw [← (preservation.agrees block valid).validAccess]
        exact writable
      · obtain rfl := List.mem_singleton.mp new
        refine ⟨memory.nextBlock, rfl, ?_, ?_⟩
        · unfold Memory.State.validBlock
          rw [nextBlock_storeObjectFields]
          exact transition.validBlock
        · apply validAccess_storeObjectFields
          obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
            headerStore⟩ := transition.exists_stores
          rw [Memory.State.validAccess_store headerStore,
            Memory.State.validAccess_store referenceCountStore]
          exact Memory.State.validAccess_of_store referenceCountStore

/-- Every pointer of the image target names a valid block whose word at byte 0 is writable. -/
theorem writable_target (image : HeapImage) (initialMemory : Memory.State) :
    ∀ value ∈ (image.target initialMemory).2, ∃ block,
      value = .pointer block Offset.zero ∧
        (image.target initialMemory).1.validBlock block ∧
        (image.target initialMemory).1.validAccess .int32 block 0 .writable = true :=
  writable_targetFrom image initialMemory [] (by simp)

/-- No generated local. -/
def noLocals : ClightSemantics.LocalEnvironmentData Block where
  lookup := fun _ => none
  elements := []
  elementsOrdered := by simp
  elementsLookup := by
    intro identifier binding
    simp

end HeapImage

namespace PendingConstructorRelationCore

/--
Storing the C values of `remaining` in the object-field slots `start`,
`start + 1`, … of a pending constructor advances its initialized prefix past
them, when the source argument at `start + j` is the source value of the
`j`-th element of `remaining` and each element is related in the pending
world.
-/
theorem advanceObjectFields
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {baseAllocation allocation : BlockAllocation}
    {baseState sourceState : CertiLean.Runtime.State}
    {sourceResult : SourceValue}
    {info : CtorInfo}
    {sourceArguments : List SourceValue}
    {targetResult : Value}
    (objects : List Value) :
    ∀ (remaining : List ImageValue) (start : Nat) (memory : Memory.State),
      PendingConstructorRelationCore ids composites locals baseAllocation allocation
          baseState sourceState sourceResult info sourceArguments targetResult
          start memory →
        (∀ index value, remaining[index]? = some value →
          sourceArguments[start + index]? = some value.source ∧
            allocation.ValueRelation value.source (value.target objects)) →
        PendingConstructorRelationCore ids composites locals baseAllocation
          allocation baseState sourceState sourceResult info sourceArguments
          targetResult (start + remaining.length)
          (storeObjectFields baseAllocation.targetNext start
            (remaining.map (ImageValue.target objects)) memory)
  | [], start, memory, relation, _ => by
      simpa [storeObjectFields] using relation
  | value :: rest, start, memory, relation, fields => by
      obtain ⟨field, represented⟩ := fields 0 value (by simp)
      rw [Nat.add_zero] at field
      have inside := (List.getElem?_eq_some_iff.mp field).1
      have fit : start < 256 := by
        have fieldLimit := relation.readiness.2.1
        have inside' := inside
        rw [relation.arity] at inside'
        simpa [CertiLean.RuntimeLimits.lean64] using
          Nat.lt_trans inside' fieldLimit
      obtain ⟨assignedMemory, store⟩ :=
        memory.store_exists_of_validAccess .int64 baseAllocation.targetNext
          (Int.ofNat (8 + 8 * start)) (value.target objects)
          (relation.constructorPrefix.objectFieldWritable start inside)
      have assignment :
          Memory.assign composites
            (ProjectionHeaderClight.objectPointerType ids)
            memory baseAllocation.targetNext
            (Layout.constructorObjectFieldOffset start)
            .full (value.target objects) assignedMemory := by
        unfold Memory.assign
        simp only [Memory.assignLocation, Memory.State.storePointer_eq,
          ProjectionHeaderClight.objectPointerType, accessMode]
        rw [constructorObjectFieldOffset_intOfNat start fit]
        exact store
      have later :=
        advanceObjectFields objects rest (start + 1) assignedMemory
          (relation.advance field represented assignment)
          (by
            intro index laterValue found
            have shifted := fields (index + 1) laterValue (by simpa using found)
            rwa [show start + (index + 1) = start + 1 + index by omega]
              at shifted)
      have unfolded :
          storeObjectFields baseAllocation.targetNext start
              ((value :: rest).map (ImageValue.target objects)) memory =
            storeObjectFields baseAllocation.targetNext (start + 1)
              (rest.map (ImageValue.target objects)) assignedMemory := by
        simp only [List.map_cons, storeObjectFields, store, Option.getD_some]
      have length : start + (value :: rest).length = start + 1 + rest.length := by
        simp only [List.length_cons]
        omega
      rw [unfolded, length]
      exact later

end PendingConstructorRelationCore

namespace HeapImage

/--
Allocating `image` after the objects `objects` preserves the state relation:
from a related source state at frontier `objects.length` in which every
well-formed image value is related, the source state and memory after the
image are related in some world in which every image value well-formed among
all objects is related, which avoids every set of blocks valid in `memory`
that the first world avoids (the image objects get fresh blocks), and which
extends the first world (every earlier object keeps its block).
-/
theorem exists_stateRelation_targetFrom
    (ids : ProjectionHeaderClight.Identifiers) :
    ∀ (image : HeapImage) (objects : List Value) (allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      GeneratedFunctionStateRelation ids CompositeEnvironment.empty
          noLocals allocation state memory →
        state.next = objects.length →
        (∀ value : ImageValue, value.WellFormed objects.length →
          allocation.ValueRelation value.source (value.target objects)) →
        WellFormedFrom objects.length image →
        ∃ laterAllocation,
          GeneratedFunctionStateRelation ids CompositeEnvironment.empty
              noLocals laterAllocation (sourceFrom state image)
              (targetFrom memory objects image).1 ∧
            (∀ value : ImageValue,
              value.WellFormed (objects.length + image.length) →
                laterAllocation.ValueRelation value.source
                  (value.target (targetFrom memory objects image).2)) ∧
            (∀ reserved : Block → Prop, (∀ block, reserved block → memory.validBlock block) →
              allocation.embedding.Avoids reserved → laterAllocation.embedding.Avoids reserved) ∧
            allocation.Extends laterAllocation
  | [], objects, allocation, state, memory, relation, _, values, _ =>
      ⟨allocation, relation,
        fun value valueWellFormed =>
          values value (by simpa using valueWellFormed),
        fun _ _ avoids => avoids, BlockAllocation.Extends.refl allocation⟩
  | object :: rest, objects, allocation, state, memory, relation, next_eq, values,
      wellFormed => by
      obtain ⟨⟨tagFits, arityFits, fieldsWellFormed⟩, restWellFormed⟩ :=
        wellFormed
      have fieldsRelated :
          ∀ value ∈ object.objectFields,
            allocation.ValueRelation value.source (value.target objects) :=
        fun value member => values value (fieldsWellFormed value member)
      have pending :=
        PendingConstructorRelationCore.ofAllocation
          (info := object.info)
          (sourceArguments := object.objectFields.map ImageValue.source)
          relation
          (by
            unfold CtorReady
            exact
              ⟨tagFits, arityFits,
                by
                  simp [ConstructorImage.info,
                    CertiLean.RuntimeLimits.lean64]⟩)
          (by simp [ConstructorImage.info])
          (by
            intro value member
            simp only [List.mem_map] at member
            obtain ⟨field, -, rfl⟩ := member
            cases field <;> trivial)
          (by
            intro index value found
            simp only [List.getElem?_map, Option.map_eq_some_iff] at found
            obtain ⟨field, fieldFound, rfl⟩ := found
            exact (fieldsRelated field (List.mem_of_getElem? fieldFound)).allocated)
          (object.allocate_transition memory)
      have filled :=
        pending.advanceObjectFields objects object.objectFields 0
          (object.allocate memory)
          (by
            intro index value found
            refine ⟨by simp [found], ?_⟩
            exact
              BlockAllocation.ValueRelation.transport allocation.extend_extends
                (fieldsRelated value (List.mem_of_getElem? found)))
      obtain ⟨laterRelation, result⟩ := filled.stateRelation_and_valueRelation (by simp)
      have relation_eq :
          memory.nextBlock = allocation.targetNext :=
        relation.runtime.targetNext_eq
      have laterNext :
          (state.allocateConstructor object.info
              (object.objectFields.map ImageValue.source)).1.next =
            (objects ++ [Value.pointer memory.nextBlock Offset.zero]).length := by
        show state.next + 1 = _
        simp [next_eq]
      have laterValues :
          ∀ value : ImageValue,
            value.WellFormed
                (objects ++ [Value.pointer memory.nextBlock Offset.zero]).length →
              allocation.extend.ValueRelation value.source
                (value.target
                  (objects ++ [Value.pointer memory.nextBlock Offset.zero])) := by
        intro value valueWellFormed
        cases value with
        | tagged payload =>
            exact
              { representation := .tagged payload valueWellFormed
                allocated := trivial }
        | ref index =>
            simp only [ImageValue.WellFormed, List.length_append,
              List.length_singleton] at valueWellFormed
            by_cases earlier : index < objects.length
            · have same :
                  ImageValue.target
                      (objects ++ [Value.pointer memory.nextBlock Offset.zero])
                      (.ref index) =
                    ImageValue.target objects (.ref index) := by
                simp only [ImageValue.target,
                  List.getElem?_append_left earlier]
              rw [same]
              exact
                BlockAllocation.ValueRelation.transport allocation.extend_extends
                  (values (.ref index) earlier)
            · have last : index = objects.length := by omega
              subst last
              have same :
                  ImageValue.target
                      (objects ++ [Value.pointer memory.nextBlock Offset.zero])
                      (.ref objects.length) =
                    .pointer memory.nextBlock Offset.zero := by
                simp [ImageValue.target]
              have source_eq :
                  (ImageValue.ref objects.length).source =
                    (state.allocateConstructor object.info
                      (object.objectFields.map ImageValue.source)).2 := by
                show
                  (CertiLean.Runtime.Value.heap objects.length : SourceValue) =
                    .heap state.next
                rw [next_eq]
              rw [same, source_eq]
              exact result
      obtain ⟨finalAllocation, finalRelation, finalValues, finalAvoids, finalExtends⟩ :=
        exists_stateRelation_targetFrom ids rest
          (objects ++ [Value.pointer memory.nextBlock Offset.zero]) allocation.extend
          _
          (storeObjectFields memory.nextBlock 0
            (object.objectFields.map (ImageValue.target objects))
            (object.allocate memory))
          (by rw [relation_eq]; exact laterRelation) laterNext laterValues
          (by simpa using restWellFormed)
      refine ⟨finalAllocation, finalRelation, ?_, ?_, allocation.extend_extends.trans finalExtends⟩
      · intro value valueWellFormed
        have bound :
            (objects ++ [Value.pointer memory.nextBlock Offset.zero]).length +
                rest.length =
              objects.length + (object :: rest).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        exact finalValues value (by rw [bound]; exact valueWellFormed)
      · intro reserved valid avoids
        have fresh : ¬ memory.validBlock memory.nextBlock := by
          simp [Memory.State.validBlock]
        have preservation :=
          preservesExistingBlocks_storeObjectFields fresh 0
            (object.objectFields.map (ImageValue.target objects)) _
            (ConstructorImage.allocate_transition object memory).preservesExistingBlocks
        exact finalAvoids reserved (fun block reservedBlock =>
            preservation.validBlock (valid block reservedBlock))
          (allocation.embedding.extend_avoids avoids fun reservedNext =>
            fresh (by rw [relation_eq]; exact valid _ reservedNext))

/--
The source state of a well-formed image is related to its memory, built from
any initial memory, in some world that avoids every block at or beyond the
memory's frontier, and every image value well-formed among the image objects
has its source value represented by its C value.
-/
theorem exists_stateRelation
    (ids : ProjectionHeaderClight.Identifiers) (image : HeapImage)
    (wellFormed : image.WellFormed) (initialMemory : Memory.State) :
    ∃ allocation,
      AllocationStateRelation ids
          (fun block =>
            (image.target initialMemory).1.nextBlock.toNat ≤ block.toNat)
          allocation image.source (image.target initialMemory).1 ∧
        ∀ value : ImageValue, value.WellFormed image.length →
          allocation.ValueRelation value.source
            (value.target (image.target initialMemory).2) := by
  have emptyLocals :
      Memory.LocalAllocationInvariant CompositeEnvironment.empty noLocals
        initialMemory := by
    constructor <;> intros <;> simp_all [noLocals]
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids)
      (source := CertiLean.Runtime.State.empty) rfl rfl emptyLocals
  obtain ⟨allocation, relation, values, -⟩ :=
    exists_stateRelation_targetFrom ids image [] _ _ initialMemory base rfl
      (by
        intro value valueWellFormed
        cases value with
        | tagged payload =>
            exact
              { representation := .tagged payload valueWellFormed
                allocated := trivial }
        | ref index =>
            exact absurd valueWellFormed (Nat.not_lt_zero index))
      wellFormed
  exact
    ⟨allocation, relation.runtime.reserveFrontier,
      fun value valueWellFormed =>
        values value (by simpa using valueWellFormed)⟩

end HeapImage

/--
At the entry of a generated function called on the memory of a well-formed
heap image, every source state with the heap and frontier of the image's
source state is related to the entry memory in some world, and every image
value well-formed among the image objects has its source value represented by
its C value. The statement holds for every initial memory.
-/
theorem GeneratedFunctionStateRelation.ofHeapImage
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (ids : ProjectionHeaderClight.Identifiers)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (image : HeapImage)
    (wellFormed : image.WellFormed)
    {source : CertiLean.Runtime.State}
    (heap_eq : source.heap = image.source.heap)
    (next_eq : source.next = image.source.next)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime)
        (allocator program runtime) function arguments
        (image.target initialMemory).1 locals temps finalMemory) :
    ∃ allocation,
      GeneratedFunctionStateRelation ids program.composites locals allocation
          source finalMemory ∧
        ∀ value : ImageValue, value.WellFormed image.length →
          allocation.ValueRelation value.source
            (value.target (image.target initialMemory).2) := by
  obtain ⟨allocation, relation, values⟩ :=
    HeapImage.exists_stateRelation ids image wellFormed initialMemory
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  obtain ⟨laterAllocation, extension, -, later⟩ :=
    (relation.ofSameHeap heap_eq next_eq).preserveTarget preservation
  exact
    ⟨laterAllocation,
      { runtime :=
          { later with
            avoidsReserved := fun address below owned =>
              later.avoidsReserved address below (fresh owned) }
        callerLocals :=
          Memory.functionEntry_localAllocationInvariant program runtime entry },
      fun value valueWellFormed =>
        (values value valueWellFormed).transport extension⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source
  CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom
  CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.sourceFrom.eq_def
