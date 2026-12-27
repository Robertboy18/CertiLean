/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Ctor.Pending
public import CertiLean.Simulation.Concrete.Data.ScalarHeap

/-!
# Heap images at a function entry

A `HeapImage` lists the constructor objects that the arguments of a generated
function point to, children before parents. Each `ConstructorImage` has a tag,
object fields, `size_t` fields and scalar bytes; an object field is a boxed
scalar or a reference to an earlier object of the image. Every object keeps
the reference count 1 of `lean_alloc_ctor`.

`HeapImage.source` allocates the objects in order from the empty source
state: the `i`-th object is at source address `i`, with its `size_t` fields
and scalar bytes (`ConstructorImage.sourceObject`). `HeapImage.target` builds
the C memory from an initial memory: for each object
(`ConstructorImage.place`) the memory of `lean_alloc_ctor(tag, n, 8 * u + s)`
on the `LEAN_MIMALLOC` runtime (`ConstructorImage.allocate_transition`)
followed by the stores of its object fields at offsets `8 + 8 * j`, of its
`size_t` fields at `8 + 8 * (n + i)` and of its scalar bytes at
`8 + 8 * (n + u) + k`, in a fresh block; it also returns the pointers to the
objects.

`HeapImage.exists_stateRelation` relates the two in some world, for every
well-formed image and every initial memory, relates the source and C value of
every image value, and relates the `size_t` fields and scalar bytes of every
object to its block (`EmbeddedConstructorScalarHeapRelation`).
`GeneratedFunctionStateRelation.ofHeapImage` transports this to the entry of a
generated function called on the image memory.

The module also holds the lemmas about the empty world and the concrete
`function_entry1` that these entries use.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The world of a source state with no allocated object, with the table of digits `digits`. -/
def BlockAllocation.entry (targetNext : Block) (digits : DigitTable := .witness) : BlockAllocation where
  sourceNext := 0
  targetNext := targetNext
  embedding := {
    toBlock := fun _ => .one
    maps_below := fun below => absurd below (Nat.not_lt_zero _)
    injective_below := fun below => absurd below (Nat.not_lt_zero _) }
  digits := digits

/--
A source state with an empty heap is related, in the entry world, to every
memory whose generated local blocks are allocated.
-/
theorem GeneratedFunctionStateRelation.ofEmptyHeap
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {source : Runtime.State}
    {memory : Memory.State} {digits : DigitTable}
    (heap_eq : source.heap = CertiLean.Runtime.Heap.empty)
    (next_eq : source.next = 0)
    (allocation : Memory.LocalAllocationInvariant composites locals memory) :
    GeneratedFunctionStateRelation ids composites locals
      (BlockAllocation.entry memory.nextBlock digits) source memory where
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

/-- The state relation does not read the table of digits of the world. -/
theorem AllocationStateRelation.withDigits
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (digits : DigitTable) :
    AllocationStateRelation ids reserved (allocation.withDigits digits) source memory :=
  ⟨relation.sourceNext_eq, relation.targetNext_eq, relation.sourceWellFormed,
    relation.avoidsReserved, relation.constructors⟩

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

/--
One constructor object of a heap image: its tag, its object fields, its `size_t` fields and its
scalar bytes, in the layout of `lean_alloc_ctor(tag, n, 8 * u + s)` with `n` object fields, `u`
`size_t` fields and `s` scalar bytes. The last two are empty by default.
-/
structure ConstructorImage where
  tag : Nat
  objectFields : List ImageValue
  usizeFields : List UInt64 := []
  scalarBytes : List UInt8 := []

namespace ConstructorImage

/-- The constructor information of the object: its tag and the numbers of its object fields,
`size_t` fields and scalar bytes. -/
def info (object : ConstructorImage) : CtorInfo where
  name := .anonymous
  cidx := object.tag
  size := object.objectFields.length
  usize := object.usizeFields.length
  ssize := object.scalarBytes.length

/--
The memory after `lean_alloc_ctor(tag, n, 8 * u + s)` returns, from `memory`, for an object with
`n` object fields, `u` `size_t` fields and `s` scalar bytes: the block of
`constructorBlockMemory`, the reference count 1 at offset 0, and the header word
`packedConstructorHeader tag n` at offset 4. Each step succeeds (`allocate_transition`); `getD`
keeps the definition total.
-/
def allocate (object : ConstructorImage) (memory : Memory.State) :
    Memory.State :=
  let block := memory.nextBlock
  let fields := object.objectFields.length
  let usize := object.usizeFields.length
  let ssize := object.scalarBytes.length
  let blockMemory :=
    (constructorBlockMemory memory (constructorAllocationBytes fields usize ssize)).getD
      memory
  let counted :=
    (blockMemory.store .int32 block 0 (.int Word32.one)).getD blockMemory
  (counted.store .int32 block 4
      (.int
        (packedConstructorHeader object.tag fields
          (constructorBlockBytes fields usize ssize)))).getD counted

/-- `allocate` is the memory transition of `lean_alloc_ctor(tag, n, 8 * u + s)`. -/
theorem allocate_transition (object : ConstructorImage)
    (memory : Memory.State) :
    ConstructorAllocationMemory memory (object.allocate memory) object.tag
      object.objectFields.length object.usizeFields.length object.scalarBytes.length := by
  obtain ⟨finalMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory object.tag
      object.objectFields.length object.usizeFields.length object.scalarBytes.length
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  have allocate_eq : object.allocate memory = finalMemory := by
    simp only [allocate, allocated, Option.getD_some, referenceCountStore,
      headerStore]
  rw [allocate_eq]
  exact transition

/--
The tag, the number of object fields and the size `8 * u + s` of the scalar area fit
`lean_alloc_ctor`, and every object field is well-formed among the first `objects` objects.
-/
def WellFormed (objects : Nat) (object : ConstructorImage) : Prop :=
  object.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
    object.objectFields.length <
      CertiLean.RuntimeLimits.lean64.maxCtorFields ∧
    (∀ value ∈ object.objectFields, value.WellFormed objects) ∧
    CertiLean.RuntimeLimits.lean64.wordBytes * object.usizeFields.length +
        object.scalarBytes.length <
      CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes

end ConstructorImage

/--
The memory after storing `values` with `chunk` in the slots `start`, `start + 1`, … of `block`, slot
`j` at byte `offset j`; a store that fails leaves the memory as it is.
-/
def storeSlots (block : Block) (chunk : Clight.MemoryChunk) (offset : Nat → Nat) :
    Nat → List Value → Memory.State → Memory.State
  | _, [], memory => memory
  | start, value :: values, memory =>
      storeSlots block chunk offset (start + 1) values
        ((memory.store chunk block (Int.ofNat (offset start)) value).getD memory)

/--
Every property of memories that each store of `storeSlots block chunk offset start` (in a slot
`start ≤ index < start + values.length`) keeps holds after all of them.
-/
theorem storeSlots_induction {block : Block} {chunk : Clight.MemoryChunk}
    {offset : Nat → Nat} (P : Memory.State → Prop) :
    ∀ (start : Nat) (values : List Value) (memory : Memory.State),
      (∀ (index : Nat) (value : Value) (earlier stored : Memory.State), start ≤ index →
        index < start + values.length → P earlier →
          earlier.store chunk block (Int.ofNat (offset index)) value = some stored →
            P stored) →
      P memory → P (storeSlots block chunk offset start values memory)
  | _, [], _, _, holds => holds
  | start, value :: values, memory, step, holds => by
      refine storeSlots_induction P (start + 1) values _
        (fun index value earlier stored lower upper =>
          step index value earlier stored (by omega) (by simp only [List.length_cons]; omega)) ?_
      cases stored : memory.store chunk block (Int.ofNat (offset start)) value with
      | none => exact holds
      | some later =>
          exact step start value memory later (Nat.le_refl start)
            (by simp only [List.length_cons]; omega) holds stored

/-- The stores of `storeSlots` keep the allocation frontier. -/
theorem nextBlock_storeSlots {block : Block} {chunk : Clight.MemoryChunk}
    {offset : Nat → Nat} (start : Nat) (values : List Value) (memory : Memory.State) :
    (storeSlots block chunk offset start values memory).nextBlock = memory.nextBlock :=
  storeSlots_induction (fun later => later.nextBlock = memory.nextBlock) start values memory
    (fun _ _ _ _ _ _ same stored => (Memory.State.nextBlock_store stored).trans same) rfl

/-- The stores of `storeSlots` keep every typed-access decision. -/
theorem validAccess_storeSlots {block : Block} {chunk : Clight.MemoryChunk}
    {offset : Nat → Nat} {trackedChunk : Clight.MemoryChunk} {trackedBlock : Block}
    {trackedOffset : Int} {permission : Memory.Permission} (start : Nat)
    (values : List Value) (memory : Memory.State)
    (valid : memory.validAccess trackedChunk trackedBlock trackedOffset permission = true) :
    (storeSlots block chunk offset start values memory).validAccess trackedChunk trackedBlock
      trackedOffset permission = true :=
  storeSlots_induction
    (fun later => later.validAccess trackedChunk trackedBlock trackedOffset permission = true)
    start values memory
    (fun _ _ _ _ _ _ holds stored => by rw [Memory.State.validAccess_store stored]; exact holds)
    valid

/--
The stores of `storeSlots block` preserve the blocks of `earlier` when `block` is not one of them.
-/
theorem preservesExistingBlocks_storeSlots {earlier : Memory.State} {block : Block}
    {chunk : Clight.MemoryChunk} {offset : Nat → Nat}
    (fresh : ¬ earlier.validBlock block) (start : Nat) (values : List Value)
    (memory : Memory.State) (preservation : earlier.PreservesExistingBlocks memory) :
    earlier.PreservesExistingBlocks (storeSlots block chunk offset start values memory) :=
  storeSlots_induction (fun later => earlier.PreservesExistingBlocks later) start values memory
    (fun _ _ _ _ _ _ holds stored => holds.store fresh stored) preservation

/--
The stores of `storeSlots block chunk offset start` keep a load of `block` that ends at or below
the byte `offset index` of every slot `index ≥ start`.
-/
theorem load_storeSlots_below {block : Block} {chunk : Clight.MemoryChunk}
    {offset : Nat → Nat} {readChunk : Clight.MemoryChunk} {readOffset : Nat}
    (start : Nat) (values : List Value) (memory : Memory.State)
    (below : ∀ index, start ≤ index → readOffset + Memory.chunkSize readChunk ≤ offset index) :
    (storeSlots block chunk offset start values memory).load readChunk block
        (Int.ofNat readOffset) =
      memory.load readChunk block (Int.ofNat readOffset) :=
  storeSlots_induction
    (fun later =>
      later.load readChunk block (Int.ofNat readOffset) =
        memory.load readChunk block (Int.ofNat readOffset))
    start values memory
    (fun index _ _ _ inside _ same stored => by
      rw [Memory.State.load_store_other_same_block stored
        (by right; have := below index inside; simp only [Int.ofNat_eq_natCast]; omega)]
      exact same)
    rfl

/--
After `storeSlots block chunk offset start values`, the slot `start + index` of `block` reads the
`chunk` decoding of the encoding of `values[index]`, when that slot is writable before the stores
and every later slot starts at or after its end.
-/
theorem load_storeSlots_self {block : Block} {chunk : Clight.MemoryChunk}
    {offset : Nat → Nat} :
    ∀ (start index : Nat) (values : List Value) (memory : Memory.State) (value : Value),
      values[index]? = some value →
      memory.validAccess chunk block (Int.ofNat (offset (start + index))) .writable = true →
      (∀ later, start + index < later →
        offset (start + index) + Memory.chunkSize chunk ≤ offset later) →
      (storeSlots block chunk offset start values memory).load chunk block
          (Int.ofNat (offset (start + index))) =
        some (Memory.decode chunk (Memory.encode chunk value))
  | _, _, [], _, _, found, _, _ => by simp at found
  | start, 0, first :: rest, memory, value, found, writable, later => by
      obtain rfl : first = value := by simpa using found
      simp only [Nat.add_zero] at writable later ⊢
      obtain ⟨stored, storedEquation⟩ :=
        memory.store_exists_of_validAccess chunk block _ first writable
      show (storeSlots block chunk offset (start + 1) rest
        ((memory.store chunk block (Int.ofNat (offset start)) first).getD memory)).load _ _ _ = _
      rw [storedEquation, Option.getD_some, load_storeSlots_below (start + 1) rest stored
        (fun index inside => later index (by omega))]
      exact Memory.State.load_store_same storedEquation
  | start, index + 1, first :: rest, memory, value, found, writable, later => by
      show (storeSlots block chunk offset (start + 1) rest
        ((memory.store chunk block (Int.ofNat (offset start)) first).getD memory)).load _ _ _ = _
      rw [show start + (index + 1) = start + 1 + index by omega] at writable later ⊢
      refine load_storeSlots_self (start + 1) index rest _ value (by simpa using found) ?_ later
      cases stored : memory.store chunk block (Int.ofNat (offset start)) first with
      | none => exact writable
      | some assigned =>
          rw [Option.getD_some, Memory.State.validAccess_store stored]
          exact writable

/--
The memory after storing `values` in the object-field slots `start`, `start + 1`, … of `block`, at
offsets `8 + 8 * j`.
-/
abbrev storeObjectFields (block : Block) : Nat → List Value → Memory.State → Memory.State :=
  storeSlots block .int64 fun index => 8 + 8 * index

/-- The field stores of `storeObjectFields block` keep every typed-access decision. -/
theorem validAccess_storeObjectFields {block : Block} {chunk : Clight.MemoryChunk}
    {trackedBlock : Block} {offset : Int} {permission : Memory.Permission}
    (start : Nat) (values : List Value) (memory : Memory.State)
    (valid : memory.validAccess chunk trackedBlock offset permission = true) :
    (storeObjectFields block start values memory).validAccess chunk trackedBlock offset
      permission = true :=
  validAccess_storeSlots start values memory valid

/-- The field stores of `storeObjectFields block` keep the allocation frontier. -/
theorem nextBlock_storeObjectFields {block : Block} (start : Nat) (values : List Value)
    (memory : Memory.State) :
    (storeObjectFields block start values memory).nextBlock = memory.nextBlock :=
  nextBlock_storeSlots start values memory

/--
The field stores of `storeObjectFields block` preserve the blocks of `earlier` when `block` is
not one of them.
-/
theorem preservesExistingBlocks_storeObjectFields {earlier : Memory.State} {block : Block}
    (fresh : ¬ earlier.validBlock block) (start : Nat) (values : List Value)
    (memory : Memory.State) (preservation : earlier.PreservesExistingBlocks memory) :
    earlier.PreservesExistingBlocks (storeObjectFields block start values memory) :=
  preservesExistingBlocks_storeSlots fresh start values memory preservation

/--
Stores into the block of the object at `address` that start at or after byte `8 + 8 * n`, for its
`n` object fields, and below `2 ^ 64` keep `EmbeddedConstructorHeapRelation`: the object keeps
its tag, object fields and header, and every other object has a different block.
-/
theorem EmbeddedConstructorHeapRelation.storeBeyond
    {sourceNext : SourceAddress} {targetNext : Block}
    {ids : ProjectionHeaderClight.Identifiers}
    {embedding : BlockEmbedding sourceNext targetNext}
    {sourceHeap : CertiLean.Runtime.Heap} {memory stored : Memory.State}
    {address : SourceAddress} {object : SourceHeapObject}
    {objectFields : List SourceValue} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {chunk : Clight.MemoryChunk} {start : Nat} {value : Value}
    (relation : EmbeddedConstructorHeapRelation ids embedding sourceHeap memory)
    (heapBelow :
      ∀ other otherObject, sourceHeap other = some otherObject → other < sourceNext)
    (lookup : sourceHeap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (beyond : 8 + 8 * objectFields.length ≤ start) (startFit : start < 2 ^ 64)
    (storedEquation :
      memory.store chunk (embedding address) (Int.ofNat start) value = some stored) :
    EmbeddedConstructorHeapRelation ids embedding sourceHeap stored := by
  intro other otherObject otherFields otherUsize otherBytes otherLookup otherPayload
  by_cases same : other = address
  · subst same
    rw [lookup] at otherLookup
    cases otherLookup
    rw [payload] at otherPayload
    cases otherPayload
    exact
      (relation other object objectFields usizeFields scalarBytes lookup
        payload).storeBeyondObjectFields beyond startFit storedEquation
  · exact
      (relation other otherObject otherFields otherUsize otherBytes otherLookup
          otherPayload).ofAgreesAt
        (Memory.State.nextBlock_store storedEquation)
        (Memory.State.store_agreesAt_of_ne
          (BlockEmbedding.ne_of_heapBelow heapBelow lookup otherLookup same) storedEquation)

namespace ConstructorImage

/--
The source object of `object` with the object fields `fields`: the header of
`HeapObject.initialConstructor` (reference count 1, the tag, the number of object fields), and
the payload with `fields`, the `size_t` fields and the scalar bytes of `object`.
-/
def sourceObject (object : ConstructorImage) (fields : List SourceValue) : SourceHeapObject where
  header := (CertiLean.Runtime.HeapObject.initialConstructor object.info fields).header
  payload := .constructor fields object.usizeFields object.scalarBytes

/-- The source object of a constructor that fits `lean_alloc_ctor` is valid. -/
theorem sourceObject_valid (object : ConstructorImage) {fields : List SourceValue}
    (ready : CtorReady CertiLean.RuntimeLimits.lean64 object.info)
    (arity : fields.length = object.info.size)
    (objects : CertiLean.Runtime.allObjectValues fields) :
    (object.sourceObject fields).Valid CertiLean.RuntimeLimits.lean64 := by
  have valid := CertiLean.Runtime.HeapObject.initialConstructor_valid ready arity objects
  simpa [CertiLean.Runtime.HeapObject.Valid, sourceObject,
    CertiLean.Runtime.HeapObject.initialConstructor, info] using valid

/--
The memory of `object` placed in the fresh block `memory.nextBlock`, after the objects whose
pointers are `objects`: `allocate`, then the stores of the object fields at `8 + 8 * j`, of the
`size_t` fields at `8 + 8 * (n + i)` and of the scalar bytes, one unsigned byte each, at
`8 + 8 * (n + u) + k`, for `n` object fields and `u` `size_t` fields.
-/
def place (object : ConstructorImage) (objects : List Value) (memory : Memory.State) :
    Memory.State :=
  storeSlots memory.nextBlock .int8Unsigned (fun index => index)
    (8 + 8 * (object.objectFields.length + object.usizeFields.length))
    (object.scalarBytes.map fun byte => .int byte.toUInt32)
    (storeObjectFields memory.nextBlock object.objectFields.length
      (object.usizeFields.map .long)
      (storeObjectFields memory.nextBlock 0
        (object.objectFields.map (ImageValue.target objects)) (object.allocate memory)))

/--
Every property of memories that holds after the object-field stores of `place` and that each of
the later stores into `memory.nextBlock` at a byte at or after `8 + 8 * n` (for the `n` object
fields) and below `2 ^ 64` keeps, holds after `place`.
-/
theorem place_induction (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) (P : Memory.State → Prop)
    (step : ∀ (chunk : Clight.MemoryChunk) (start : Nat) (value : Value)
      (earlier stored : Memory.State),
      8 + 8 * object.objectFields.length ≤ start → start < 2 ^ 64 → P earlier →
        earlier.store chunk memory.nextBlock (Int.ofNat start) value = some stored → P stored)
    (filled :
      P (storeObjectFields memory.nextBlock 0
        (object.objectFields.map (ImageValue.target objects)) (object.allocate memory)))
    (scalarFit :
      CertiLean.RuntimeLimits.lean64.wordBytes * object.usizeFields.length +
          object.scalarBytes.length <
        CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes)
    (fieldsFit : object.objectFields.length < CertiLean.RuntimeLimits.lean64.maxCtorFields) :
    P (object.place objects memory) := by
  simp only [CertiLean.RuntimeLimits.lean64] at scalarFit fieldsFit
  unfold place
  refine storeSlots_induction P _ _ _ ?_ ?_
  · intro index value earlier stored lower upper holds storedEquation
    simp only [List.length_map] at upper
    exact step _ index value earlier stored (by omega) (by omega) holds storedEquation
  · refine storeSlots_induction P _ _ _ ?_ filled
    intro index value earlier stored lower upper holds storedEquation
    simp only [List.length_map] at upper
    exact step _ (8 + 8 * index) value earlier stored (by omega) (by omega) holds storedEquation

/-- The stores of `place` keep the frontier of `allocate`. -/
theorem nextBlock_place (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) :
    (object.place objects memory).nextBlock = (object.allocate memory).nextBlock := by
  rw [place, nextBlock_storeSlots, nextBlock_storeObjectFields, nextBlock_storeObjectFields]

/-- The stores of `place` keep every typed-access decision of `allocate`. -/
theorem validAccess_place (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) {chunk : Clight.MemoryChunk} {block : Block} {offset : Int}
    {permission : Memory.Permission}
    (valid : (object.allocate memory).validAccess chunk block offset permission = true) :
    (object.place objects memory).validAccess chunk block offset permission = true :=
  validAccess_storeSlots _ _ _ (validAccess_storeObjectFields _ _ _
    (validAccess_storeObjectFields _ _ _ valid))

/-- After `place`, the new block is freeable and has the size word of `malloc`
(`ConstructorStorage.heap`), at every count. -/
theorem storage_place (object : ConstructorImage) (objects : List Value) (memory : Memory.State)
    (references : CertiLean.Runtime.RefCount) :
    ConstructorStorage references object.objectFields.length object.usizeFields.length
      object.scalarBytes.length (object.place objects memory) memory.nextBlock :=
  have keeps {chunk : Clight.MemoryChunk} {offset : Nat → Nat} (start : Nat) (values : List Value)
      (earlier : Memory.State) := storeSlots_induction (chunk := chunk) (offset := offset)
    (ConstructorStorage references object.objectFields.length object.usizeFields.length
      object.scalarBytes.length · memory.nextBlock) start values earlier
    fun _ _ _ _ _ _ storage stored => storage.store stored (.inr (Int.natCast_nonneg _))
  have transition := object.allocate_transition memory
  keeps _ _ _ (keeps _ _ _ (keeps _ _ _
    (.heap transition.rangePermission_nextBlock transition.sizeWordRead)))

/-- `place` preserves every block of `memory`. -/
theorem preservesExistingBlocks_place (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) :
    memory.PreservesExistingBlocks (object.place objects memory) := by
  have fresh : ¬ memory.validBlock memory.nextBlock := by
    simp [Memory.State.validBlock]
  exact preservesExistingBlocks_storeSlots fresh _ _ _
    (preservesExistingBlocks_storeObjectFields fresh _ _ _
      (preservesExistingBlocks_storeObjectFields fresh _ _ _
        (object.allocate_transition memory).preservesExistingBlocks))

/--
After `place`, the block `memory.nextBlock` holds the `size_t` fields and the scalar bytes of
`object` in the layout of `ConstructorScalarRelation`, for any source object fields `fields` of
the same number.
-/
theorem scalarRelation_place (object : ConstructorImage) (objects : List Value)
    (memory : Memory.State) {fields : List SourceValue}
    (arity : fields.length = object.objectFields.length) :
    ConstructorScalarRelation fields object.usizeFields object.scalarBytes
      (object.place objects memory) memory.nextBlock where
  usizeRead index word found := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have transition := object.allocate_transition memory
    rw [arity, place, load_storeSlots_below _ _ _ (fun later lower => by
      simp only [Memory.chunkSize]; omega)]
    rw [load_storeSlots_self (offset := fun index => 8 + 8 * index)
      object.objectFields.length index _ _ (.long word) (by simp [found]) ?_
      (fun later after => by simp only [Memory.chunkSize] <;> omega)]
    · exact congrArg some
        (Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
          (chunk := .int64) (value := .long word) (by rfl) trivial)
    · apply validAccess_storeObjectFields
      have writable :=
        transition.scalarSuffixWritable .int64 (8 * index)
          (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)
      rw [show 8 + 8 * object.objectFields.length + 8 * index =
        8 + 8 * (object.objectFields.length + index) by omega] at writable
      exact writable
  scalarRead index byte found := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have transition := object.allocate_transition memory
    rw [arity, place]
    rw [load_storeSlots_self (offset := fun index => index)
      (8 + 8 * (object.objectFields.length + object.usizeFields.length)) index _ _
      (.int byte.toUInt32) (by simp [found]) ?_
      (fun later after => by simp only [Memory.chunkSize] <;> omega)]
    · simp only [Memory.encode, Memory.injectBytes, Memory.bytesOfNat_uint8, List.map_cons,
        List.map_nil, Memory.decode_byte]
    · apply validAccess_storeObjectFields
      apply validAccess_storeObjectFields
      have writable :=
        transition.scalarSuffixWritable .int8Unsigned
          (8 * object.usizeFields.length + index)
          (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
          (by simp [Memory.aligned, Memory.chunkAlignment])
      rw [show 8 + 8 * object.objectFields.length + (8 * object.usizeFields.length + index) =
        8 + 8 * (object.objectFields.length + object.usizeFields.length) + index by omega]
        at writable
      exact writable

end ConstructorImage

/-- Constructor objects allocated in order; fields refer to earlier objects. -/
abbrev HeapImage := List ConstructorImage

namespace HeapImage

/-- The source state after allocating `image` in order from `state`. -/
def sourceFrom (state : CertiLean.Runtime.State) :
    HeapImage → CertiLean.Runtime.State
  | [] => state
  | object :: rest =>
      sourceFrom
        (state.allocate (object.sourceObject (object.objectFields.map ImageValue.source))).1
        rest

/-- The source state of the image: object `i` is at source address `i`. -/
def source (image : HeapImage) : CertiLean.Runtime.State :=
  sourceFrom CertiLean.Runtime.State.empty image

/-- Allocating a heap image moves `next` past one address per object. -/
theorem sourceFrom_next :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      (sourceFrom state image).next = state.next + image.length
  | [], _ => rfl
  | _ :: rest, state => by
      rw [sourceFrom, sourceFrom_next rest]
      show state.next + 1 + rest.length = state.next + (rest.length + 1)
      exact (Nat.add_right_comm _ _ _).trans (Nat.add_assoc _ _ _)

/--
The memory and object pointers after allocating `image` in order from
`memory`, after the objects whose pointers are `objects`: each object is
`ConstructorImage.place`d in the fresh block `memory.nextBlock`: allocated, then its object
fields, `size_t` fields and scalar bytes stored.
-/
def targetFrom (memory : Memory.State) (objects : List Value) :
    HeapImage → Memory.State × List Value
  | [] => (memory, objects)
  | object :: rest =>
      targetFrom (object.place objects memory)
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
      have preservation := object.preservesExistingBlocks_place objects memory
      intro value member
      rcases List.mem_append.mp member with old | new
      · obtain ⟨block, rfl, valid, writable⟩ := objectsWritable value old
        refine ⟨block, rfl, preservation.validBlock valid, ?_⟩
        rw [← (preservation.agrees block valid).validAccess]
        exact writable
      · obtain rfl := List.mem_singleton.mp new
        refine ⟨memory.nextBlock, rfl, ?_, ?_⟩
        · unfold Memory.State.validBlock
          rw [ConstructorImage.nextBlock_place]
          exact transition.validBlock
        · apply ConstructorImage.validAccess_place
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
      simpa [storeObjectFields, storeSlots] using relation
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
            ids.objectPointerType
            memory baseAllocation.targetNext
            (Layout.constructorObjectFieldOffset start)
            .full (value.target objects) assignedMemory := by
        unfold Memory.assign
        simp only [Memory.assignLocation, Memory.State.storePointer_eq,
          ObjectHeaderIdentifiers.objectPointerType, accessMode]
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
        simp only [List.map_cons, storeObjectFields, storeSlots, store, Option.getD_some]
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
that the first world avoids (the image objects get fresh blocks), which
extends the first world (every earlier object keeps its block), and in which
the `size_t` and scalar areas of all objects are related
(`EmbeddedConstructorScalarHeapRelation`) when they are in the first world.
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
            allocation.Extends laterAllocation ∧
            (EmbeddedConstructorScalarHeapRelation allocation.embedding state.heap memory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                (sourceFrom state image).heap (targetFrom memory objects image).1)
  | [], objects, allocation, state, memory, relation, _, values, _ =>
      ⟨allocation, relation,
        fun value valueWellFormed =>
          values value (by simpa using valueWellFormed),
        fun _ _ avoids => avoids, BlockAllocation.Extends.refl allocation, id⟩
  | object :: rest, objects, allocation, state, memory, relation, next_eq, values,
      wellFormed => by
      obtain ⟨⟨tagFits, arityFits, fieldsWellFormed, scalarFits⟩, restWellFormed⟩ :=
        wellFormed
      have fieldsRelated :
          ∀ value ∈ object.objectFields,
            allocation.ValueRelation value.source (value.target objects) :=
        fun value member => values value (fieldsWellFormed value member)
      have ready : CtorReady CertiLean.RuntimeLimits.lean64 object.info :=
        ⟨tagFits, arityFits, by simpa [ConstructorImage.info] using scalarFits⟩
      have arity :
          (object.objectFields.map ImageValue.source).length = object.info.size := by
        simp [ConstructorImage.info]
      have objectValues :
          CertiLean.Runtime.allObjectValues (object.objectFields.map ImageValue.source) := by
        intro value member
        simp only [List.mem_map] at member
        obtain ⟨field, -, rfl⟩ := member
        cases field <;> trivial
      have pending :=
        PendingConstructorRelationCore.ofAllocation
          (info := object.info)
          (sourceArguments := object.objectFields.map ImageValue.source)
          relation ready arity objectValues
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
      rw [← relation_eq] at laterRelation
      have freshBlock : allocation.extend.embedding state.next = memory.nextBlock := by
        rw [relation.runtime.sourceNext_eq, BlockAllocation.extend_new, relation_eq]
      have fresh : ¬ memory.validBlock memory.nextBlock := by
        simp [Memory.State.validBlock]
      -- The object fields are stored; the `size_t` and scalar stores keep the heap relation.
      have heapPlaced :
          EmbeddedConstructorHeapRelation ids allocation.extend.embedding
            (state.allocateConstructor object.info
              (object.objectFields.map ImageValue.source)).1.heap
            (object.place objects memory) :=
        object.place_induction objects memory _
          (fun chunk start value earlier stored beyond startFit holds storedEquation => by
            rw [← freshBlock] at storedEquation
            exact holds.storeBeyond
              (objectFields := object.objectFields.map ImageValue.source)
              (fun _ _ lookup => laterRelation.runtime.heapAddressBelow lookup)
              (CertiLean.Runtime.State.allocateConstructor_lookup state object.info _) rfl
              (by simpa using beyond) startFit storedEquation)
          laterRelation.runtime.constructors scalarFits arityFits
      have preservation := object.preservesExistingBlocks_place objects memory
      have placedRelation :
          GeneratedFunctionStateRelation ids CompositeEnvironment.empty noLocals
            allocation.extend
            (state.allocate
              (object.sourceObject (object.objectFields.map ImageValue.source))).1
            (object.place objects memory) :=
        { runtime :=
            { sourceNext_eq := laterRelation.runtime.sourceNext_eq
              targetNext_eq :=
                (ConstructorImage.nextBlock_place object objects memory).trans
                  ((nextBlock_storeObjectFields _ _ _).symm.trans
                    laterRelation.runtime.targetNext_eq)
              sourceWellFormed :=
                state.allocate_wellFormed _ relation.runtime.sourceWellFormed
                  (object.sourceObject_valid ready arity objectValues)
              avoidsReserved := laterRelation.runtime.avoidsReserved
              constructors := by
                intro address placed fields usizeFields scalarBytes lookup payload
                by_cases same : address = state.next
                · subst same
                  rw [CertiLean.Runtime.State.allocate_lookup] at lookup
                  cases lookup
                  simp only [ConstructorImage.sourceObject,
                    CertiLean.Runtime.Payload.constructor.injEq] at payload
                  obtain ⟨rfl, rfl, rfl⟩ := payload
                  exact
                    (heapPlaced _ _ _ _ _
                        (CertiLean.Runtime.State.allocateConstructor_lookup state
                          object.info _) rfl).ofLengths
                      (by simp [ConstructorImage.info]) (by simp [ConstructorImage.info])
                · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ same] at lookup
                  exact heapPlaced address placed fields usizeFields scalarBytes
                    ((CertiLean.Runtime.State.allocate_preserves_lookup state
                      (CertiLean.Runtime.HeapObject.initialConstructor object.info
                        (object.objectFields.map ImageValue.source)) address same).trans
                      lookup) payload }
          callerLocals := by
            constructor <;> intros <;> simp_all [noLocals] }
      have laterNext :
          (state.allocate
              (object.sourceObject (object.objectFields.map ImageValue.source))).1.next =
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
      obtain ⟨finalAllocation, finalRelation, finalValues, finalAvoids, finalExtends,
          finalScalars⟩ :=
        exists_stateRelation_targetFrom ids rest
          (objects ++ [Value.pointer memory.nextBlock Offset.zero]) allocation.extend
          _ (object.place objects memory) placedRelation laterNext laterValues
          (by simpa using restWellFormed)
      refine ⟨finalAllocation, finalRelation, ?_, ?_,
        allocation.extend_extends.trans finalExtends, ?_⟩
      · intro value valueWellFormed
        have bound :
            (objects ++ [Value.pointer memory.nextBlock Offset.zero]).length +
                rest.length =
              objects.length + (object :: rest).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        exact finalValues value (by rw [bound]; exact valueWellFormed)
      · intro reserved valid avoids
        exact finalAvoids reserved (fun block reservedBlock =>
            preservation.validBlock (valid block reservedBlock))
          (allocation.embedding.extend_avoids avoids fun reservedNext =>
            fresh (by rw [relation_eq]; exact valid _ reservedNext))
      · intro scalarHeap
        apply finalScalars
        intro address placed fields usizeFields scalarBytes lookup payload
        by_cases same : address = state.next
        · subst same
          rw [CertiLean.Runtime.State.allocate_lookup] at lookup
          cases lookup
          simp only [ConstructorImage.sourceObject,
            CertiLean.Runtime.Payload.constructor.injEq] at payload
          obtain ⟨rfl, rfl, rfl⟩ := payload
          rw [freshBlock]
          exact object.scalarRelation_place objects memory (by simp)
        · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ same] at lookup
          exact
            scalarHeap.transport
              (fun _ _ lookup => relation.runtime.heapAddressBelow lookup)
              (fun _ _ lookup => relation.runtime.heapBlockValid lookup)
              allocation.extend_extends preservation address placed fields usizeFields
              scalarBytes lookup payload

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
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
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
