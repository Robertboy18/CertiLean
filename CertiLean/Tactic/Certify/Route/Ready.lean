/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.HeapImage
public import CertiLean.Tactic.Certify.Route.Tables

/-!
# Memories in which the tie of a counted body holds

`TieReady projectionIds good allocation state memory` is what a counted body asks of its entry: the
state relation with no block reserved, the counts of the heap and the tie `good`. This module
builds such memories, so the theorems over the tie of a counted body (`RouteTie`) are not vacuous.

* `ObjectBlock`, `ObjectBlock.exists_memory`: a new block with any count, header word, 64-bit words
  and bytes, the layout of the arrays, scalar arrays, thunks and references of `lean.h`, that `free`
  can free.

For every tie `good` with the law of an allocation (`KeepsAllocation`):

* `TieReady.allocate`: a ready state stays ready after the allocation of an object that is no
  constructor, in every later memory that holds it at a new block;
* `TieReady.exists_object`, `TieReady.exists_constructor`, `TieReady.exists_closure`: from every
  ready state, a later memory holds one more object in a block of any layout, one more constructor
  object of any shape, or one more closure, and is ready.

For the tie of a counted body, at every `need`, code map and framed ghost:

* `RouteTie.ready_empty`: the empty heap is ready at every memory;
* `RouteTie.exists_string`, `RouteTie.exists_bigNumber`: from every ready state, a later memory
  holds one more string or integer and is ready;
* `RouteTie.Fresh.constructor`, `.string`, `.array`, `.thunk`, `.byteArray` (and
  `RouteTie.Fresh.bigNumber`): the objects of these kinds meet the conditions of the tie. The
  arrays and the thunks here are persistent and hold boxed numbers.

`RouteTie.exists_every_kind` exhibits seven objects with all switches except `floats` and `byteWrites` enabled.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (intObject)
open CertiLean.Source.Claim (stringRep)

/-! ## A block of any layout -/

/-- **The block `block` holds an object with the count `rc`, the header word `header`, the 64-bit
words `words` from byte 8 on and the bytes `bytes` after them.** The count and the words are
writable. Arrays, scalar arrays, thunks and references of `lean.h` have this layout. It says nothing
of the size of the block, which for a scalar array follows from the capacity and not from the bytes
that the array holds. -/
structure ObjectBlock (rc : Int32) (header : UInt32) (words : List UInt64) (bytes : List UInt8)
    (memory : Memory.State) (block : Block) : Prop where
  valid : memory.validBlock block
  count : DecRef.CountAt memory block Offset.zero rc
  headerRead : memory.load .int32 block 4 = some (.int header)
  contents : ConstructorScalarRelation [] words bytes memory block
  countWritable : memory.validAccess .int32 block 0 .writable = true
  writable : ∀ index < words.length,
    memory.validAccess .int64 block (Int.ofNat (8 + 8 * index)) .writable = true

namespace ObjectBlock

/-- From every memory, a later memory that keeps every block has a new block of any layout, which
`free` can free: the block of `ConstructorImage.place` with its count and its header word stored
again. -/
theorem exists_memory (memory : Memory.State) (rc : Int32) (header : UInt32) (words : List UInt64)
    (bytes : List UInt8) :
    ∃ laterMemory : Memory.State, memory.PreservesExistingBlocks laterMemory ∧
      ObjectBlock rc header words bytes laterMemory memory.nextBlock ∧
      ∃ freed, laterMemory.mallocFree memory.nextBlock = some freed := by
  obtain ⟨image, rfl, rfl, none⟩ : ∃ image : ConstructorImage, image.usizeFields = words ∧
      image.scalarBytes = bytes ∧ image.objectFields = [] := ⟨⟨0, [], words, bytes⟩, rfl, rfl, rfl⟩
  have transition := image.allocate_transition memory
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have access : ∀ offset : Int, offset = 0 ∨ offset = 4 →
      (image.place [] memory).validAccess .int32 memory.nextBlock offset .writable = true := by
    intro offset header
    apply image.validAccess_place
    rw [transition.validAccess_nextBlock]
    have eight := Int.le_trans
      (eight_le_constructorAllocationBytes image.objectFields.length image.usizeFields.length
        image.scalarBytes.length) (constructorAllocationBytes_le_blockBytes _ _ _)
    exact memory.allocate_validAccess (-8) _ .int32 offset .writable (by omega)
      (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)
      (by rcases header with rfl | rfl <;> decide)
  obtain ⟨counted, countStore⟩ := (image.place [] memory).store_exists_of_validAccess .int32
    memory.nextBlock 0 (.int rc.toUInt32) (access 0 (.inl rfl))
  obtain ⟨headed, headerStore⟩ := counted.store_exists_of_validAccess .int32 memory.nextBlock 4
    (.int header) (by rw [Memory.State.validAccess_store countStore]; exact access 4 (.inr rfl))
  have loads : ∀ (chunk : Clight.MemoryChunk) (offset : Nat), 8 ≤ offset →
      headed.load chunk memory.nextBlock (Int.ofNat offset) =
        (image.place [] memory).load chunk memory.nextBlock (Int.ofNat offset) := by
    intro chunk offset far
    rw [Memory.State.load_store_other_same_block headerStore
        (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)),
      Memory.State.load_store_other_same_block countStore
        (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))]
  have placed := image.scalarRelation_place [] memory (fields := []) (by simp [none])
  have preservation := ((image.preservesExistingBlocks_place [] memory).store fresh
    countStore).store fresh headerStore
  refine ⟨headed, preservation, ⟨?_, ?_, ?_,
    ⟨fun index word field => ?_, fun index byte field => ?_⟩, ?_, fun index inside => ?_⟩, ?_⟩
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store headerStore, Memory.State.nextBlock_store countStore,
      image.nextBlock_place]
    exact transition.validBlock
  · unfold DecRef.CountAt
    exact (Memory.State.load_store_other_same_block headerStore (.inr (by decide))).trans
      (DecRef.CountAt.of_store countStore)
  · rw [Memory.State.load_store_same headerStore,
      Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
        (chunk := .int32) (value := .int header) (by rfl) (by rfl)]
  · rw [loads _ _ (by omega)]
    exact placed.usizeRead index word field
  · rw [loads _ _ (by omega)]
    exact placed.scalarRead index byte field
  · rw [Memory.State.validAccess_store headerStore, Memory.State.validAccess_store countStore]
    exact access 0 (.inl rfl)
  · rw [Memory.State.validAccess_store headerStore, Memory.State.validAccess_store countStore]
    apply image.validAccess_place
    have suffix := transition.scalarSuffixWritable .int64 (8 * index)
      (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
      (by simp [none, Memory.aligned, Memory.chunkAlignment] <;> omega)
    simpa [none] using suffix
  · cases ((image.storage_place [] memory (.singleThreaded 1)).store countStore
        (.inr (Int.le_refl 0))).store headerStore (.inr (by decide)) with
    | persistent uncounted => cases uncounted
    | heap freeable sizeWord =>
      have large := Int.le_trans
        (eight_le_constructorAllocationBytes image.objectFields.length image.usizeFields.length
          image.scalarBytes.length) (constructorAllocationBytes_le_blockBytes _ _ _)
      obtain ⟨freed, freeing⟩ := headed.free_exists_of_rangePermission memory.nextBlock (-8) _
        (Memory.State.rangePermission_of_subrange _ _ _ _ _ (-8)
          (Int.ofNat (Offset.ofInt (constructorBlockBytes image.objectFields.length
            image.usizeFields.length image.scalarBytes.length)).toNat) _ freeable (by omega)
          (Int.le_refl _)
          (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)
          (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega))
      exact ⟨freed, (Memory.State.mallocFree_eq_free sizeWord).trans freeing⟩

/-- A block with a header word of `lean_set_st_header` holds its tag. -/
theorem headerTag {rc : Int32} {carrier : UInt32} {tag other : Nat} {words : List UInt64}
    {bytes : List UInt8} {memory : Memory.State} {block : Block}
    (held : ObjectBlock rc (setHeaderTagOther carrier tag other) words bytes memory block)
    (small : tag < 256) : HeaderTagRelation memory block tag :=
  .ofHeaderWord held.valid (Nat.lt_of_lt_of_le small (by decide)) held.headerRead
    (extractBitfield_setHeaderTagOther carrier tag other small)

/-- A block with a header word of `lean_set_st_header` has the header that the release of an object
of the special kind `kind` reads, when `free` can free the block (`freeable`) and the size that the
release computes is the size of the block (`RefCountRuntimeLayer.SizedBlock`, which asks nothing of
a thunk and of a reference). -/
theorem specialHeader {kind : CertiLean.Runtime.SpecialTag} {rc : Int32} {carrier : UInt32}
    {other : Nat} {words : List UInt64} {bytes : List UInt8} {memory : Memory.State} {block : Block}
    (held : ObjectBlock rc (setHeaderTagOther carrier kind.encode other) words bytes memory block)
    (freeable : ∃ freed, memory.mallocFree block = some freed)
    (sized : RefCountRuntimeLayer.SizedBlock kind memory block) :
    SpecialHeader kind memory block where
  tagRead := by
    obtain ⟨-, -, read⟩ := held.headerTag (by cases kind <;> decide)
    exact read
  sizeWord := by
    obtain ⟨_, freed⟩ := freeable
    obtain ⟨size, word, freeing⟩ := Memory.State.mallocFree_eq_some freed
    unfold Memory.State.free at freeing
    split at freeing
    · exact ⟨size, word, ‹_›⟩
    · cases freeing
  sized := sized

end ObjectBlock

/-! ## States with a tie -/

/-- `TieReady projectionIds good allocation state memory`: `state` is related to `memory` in the
world `allocation` with no block reserved, the memory holds the counts of its heap, and the tie
`good` holds. It is what a counted body asks of its entry. -/
def TieReady (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  AllocationStateRelation projectionIds (fun _ => False) allocation state memory ∧
    WithCounts 0 good allocation state memory

namespace TieReady

variable {projectionIds : ProjectionHeaderClight.Identifiers}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- **A ready state stays ready after the allocation of an object that is no constructor**, when the
later memory keeps every older block and has, at a new block, the count of the object in a writable
word and the condition of the tie. -/
theorem allocate (keeps : KeepsAllocation fresh good)
    (ready : TieReady projectionIds good allocation state memory) {laterMemory : Memory.State}
    (preservation : memory.PreservesExistingBlocks laterMemory) {block : Block}
    (above : memory.nextBlock.toNat ≤ block.toNat) (valid : laterMemory.validBlock block)
    {object : CertiLean.Runtime.HeapObject} (objectValid : object.Valid RuntimeLimits.lean64)
    (nonConstructor : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    {rc : Int32} (count : DecRef.CountAt laterMemory block Offset.zero rc)
    (encodes : object.header.references.Encodes rc)
    (writable : laterMemory.validAccess .int32 block 0 .writable = true)
    (isFresh : ∀ later : BlockAllocation, allocation.Extends later →
      fresh later object laterMemory block) :
    ∃ later : BlockAllocation, allocation.Extends later ∧
      TieReady projectionIds good later (state.allocate object).1 laterMemory := by
  obtain ⟨relation, counts, tied⟩ := ready
  obtain ⟨later, extension, -, mapped, laterRelation, -⟩ :=
    relation.allocateFresh preservation above valid id object objectValid nonConstructor
  refine ⟨later, extension, laterRelation, ?_, ?_⟩
  · exact counts.allocateAt relation extension preservation
      ⟨rc, by rw [mapped]; exact count, encodes⟩ encodes.incrementFits_zero
      (by rw [mapped]; exact writable)
  · exact keeps relation rfl extension preservation.frontierMonotone
      (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found))
      (by rw [relation.sourceNext_eq, mapped]; exact isFresh later extension) tied

/-- **From every ready state a later memory holds one more object that is no constructor**, in a new
block of any layout (`ObjectBlock`), which `free` can free, that meets the condition of the tie, and
is ready. -/
theorem exists_object (keeps : KeepsAllocation fresh good)
    (ready : TieReady projectionIds good allocation state memory)
    {object : CertiLean.Runtime.HeapObject} (objectValid : object.Valid RuntimeLimits.lean64)
    (nonConstructor : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    {rc : Int32} (encodes : object.header.references.Encodes rc) {header : UInt32}
    {words : List UInt64} {bytes : List UInt8}
    (isFresh : ∀ (later : BlockAllocation) (laterMemory : Memory.State) (block : Block),
      ObjectBlock rc header words bytes laterMemory block →
        (∃ freed, laterMemory.mallocFree block = some freed) →
          fresh later object laterMemory block) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds good later (state.allocate object).1 laterMemory := by
  obtain ⟨laterMemory, preservation, held, freeable⟩ :=
    ObjectBlock.exists_memory memory rc header words bytes
  obtain ⟨later, extension, laterReady⟩ :=
    ready.allocate keeps preservation (Nat.le_refl _) held.valid objectValid nonConstructor
      held.count encodes held.countWritable fun later _ => isFresh later laterMemory _ held freeable
  exact ⟨later, laterMemory, extension, preservation, laterReady⟩

/-- **From every ready state a later memory holds one more constructor object**, of any tag, object
fields, `size_t` fields and scalar bytes within the limits of `lean_alloc_ctor`, and is ready: the
memory of `ConstructorImage.place`, which relates the scalar area of the new object. An object field
is a boxed number or an address of the heap. -/
theorem exists_constructor (keeps : KeepsAllocation fresh good)
    (ready : TieReady projectionIds good allocation state memory) (object : ConstructorImage)
    (wellFormed : object.WellFormed state.next)
    (isFresh : ∀ (later : BlockAllocation) (laterMemory : Memory.State) (block : Block),
      ConstructorScalarRelation (object.objectFields.map ImageValue.source) object.usizeFields
          object.scalarBytes laterMemory block →
        fresh later (object.sourceObject (object.objectFields.map ImageValue.source)) laterMemory
          block) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds good later
        (state.allocate (object.sourceObject (object.objectFields.map ImageValue.source))).1
        laterMemory := by
  obtain ⟨relation, counts, tied⟩ := ready
  obtain ⟨objects, length, pointers⟩ : ∃ objects : List Value, objects.length = state.next ∧
      ∀ index, index < state.next →
        objects[index]? = some (.pointer (allocation.embedding index) Offset.zero) :=
    ⟨(List.range state.next).map fun index => .pointer (allocation.embedding index) Offset.zero,
      by simp, fun index below => by simp [below]⟩
  have generated : GeneratedFunctionStateRelation projectionIds CompositeEnvironment.empty
      HeapImage.noLocals allocation state memory :=
    { runtime :=
        { relation with
          avoidsReserved := fun _ _ ⟨_, _, lookup⟩ => by simp [HeapImage.noLocals] at lookup }
      callerLocals := by constructor <;> intros <;> simp_all [HeapImage.noLocals] }
  obtain ⟨later, laterGenerated, values, -, extension, -⟩ :=
    HeapImage.exists_stateRelation_targetFrom projectionIds [object] objects allocation state memory
      generated length.symm
      (fun value small => by
        cases value with
        | tagged payload => exact { representation := .tagged payload small, allocated := trivial }
        | ref index =>
          have below : index < state.next := length ▸ small
          exact EmbeddedValueRelation.heap_iff.mpr
            ⟨relation.sourceNext_eq ▸ below, by simp [ImageValue.target, pointers index below]⟩)
      ⟨length ▸ wellFormed, trivial⟩
  have preservation := object.preservesExistingBlocks_place objects memory
  have agrees := fun address found (lookup : state.heap address = some found) =>
    preservation.agrees _ (relation.heapBlockValid lookup)
  have laterRelation : AllocationStateRelation projectionIds (fun _ => False) later
      (state.allocate (object.sourceObject (object.objectFields.map ImageValue.source))).1
      (object.place objects memory) :=
    { laterGenerated.runtime with avoidsReserved := fun _ _ => id }
  have mapped : memory.nextBlock = later.embedding state.next := by
    have pointer := (EmbeddedValueRelation.heap_iff.mp
      (values (.ref state.next) (by simp [ImageValue.WellFormed, length]))).2
    simpa [HeapImage.targetFrom, ImageValue.target, ← length] using pointer
  refine ⟨later, _, extension, preservation, laterRelation, ?_, ?_⟩
  · exact counts.allocate_of_relation relation extension agrees laterRelation rfl rfl
      (show 1 + 0 < 2 ^ 31 by decide)
  · exact keeps relation rfl extension preservation.frontierMonotone agrees
      (isFresh _ _ _ (mapped ▸ object.scalarRelation_place objects memory (by simp))) tied

/-- **From every ready state a later memory holds one more closure**, of any function that the code
map sends to a pointer, any arity below `2 ^ 16` and any fixed object arguments below the arity that
are related to C values (`targets`), and is ready: the memory of `lean_alloc_closure` and
`lean_closure_set`. -/
theorem exists_closure {code : Name → Value} (keeps : KeepsClosureAllocation code good)
    (ready : TieReady projectionIds good allocation state memory) {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {targets : List Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code function = .pointer functionBlock functionOffset)
    (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
    (lengths : targets.length = fixedArgs.length)
    (related : ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
      targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds good later (state.allocateClosure function arity fixedArgs).1
        laterMemory := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code function) arity fixedArgs.length
  obtain ⟨laterMemory, set⟩ :=
    exists_closureSetMemory memory.nextBlock 0 targets allocatedMemory fun position fits => by
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (lengths ▸ fits)
  have placed := fun (later : BlockAllocation) (extension : allocation.Extends later) =>
    ClosureRuntimeLayer.closureInitialization_memory (embedding := later.embedding) codePointer
      lengths
      (fun index source target field lookup =>
        (related index source target field lookup).transport extension)
      objects allocated set
  obtain ⟨here, preservation, -⟩ := placed allocation (.refl _)
  obtain ⟨_, count, encodes⟩ := here.rcRead
  obtain ⟨later, extension, laterReady⟩ :=
    ready.allocate keeps preservation (Nat.le_refl _) here.validBlock
      (CertiLean.Runtime.HeapObject.initialClosure_valid function arity fixedArgs numFixedFit
        objects)
      (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialClosure]) count encodes
      (here.countWritable nofun) fun later extension =>
        ⟨function, arity, fixedArgs, rfl, Nat.lt_trans numFixedFit arityFit,
          (placed later extension).1⟩
  exact ⟨later, laterMemory, extension, preservation, laterReady⟩

end TieReady

namespace RouteTie

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry allocation : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
  {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {block : Block}

/-! ## New objects that meet the conditions of the tie -/

/-- A new constructor object whose scalar area is related at its block meets the conditions of the
tie. -/
theorem Fresh.constructor {object : ConstructorImage} {fields : List SourceValue}
    (scalarArea : ConstructorScalarRelation fields object.usizeFields object.scalarBytes memory
      block) :
    Fresh need code strings ghost allocation (object.sourceObject fields) memory block where
  released := fun _ => .of_cascades (.inl ⟨_, _, _, rfl⟩)
  scalarHeap := fun _ _ _ _ payload => by cases payload; exact scalarArea

/-- The string `text` that `lean_mk_string_unchecked` makes meets the conditions of the tie at its
block. -/
theorem Fresh.string {text : String} {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some laterMemory)
    (holds : stringRep.holds laterMemory text (.pointer memory.nextBlock Offset.zero)) :
    Fresh need code strings ghost allocation (CertiLean.Runtime.HeapObject.initialString text)
      laterMemory memory.nextBlock where
  released := fun _ =>
    .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .string, .inl ⟨rfl, _, _, _, _, rfl⟩⟩))))
  scalarHeaders := by
    rintro _ _ (⟨rfl, -⟩ | ⟨-, _, _, _, _, same⟩ | ⟨-, _, _, same, _⟩) -
    · exact SpecialHeader.stringAllocation allocated
    · cases same
    · cases same
  stringCaps := fun _ _ _ _ _ _ payload => by
    cases payload
    exact (StringArea.initial allocated holds).capacity
  stringAreas := fun _ _ _ _ _ _ _ payload => by
    cases payload
    exact StringArea.initial allocated holds
  others := fun _ _ _ => HeaderTagRelation.stringAllocation allocated
  reads := fun _ =>
    ⟨nofun, fun _ => ⟨fun _ _ _ _ payload =>
      ⟨text, by cases payload; rfl, CertiLean.Source.Claim.stringRep_object holds⟩, nofun⟩⟩

/-- **A persistent array of boxed numbers meets the conditions of the tie** in a block with its
size, its capacity and its elements. -/
theorem Fresh.array {header : CertiLean.Runtime.Header}
    (persistent : header.references = .uncounted)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.array.encode) {numbers : List Nat}
    (small : ∀ number ∈ numbers,
      number < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    (fits : CertiLean.Source.Claim.arrayDataOffset + 8 * numbers.length < UInt64.size)
    {rc : Int32} {carrier : UInt32} {bytes : List UInt8}
    (held : ObjectBlock rc (setHeaderTagOther carrier LeanHeader.constants.arrayTag 0)
      (UInt64.ofNat numbers.length :: UInt64.ofNat numbers.length :: numbers.map taggedWord) bytes
      memory block) :
    Fresh need code strings ghost allocation
      ⟨header, .array numbers.length numbers.length (numbers.map .tagged)⟩ memory block where
  released := fun _ => .of_count?_eq_none (congrArg CertiLean.Runtime.RefCount.count? persistent)
  arrayWrites := fun _ counted => absurd persistent counted
  others := fun _ _ _ => tag ▸ held.headerTag (by decide)
  reads := fun _ => ⟨fun _ _ _ payload => by
    cases payload
    have position : ∀ i : Nat, Int.ofNat (8 + 8 * (i + 2)) =
        ((CertiLean.Source.Claim.arrayDataOffset + 8 * i : Nat) : Int) := fun i => by
      simp only [CertiLean.Source.Claim.arrayDataOffset, Int.ofNat_eq_natCast]
      omega
    refine ⟨numbers.map fun number => .long (taggedWord number),
      ⟨⟨⟨carrier, held.headerRead⟩, held.contents.usizeRead 0 _ rfl,
        held.contents.usizeRead 1 _ rfl, Nat.le_refl _, fits⟩, by simp, fun i inside => ?_,
        fun _ => ⟨held.writable 0 (by simp), fun i inside => ?_⟩, nofun⟩, fun i inside _ => ?_⟩
    · have below : i < numbers.length := by simpa using inside
      have read := held.contents.usizeRead (i + 2) (taggedWord numbers[i]) (by simp [below])
      rw [List.length_nil, Nat.zero_add, position] at read
      rw [List.getElem_map]
      exact read
    · rw [← position]
      exact held.writable (i + 2) (by simpa using inside)
    · simp only [List.getElem_map]
      exact { representation := .tagged _ (small _ (List.getElem_mem _)), allocated := trivial },
    fun _ => ⟨nofun, nofun⟩⟩
  tasks := fun _ counted => absurd persistent counted

/-- **A persistent forced thunk of a boxed number meets the conditions of the tie** in a block with
its value at byte 8. -/
theorem Fresh.thunk {header : CertiLean.Runtime.Header}
    (persistent : header.references = .uncounted)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.thunk.encode) {number : Nat}
    (small : number < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    {closure : Option SourceValue} {rc : Int32} {carrier : UInt32} {words : List UInt64}
    {bytes : List UInt8}
    (held : ObjectBlock rc (setHeaderTagOther carrier LeanHeader.constants.thunkTag 0)
      (taggedWord number :: words) bytes memory block) :
    Fresh need code strings ghost allocation ⟨header, .thunk (some (.tagged number)) closure⟩ memory
      block where
  released := fun _ => .of_count?_eq_none (congrArg CertiLean.Runtime.RefCount.count? persistent)
  others := fun _ _ _ => tag ▸ held.headerTag (by decide)
  reads := fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ _ payload => by
    cases payload
    exact ⟨_, held.contents.usizeRead 0 _ rfl,
      { representation := .tagged _ small, allocated := trivial }⟩⟩⟩
  tasks := fun _ counted => absurd persistent counted

/-- A persistent byte array with its size at byte 8 and data from byte 24 meets the
tie for all original switches, which leave byte writes disabled. -/
theorem Fresh.byteArray {need : RouteNeeds} {code : Name → Value} {strings : Prop}
    {ghost : MpzGhost} {allocation : BlockAllocation} {memory : Memory.State} {block : Block}
    {header : CertiLean.Runtime.Header}
    (persistent : header.references = .uncounted)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.scalarArray.encode) {bytes : List UInt8}
    (fits : CertiLean.Source.Claim.arrayDataOffset + bytes.length < UInt64.size)
    {capacity : Nat} {rc : Int32} {carrier : UInt32}
    (held : ObjectBlock rc (setHeaderTagOther carrier LeanHeader.constants.scalarArrayTag 1)
      [UInt64.ofNat bytes.length, UInt64.ofNat capacity] bytes memory block) :
    Fresh need code strings ghost allocation
      ⟨header, .scalarArray 1 bytes.length capacity bytes⟩ memory block where
  released := fun _ => .of_count?_eq_none (congrArg CertiLean.Runtime.RefCount.count? persistent)
  scalarHeaders := fun _ _ _ counted => absurd persistent counted
  others := fun _ _ _ => tag ▸ held.headerTag (by decide)
  byteSpace := fun on => nomatch on
  byteOwner := fun on => nomatch on
  byteArrays := fun _ _ _ _ payload => by
    cases payload
    exact ⟨block, rfl, fits, held.contents.usizeRead 0 _ rfl, held.contents.scalarRead⟩

/-! ## Ready states -/

/-- **The empty heap is ready at every memory**, at every `need`, code map and ghost, in its own
world at every table of digits. -/
theorem ready_empty (memory : Memory.State) {digits : DigitTable} :
    TieReady projectionIds
      (RouteTie need code strings ghost (BlockAllocation.entry memory.nextBlock digits))
      (BlockAllocation.entry memory.nextBlock digits) CertiLean.Runtime.State.empty memory := by
  have related := GeneratedFunctionStateRelation.ofEmptyHeap (ids := projectionIds) (digits := digits)
    (composites := CompositeEnvironment.empty) (locals := HeapImage.noLocals) (memory := memory)
    (source := CertiLean.Runtime.State.empty) rfl rfl
    (by constructor <;> intros <;> simp_all [HeapImage.noLocals])
  have none : ∀ {address object}, CertiLean.Runtime.State.empty.heap address = some object →
      False := fun found => by cases found
  exact ⟨{ related.runtime with avoidsReserved := fun _ _ => id },
    fun _ _ found => (none found).elim,
    { mpz := ⟨.refl _, fun _ _ _ _ found => (none found).elim⟩
      released := fun _ => .of_releasedHeap (fun _ _ found => (none found).elim) _ _
      scalarHeaders := fun _ _ _ _ found => (none found).elim
      closureHeap := fun _ _ _ _ _ _ found => (none found).elim
      others := fun _ _ _ found => (none found).elim
      scalarHeap := fun _ _ _ _ _ _ found => (none found).elim
      reads := fun _ => ⟨fun _ _ _ _ _ found => (none found).elim, fun _ =>
        ⟨fun _ _ _ _ _ _ found => (none found).elim, fun _ _ _ _ found => (none found).elim⟩⟩
      floatArrays := fun _ _ _ found => (none found).elim
      byteSpace := fun _ _ _ found => (none found).elim
      byteOwner := fun _ _ _ found => (none found).elim
      byteArrays := fun _ _ _ found => (none found).elim
      stringCaps := fun _ _ _ _ found => (none found).elim
      stringAreas := fun _ _ _ _ found => (none found).elim
      arrayWrites := fun _ _ _ found => (none found).elim
      externals := fun _ _ _ found => (none found).elim
      cellWrites := fun _ _ _ found => (none found).elim
      tasks := fun _ _ _ found => (none found).elim }⟩

/-- **From every ready state with a string literal in its memory, the memory of
`lean_mk_string_unchecked` on the literal holds one more string and is ready.** -/
theorem exists_string (framed : ghost.Framed)
    (ready : TieReady projectionIds (RouteTie need code strings ghost entry) allocation state
      memory) {text : String} {pointer : Value}
    (literal : LiteralStringArgumentMemory memory pointer text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds (RouteTie need code strings ghost entry) later
        (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 laterMemory := by
  obtain ⟨_, laterMemory, -, allocated, holds, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh literal fits
  have preservation := stringAllocationMemory_preservesExistingBlocks allocated
  obtain ⟨later, extension, laterReady⟩ :=
    ready.allocate (keepsAllocation framed) preservation (Nat.le_refl _)
      (stringAllocationMemory_objectAllocationMemory allocated).freshBlockValid
      (CertiLean.Runtime.HeapObject.initialString_valid text)
      (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString]) (rc := 1)
      (stringAllocationMemory_headerReads allocated).1
      (show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from ⟨by decide, by decide⟩)
      (CertiLean.Source.Claim.stringAllocationMemory_countWritable allocated)
      fun _ _ => .string allocated holds
  exact ⟨later, laterMemory, extension, preservation, laterReady⟩

/-- **From every ready state a later memory holds one more big number and is ready**, for every
integer, at every headed ghost of the contract route. -/
theorem exists_bigNumber (framed : ghost.Framed) [route : ghost.headed.Route entry]
    (ready : TieReady projectionIds (RouteTie need code strings ghost.headed entry) allocation state
      memory) (value : Int) :
    ∃ (later : BlockAllocation) (laterMemory : Memory.State), allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      TieReady projectionIds (RouteTie need code strings ghost.headed entry) later
        (state.allocate (intObject value)).1 laterMemory := by
  obtain ⟨_, laterMemory, -, allocated, reading, -, count, writable⟩ :=
    (RouteTie.satisfiable ready.1 ready.2 memory (.refl memory)).allocates value
  obtain ⟨later, extension, laterReady⟩ :=
    ready.allocate (keepsAllocation framed.headed) allocated.preservesExistingBlocks (Nat.le_refl _)
      allocated.freshBlockValid (CertiLean.Tactic.Header.IntArithRun.intObject_valid value)
      (fun _ _ _ => by simp [intObject]) count
      (show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from ⟨by decide, by decide⟩)
      writable fun _ _ => .bigNumber reading
  exact ⟨later, laterMemory, extension, allocated.preservesExistingBlocks, laterReady⟩

/-- **The tie holds with all switches except `floats` and `byteWrites` enabled.**
For any projection identifiers there are a code map, a framed ghost of the contract
route, a world, a state and a memory with the state relation, the counts and the tie, whose heap
holds

* the string `"Lean"`, a constructor object with that string, a boxed number, a `size_t` field and a
  scalar byte, a closure of arity 2 that holds the constructor object, and the big number `2 ^ 64`,
  each with the count 1;
* the array `#[5]`, a forced thunk of the value 5 and the byte array `[1, 2]`, without a count, as
  `lean_mark_persistent` leaves them. The byte array witness supplies its live bytes and length
  without establishing the layout needed for writes. -/
theorem exists_every_kind (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady projectionIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some (ConstructorImage.sourceObject ⟨1, [.ref 0, .tagged 5], [7], [9]⟩
        [.heap 0, .tagged 5]) ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ := by
  have small : 5 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 := by decide
  obtain ⟨start, literal, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty "Lean"
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry start.nextBlock)
    CertiLean.Runtime.Heap.empty
  have keeps := fun code => keepsAllocation (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
    (code := code) (strings := True) (entry := BlockAllocation.entry start.nextBlock) framed.headed
  obtain ⟨_, _, -, -, first⟩ := exists_string (projectionIds := projectionIds) framed.headed
    (ready_empty (need := (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds))
      (code := fun _ => .pointer .one Offset.zero) (strings := True) start) literal (by decide)
  obtain ⟨world, _, -, -, second⟩ := first.exists_constructor (keeps _)
    ⟨1, [.ref 0, .tagged 5], [7], [9]⟩
    ⟨by decide, by decide, List.forall_mem_cons.mpr
      ⟨Nat.zero_lt_one, List.forall_mem_singleton.mpr small⟩, by decide⟩ fun _ _ _ => .constructor
  obtain ⟨_, _, -, -, third⟩ := second.exists_closure (function := `function) (arity := 2)
    (step (projectionIds := projectionIds) framed.headed).closure rfl (by decide) (by decide)
    (fixedArgs := [.heap 1]) (targets := [.pointer (world.embedding 1) Offset.zero]) rfl
    (fun index _ _ field lookup => by
      cases index with
      | zero =>
        cases field
        cases lookup
        exact EmbeddedValueRelation.heap_iff.mpr ⟨second.1.sourceNext_eq ▸ Nat.one_lt_two, rfl⟩
      | succ => cases field)
    (by simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject])
  obtain ⟨_, _, -, -, fourth⟩ := exists_bigNumber framed third (2 ^ 64)
  obtain ⟨_, _, -, -, fifth⟩ := fourth.exists_object (keeps _) (rc := 0)
    (object := ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩)
    ⟨trivial, rfl, .inl rfl, Nat.le_refl _, rfl, List.forall_mem_singleton.mpr trivial⟩
    (fun _ _ _ => nofun) rfl fun _ _ _ held _ =>
      Fresh.array (numbers := [5]) (carrier := 0) (bytes := []) rfl rfl
        (List.forall_mem_singleton.mpr small) (by decide) held
  obtain ⟨_, _, -, -, sixth⟩ := fifth.exists_object (keeps _) (rc := 0)
    (object := ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩)
    ⟨trivial, rfl, rfl, trivial, trivial⟩ (fun _ _ _ => nofun) rfl
    fun _ _ _ held _ => Fresh.thunk (carrier := 0) (words := [0]) (bytes := []) rfl rfl small held
  obtain ⟨_, _, -, -, seventh⟩ := sixth.exists_object (keeps _) (rc := 0)
    (object := ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩)
    ⟨trivial, rfl, .inl rfl, by decide, Nat.le_refl _, rfl⟩ (fun _ _ _ => nofun) rfl
    fun _ _ _ held _ => Fresh.byteArray (bytes := [1, 2]) (carrier := 0) rfl rfl (by decide) held
  exact ⟨_, _, _, _, _, _, framed, inferInstance, seventh, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime
