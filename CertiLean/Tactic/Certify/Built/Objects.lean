/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Route.Arrays
import CertiLean.Tactic.Certify.Route.Built

/-!
# Objects of every kind and count in a held heap

`HeapHeld` asks that every object of the heap is held at its block. This module makes such objects,
by the calls and stores of `lean.h`, so the claims at built memories (`BuiltRuns`) speak of calls
with these arguments.

* `StepsTo.heapHeld`: what a call of the runtime makes of a held heap under the tie of the route is
  a held heap.
* From every held heap a later one has one more object, with one reference:
  `HeapHeld.exists_array`: an array of any capacity and any elements
  (`lean_mk_empty_array_with_capacity`, then a push in place for each element);
  `HeapHeld.exists_constructor`: a constructor object with any object fields, `size_t` fields and
  scalar bytes (`lean_alloc_ctor` and the setters);
  `HeapHeld.exists_closure`: a closure with any fixed arguments (`lean_alloc_closure` and
  `lean_closure_set`);
  `HeapHeld.exists_string`: any string (`lean_mk_string_unchecked` on a literal);
  `HeapHeld.exists_bigNumber`: the object of any big number;
  `HeapHeld.exists_cell`: a thunk, forced or not, or a reference.
* `HeapHeld.exists_count`: an object with one reference can get every count, by the store of
  `lean_inc_ref_n`, and it can become persistent (`HeapHeld.recount`).

The theorem for scalar arrays is in `BuiltScalarArrays.lean`. All results hold for every program,
code map, set of reserved blocks and held heap, at every choice of the parts: the new object is held
in every part (`HeapHeld.beside`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **A new block with given bytes.** From every memory a later one keeps every block and has
`bytes` at the start of the next block, as the static data of a caller. -/
theorem exists_bytesBlock (memory : Memory.State) (bytes : List UInt8) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      laterMemory.validBlock memory.nextBlock ∧
      Global.BytesReadback laterMemory memory.nextBlock bytes := by
  obtain ⟨laterMemory, stored⟩ := Memory.State.storeBytes_exists_of_rangePermission
    (memory.allocate 0 bytes.length).1 memory.nextBlock 0 (Memory.injectBytes bytes)
    (by simpa [Memory.injectBytes] using memory.allocate_rangePermission 0 bytes.length .writable)
  refine ⟨laterMemory, ((Memory.State.PreservesExistingBlocks.refl memory).allocate 0 _).storeBytes
    (by simp [Memory.State.validBlock]) stored, ?_, ?_⟩
  · have valid := memory.allocate_validBlock_new 0 bytes.length
    unfold Memory.State.validBlock at valid ⊢
    rwa [Memory.State.nextBlock_storeBytes stored]
  · simpa [Global.BytesReadback, Memory.injectBytes, Int.ofNat_eq_natCast] using
      Memory.State.loadBytes_storeBytes_same stored

/-- Allocate a fixed-size special object and store its pointer-sized fields. These
kinds never consult a capacity word to compute the size of the block. -/
theorem exists_specialBlock (memory : Memory.State) {kind : CertiLean.Runtime.SpecialTag}
    (cell : kind = .thunk ∨ kind = .ref ∨ kind = .task ∨ kind = .promise ∨ kind = .external) {words : List Value}
    (kept : ∀ word ∈ words, Memory.decode .int64 (Memory.encode .int64 word) = word) :
    ∃ laterMemory, ObjectAllocationMemory memory laterMemory ∧
      DecRef.CountAt laterMemory memory.nextBlock Offset.zero 1 ∧
      laterMemory.validAccess .int32 memory.nextBlock 0 .writable = true ∧
      SpecialHeader kind laterMemory memory.nextBlock ∧
      ∀ index word, words[index]? = some word →
        laterMemory.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * index)) = some word := by
  obtain ⟨allocated, transition⟩ :=
    ConstructorAllocationMemory.exists_transition memory kind.encode 0 words.length 0
  have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
  have large := Int.le_trans (eight_le_constructorAllocationBytes 0 words.length 0)
    (constructorAllocationBytes_le_blockBytes 0 words.length 0)
  have header : SpecialHeader kind allocated memory.nextBlock :=
    { tagRead := transition.tagRead (by cases kind <;> decide)
      sizeWord := ⟨_, transition.sizeWordRead,
        Memory.State.rangePermission_of_subrange _ _ _ _ _ (-8) _ _
          transition.rangePermission_nextBlock (by omega) (Int.le_refl _)
          (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)
          (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)⟩
      sized := by rcases cell with rfl | rfl | rfl | rfl | rfl <;> trivial }
  refine ⟨storeObjectFields memory.nextBlock 0 words allocated, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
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
  · refine storeSlots_induction (SpecialHeader kind · memory.nextBlock) 0 words allocated
      (fun index word earlier stored _ _ held store => ?_) header
    have load {chunk : Clight.MemoryChunk} {offset : Int}
        (below : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8) :
        stored.load chunk memory.nextBlock offset = earlier.load chunk memory.nextBlock offset :=
      Memory.State.load_store_other_same_block store
        (.inr (by simp only [Int.ofNat_eq_natCast] at below ⊢; omega))
    have tag : Memory.dereferenceLocation ProjectionHeaderClight.signedIntType stored
          memory.nextBlock Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType earlier memory.nextBlock
          Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) := by
      simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
        ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
      rw [load (by decide)]
    rcases cell with rfl | rfl | rfl | rfl | rfl <;>
      exact (SpecialHeader.iff_of_eq tag (load (by decide))
        fun high => Memory.State.rangePermission_store store ..).mpr held
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    have writable := transition.scalarSuffixWritable .int64 (8 * index)
      (by simp only [Memory.chunkSize, constructorScalarBytes]; omega)
      (by simp [Memory.aligned, Memory.chunkAlignment] <;> omega)
    have read := load_storeSlots_self (block := memory.nextBlock) (chunk := .int64)
      (offset := fun index => 8 + 8 * index) 0 index words allocated word found
      (by simpa using writable)
      (fun later above => by simp only [Memory.chunkSize]; omega)
    rw [Nat.zero_add, kept word (List.mem_of_getElem? found)] at read
    exact read

/-- **The block of a thunk or a reference.** From every memory, the block of
`lean_alloc_small_object` with room for `words`, the header of `lean_set_st_header(o, kind, 0)` and
a store of each of `words` after the header give a memory that keeps every older block. The new
block has the count 1, which can be written, the header that a release of the kind reads, and the
words. -/
theorem exists_cellBlock (memory : Memory.State) {kind : CertiLean.Runtime.SpecialTag}
    (cell : kind = .thunk ∨ kind = .ref) {words : List Value}
    (kept : ∀ word ∈ words, Memory.decode .int64 (Memory.encode .int64 word) = word) :
    ∃ laterMemory, ObjectAllocationMemory memory laterMemory ∧
      DecRef.CountAt laterMemory memory.nextBlock Offset.zero 1 ∧
      laterMemory.validAccess .int32 memory.nextBlock 0 .writable = true ∧
      SpecialHeader kind laterMemory memory.nextBlock ∧
      ∀ index word, words[index]? = some word →
        laterMemory.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * index)) = some word := by
  exact exists_specialBlock memory (cell.imp_right Or.inl) kept

namespace HeapHeld

open Lean
open CertiLean
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NewArray)
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Claim (arrayAllocationMemory_exists)
open CertiLean.Source.Model (CapacityFits arrayObject intObject)

variable {need : RouteNeeds} {strings : Prop} {code : Name → Value} {reserved : Block → Prop}
  {allocation later : BlockAllocation} {state laterState : CertiLean.Runtime.State}
  {memory laterMemory : Memory.State}

/-- **What a call of the runtime makes of a held heap is a held heap**, when it leaves the relation,
the counts and the tie of the route (`StepsTo`), at every choice of the parts. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.StepsTo.heapHeld
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation}
    (steps : StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed entry)) projectionIds
      reserved allocation memory later laterState laterMemory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    HeapHeld need code strings reserved later laterState laterMemory :=
  TieHeld.heapHeld ⟨steps.relation, steps.tied.1, steps.tied.2⟩ fun block inside =>
    steps.frame.validBlock (reservedValid block inside)

/-- In the world that a new object extends, its block is the next one of the memory. -/
theorem nextBlock (held : HeapHeld need code strings reserved allocation state memory) :
    allocation.extend.embedding state.next = memory.nextBlock := by
  rw [held.sourceNext_eq, BlockAllocation.extend_new, held.targetNext_eq]

/-- **One more object at every choice of the parts.** When a change of the memory places an object
in the heap without objects, in every part, it places the object beside those of every held heap, in
the parts of that heap. -/
theorem beside (held : HeapHeld need code strings reserved allocation state memory)
    {object : CertiLean.Runtime.HeapObject}
    (alone :
      HeapHeld .all code True reserved allocation
          { state with heap := CertiLean.Runtime.Heap.empty } memory →
        ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
          HeapHeld .all code True reserved allocation.extend
            (CertiLean.Runtime.State.allocate
              { state with heap := CertiLean.Runtime.Heap.empty } object).1 laterMemory) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend (state.allocate object).1
        laterMemory := by
  obtain ⟨laterMemory, kept, placed⟩ := alone
    { held with
      wellFormed := ⟨nofun, nofun⟩
      objects := nofun }
  have found := CertiLean.Runtime.Heap.insert_self CertiLean.Runtime.Heap.empty state.next object
  exact ⟨laterMemory, kept, held.allocate (placed.wellFormed.validObjects _ _ found)
    allocation.extend_extends placed.sourceNext_eq placed.targetNext_eq kept
    (placed.objects _ _ found).of_all⟩

/-- **From every held heap a later one has one more array**, of any capacity whose size fits in
64 bits and of any elements that are related to C values: the array of
`lean_mk_empty_array_with_capacity` after a push in place for each element. Every older block is
kept. -/
theorem exists_array (held : HeapHeld need code strings reserved allocation state memory)
    {capacity : Nat} (fits : CapacityFits capacity) {elements : List SourceValue}
    {values : List Value} (room : elements.length ≤ capacity)
    (objects : CertiLean.Runtime.allObjectValues elements)
    (related : allocation.ArgumentsRelation elements values) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate (arrayObject capacity elements)).1 laterMemory :=
  held.beside fun held => by
    obtain ⟨_, allocated, -⟩ := arrayAllocationMemory_exists memory fits
    obtain ⟨laterMemory, -, array, slots⟩ :=
      (NewArray.of_allocation fits allocated).pushes (values := []) values
        (by rw [List.length_nil, Nat.zero_add, ← related.length_eq]; exact room)
        (related.canonical objects) fun _ below => absurd below (Nat.not_lt_zero _)
    rw [List.nil_append] at array slots
    have ready := held.tieHeld dispatcherIds
    have framed := (MpzGhost.withMalloc_framed allocation CertiLean.Runtime.Heap.empty).headed
    have laws := RouteTie.arrayLaws (need := RouteNeeds.all) (code := code) (strings := True)
      (entry := allocation) framed rfl rfl rfl
    exact ⟨laterMemory, array.transition.preservesExistingBlocks,
      (laws.toNewArrayLaws.withCounts.allocate ready.relation ⟨ready.counts, ready.tied⟩
        held.reservedValid room objects (related.length_eq ▸ array) slots related).1.heapHeld
          held.reservedValid⟩

/-- A heap held in every part is the start of placements of closures and constructor objects
(`CompleteFrom`). -/
theorem complete {composites : CompositeEnvironment}
    (held : HeapHeld .all code True reserved allocation state memory) :
    CompleteFrom composites (fun first firstState firstMemory =>
      first = allocation ∧ firstState = state ∧ firstMemory = memory) code reserved allocation state
      memory :=
  .start ⟨rfl, rfl, rfl⟩ fun address object _ _ _ found payload =>
    (held.objects address object found).scalars rfl _ _ _ payload

/-- What placements of closures and constructor objects (`CompleteFrom`) make of a heap held in
every part is held in every part. -/
theorem of_complete {composites : CompositeEnvironment}
    (held : HeapHeld .all code True reserved allocation state memory)
    (complete : CompleteFrom composites (fun first firstState firstMemory =>
      first = allocation ∧ firstState = state ∧ firstMemory = memory) code reserved later laterState
      laterMemory) :
    HeapHeld .all code True reserved later laterState laterMemory := by
  have tied := held.tieHeld dispatcherIds
  have ready : ∀ {first firstState firstMemory},
      first = allocation ∧ firstState = state ∧ firstMemory = memory →
        ClosureCallerReady dispatcherIds code first firstState firstMemory reserved ∧
          ∀ block, reserved block → firstMemory.validBlock block := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨⟨tied.relation, tied.counts, tied.tied.closureHeap rfl⟩, held.reservedValid⟩
  refine ReachedFrom.heapHeld (complete.reachedFrom ready) (fun _ => complete.scalarHeapReady ready)
    ready ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  exact ⟨_, _, MpzGhost.withMalloc_framed _ _, tied.tied.withoutScalars⟩

/-- Related lists have related entries at each index. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ArgumentsRelation.entries
    {sources : List SourceValue} {targets : List Value}
    (related : allocation.ArgumentsRelation sources targets) (index : Nat) (source : SourceValue)
    (target : Value) (found : sources[index]? = some source)
    (lookup : targets[index]? = some target) : allocation.ValueRelation source target := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨within, rfl⟩ := List.getElem?_eq_some_iff.mp lookup
  exact related.getElem inside within

/-- **From every held heap a later one has one more constructor object**, of any constructor within
the limits of `lean_alloc_ctor`, any object fields that are related to C values, any `size_t` fields
and any scalar bytes: the object of `lean_alloc_ctor` after its setters. Every older block is
kept. -/
theorem exists_constructor (held : HeapHeld need code strings reserved allocation state memory)
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List SourceValue} {targets : List Value}
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (related : allocation.ArgumentsRelation fields targets)
    (objects : CertiLean.Runtime.allObjectValues fields) {words : List UInt64} {bytes : List UInt8}
    (wordCount : words.length = info.usize) (byteCount : bytes.length = info.ssize) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate (constructorWith info fields words bytes)).1 laterMemory :=
  held.beside fun held => by
    obtain ⟨_, allocated⟩ := ConstructorAllocationMemory.exists_transition memory info.cidx
      info.size info.usize info.ssize
    obtain ⟨_, _, laterMemory, setters, wordsSet, bytesSet⟩ :=
      exists_setters (composites := CompositeEnvironment.empty) targets readiness allocated
        wordCount byteCount
    have fresh : ¬ memory.validBlock memory.nextBlock := by simp [Memory.State.validBlock]
    exact ⟨laterMemory, setters.preservesExistingBlocks fresh
        (preservesExistingBlocks_storeObjectFields fresh 0 targets _
          allocated.preservesExistingBlocks),
      held.of_complete (.construct held.complete readiness arity related.length_eq.symm
        related.entries objects allocated wordCount byteCount (arity ▸ setters) (arity ▸ wordsSet)
        (arity ▸ bytesSet))⟩

/-- **From every held heap a later one has one more closure**, of any function that has a C function
in `code`, with any arity below `2 ^ 16` and any fewer fixed arguments that are related to C values:
the object of `lean_alloc_closure` after `lean_closure_set`. Every older block is kept. -/
theorem exists_closure (held : HeapHeld need code strings reserved allocation state memory)
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {functionBlock : Block} {functionOffset : Offset} (arityFit : arity < 2 ^ 16)
    (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (related : allocation.ArgumentsRelation fixedArgs targets)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocateClosure function arity fixedArgs).1 laterMemory :=
  held.beside fun held => by
    obtain ⟨_, allocated⟩ :=
      exists_closureAllocationMemory memory (code function) arity fixedArgs.length
    obtain ⟨laterMemory, set⟩ := exists_closureSetMemory memory.nextBlock 0 targets _
      fun position inside => by
        rw [Nat.zero_add]
        exact closureAllocationMemory_argumentWritable allocated (related.length_eq ▸ inside)
    exact ⟨laterMemory, closureSetMemory_preservesExistingBlocks set
        (closureAllocationMemory_preservesExistingBlocks allocated)
        (by simp [Memory.State.validBlock]),
      held.of_complete (composites := CompositeEnvironment.empty) (.place held.complete arityFit
        numFixedFit codePointer related.length_eq.symm related.entries objects allocated set)⟩

/-- **A new object that is no constructor leaves a held heap**, when its block is the next one,
every older block is kept, its count can be written, and it meets the conditions of the tie of the
route at its block. -/
theorem place (held : HeapHeld need code strings reserved allocation state memory)
    {object : CertiLean.Runtime.HeapObject} (valid : object.Valid RuntimeLimits.lean64)
    (kind : ∀ objectFields usizeFields scalarBytes,
      object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (allocated : ObjectAllocationMemory memory laterMemory)
    (counts : CountsReady.Fresh 0 allocation.extend object laterMemory memory.nextBlock)
    {containers : Bool}
    (fresh : RouteTie.Fresh need code strings
      (MpzGhost.withMalloc allocation state.heap).headed allocation.extend object laterMemory
      memory.nextBlock containers) :
    memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend (state.allocate object).1 laterMemory :=
  have framed := (MpzGhost.withMalloc_framed allocation state.heap).headed
  have ready := held.tieHeld dispatcherIds
  ⟨allocated.preservesExistingBlocks,
    (StepsTo.allocate
      ((CountsReady.keepsAllocation 0).and (RouteTie.keepsAllocationWith framed containers))
      ready.relation ⟨ready.counts, ready.tied⟩ held.reservedValid valid kind allocated
      ⟨counts, fresh⟩).1.heapHeld held.reservedValid⟩

/-- **From every held heap beside the bytes of a literal a later one has one more string** with this
text: the object of `lean_mk_string_unchecked`. -/
theorem exists_stringOf (held : HeapHeld need code strings reserved allocation state memory)
    {text : String} {pointer : Value} (literal : LiteralStringArgumentMemory memory pointer text)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend
        (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 laterMemory := by
  obtain ⟨_, laterMemory, -, allocated, holds, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh literal fits
  exact ⟨laterMemory, held.place (CertiLean.Runtime.HeapObject.initialString_valid text)
    (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString])
    (stringAllocationMemory_objectAllocationMemory allocated) (.newString allocated)
    (.string allocated holds)⟩

/-- **From every held heap a later one has one more string**, with any text whose size fits in 64
bits: a new block gets the bytes of the literal, and `lean_mk_string_unchecked` copies them. -/
theorem exists_string (held : HeapHeld need code strings reserved allocation state memory)
    (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ later laterMemory, allocation.Extends later ∧
      memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved later
        (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 laterMemory := by
  obtain ⟨_, kept, valid, readback⟩ := exists_bytesBlock memory (Global.generatedStringBytes text)
  obtain ⟨_, withLiteral⟩ := held.other kept.frontierMonotone fun address object found =>
    kept.agrees _ (held.objects address object found).valid
  obtain ⟨laterMemory, preserved, later⟩ :=
    withLiteral.exists_stringOf ⟨_, rfl, valid, readback⟩ fits
  exact ⟨_, laterMemory,
    (allocation.weakenTarget_extends _ _).trans (BlockAllocation.extend_extends _),
    kept.trans preserved, later⟩

/-- **From every held heap a later one has one more big number**, of any integer. -/
theorem exists_bigNumber (held : HeapHeld need code strings reserved allocation state memory)
    (value : Int) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend (state.allocate (intObject value)).1
        laterMemory := by
  obtain ⟨_, laterMemory, -, allocated, reading, -, count, writable⟩ :=
    ((inferInstance : (MpzGhost.withMalloc allocation state.heap).headed.Route
      allocation).satisfiable fun address below => by
        unfold Memory.State.validBlock
        rw [held.targetNext_eq]
        exact allocation.embedding.maps_below below).allocates value
  exact ⟨laterMemory, held.place (CertiLean.Tactic.Header.IntArithRun.intObject_valid value)
    (fun _ _ _ => by simp [intObject]) allocated
    ⟨⟨1, count, by decide, by decide⟩, (by decide : 1 + 0 < 2 ^ 31), fun _ => writable⟩
    (.bigNumber reading)⟩

/-- **From every held heap a later one has one more thunk or reference**, with children that are
related to C values: the thunk of `lean_thunk_pure`, which has its value, or of `lean_mk_thunk`,
which has its closure, or the object of `lean_st_mk_ref`. -/
theorem exists_cell (held : HeapHeld need code strings reserved allocation state memory)
    {object : CertiLean.Runtime.HeapObject} (valid : object.Valid RuntimeLimits.lean64)
    (single : object.header.references = .singleThreaded 1) {children : List SourceValue}
    (cell : object.payload.elements? false true = some children)
    (objects : CertiLean.Runtime.allObjectValues children)
    (related : ∀ child ∈ children, ∃ word, allocation.ValueRelation child word) :
    ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
      HeapHeld need code strings reserved allocation.extend (state.allocate object).1
        laterMemory := by
  have extension := allocation.extend_extends
  -- The word of a child, or null.
  have word (child : Option SourceValue) (member : ∀ value, child = some value →
      value ∈ children) : ∃ word, Memory.decode .int64 (Memory.encode .int64 word) = word ∧
        ∀ (index : Nat) (later : Memory.State),
          later.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * index)) = some word →
            NullableHeld allocation.extend later memory.nextBlock index child := by
    cases child with
    | none => exact ⟨.long 0, rfl, fun _ _ load => load⟩
    | some value =>
        obtain ⟨word, relation⟩ := related value (member value rfl)
        exact ⟨word, OnceStatics.decode_encode_int64_of_object relation.representation
          (objects value (member value rfl)), fun _ _ load =>
            ⟨word, relation.transport extension, load⟩⟩
  have placed {kind : CertiLean.Runtime.SpecialTag} (isCell : kind = .thunk ∨ kind = .ref)
      {words : List Value}
      (kept : ∀ word ∈ words, Memory.decode .int64 (Memory.encode .int64 word) = word)
      (block : ∀ later, SpecialHeader kind later memory.nextBlock →
        (∀ index word, words[index]? = some word →
          later.load .int64 memory.nextBlock (Int.ofNat (8 + 8 * index)) = some word) →
        ContainerBlock allocation.extend object.payload later memory.nextBlock) :
      ∃ laterMemory, memory.PreservesExistingBlocks laterMemory ∧
        HeapHeld need code strings reserved allocation.extend (state.allocate object).1
          laterMemory := by
    obtain ⟨laterMemory, allocated, count, writable, header, loads⟩ :=
      exists_cellBlock memory isCell kept
    exact ⟨laterMemory, held.place valid
      (fun _ _ _ constructor => by rw [constructor] at cell; cases cell) allocated
      ⟨⟨1, count, by rw [single]; exact ⟨by decide, by decide⟩⟩,
        by rw [single]; exact (by decide : 1 + 0 < 2 ^ 31), fun _ => writable⟩
      (.cell valid single cell (block laterMemory header loads))⟩
  obtain ⟨header, payload⟩ := object
  cases payload with
  | thunk value closure =>
      cases cell
      obtain ⟨first, firstKept, firstHeld⟩ := word value fun _ same => by simp [same]
      obtain ⟨second, secondKept, secondHeld⟩ := word closure fun _ same => by simp [same]
      exact placed (.inl rfl) (words := [first, second]) (by simp [firstKept, secondKept])
        fun later held loads =>
          ⟨held, firstHeld 0 later (loads 0 _ rfl), secondHeld 1 later (loads 1 _ rfl)⟩
  | ref value =>
      cases cell
      obtain ⟨first, firstKept, firstHeld⟩ := word (some value) fun _ same => by simp_all
      exact placed (.inr rfl) (words := [first]) (by simp [firstKept]) fun later held loads =>
        ⟨held, firstHeld 0 later (loads 0 _ rfl)⟩
  | _ => cases cell

/-- **An object keeps its contents under every new count.** After the store of the encoding of a
count at the word `m_rc` of an object the heap is held again, in the state where the object has this
count. The new count is 0 (the object becomes persistent), or the old and the new one are
counts of one thread. -/
theorem recount (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some object) {references : CertiLean.Runtime.RefCount}
    {rc : Int32}
    (recounts : references = .uncounted ∨ ∃ before after,
      object.header.references = .singleThreaded before ∧ references = .singleThreaded after)
    (encodes : references.Encodes rc) (fits : references.IncrementFits 0)
    (store :
      memory.store .int32 (allocation.embedding address) 0 (.int rc.toUInt32) =
        some laterMemory) :
    HeapHeld need code strings reserved allocation
      (state.replaceObject address (object.withReferences references)) laterMemory :=
  TieHeld.heapHeld
    (RouteTie.recount (MpzGhost.withMalloc_framed allocation state.heap).headed
      (held.tieHeld dispatcherIds) found recounts encodes fits store)
    fun block inside => by
      have valid := held.reservedValid block inside
      unfold Memory.State.validBlock at valid ⊢
      rwa [Memory.State.nextBlock_store store]

/-- The exact store that changes the count, for transporting extra payload properties. -/
theorem exists_countStore (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some object) {before : Nat}
    (single : object.header.references = .singleThreaded before) {count : Nat}
    (positive : 0 < count) (bound : count < 2 ^ 31) :
    ∃ laterMemory, memory.store .int32 (allocation.embedding address) 0
        (.int (Int32.ofNat count).toUInt32) = some laterMemory ∧
      HeapHeld need code strings reserved allocation
        (state.replaceObject address (object.withReferences (.singleThreaded count)))
        laterMemory := by
  obtain ⟨laterMemory, store⟩ := memory.store_exists_of_validAccess .int32
    (allocation.embedding address) 0 (.int (Int32.ofNat count).toUInt32)
    ((held.objects address object found).counts.2.2 (by rw [single]; exact nofun))
  exact ⟨laterMemory, store,
    held.recount found (.inr ⟨before, count, single, rfl⟩)
      ⟨positive, Int32.toInt_ofNat_of_lt (by omega)⟩ (show count + 0 < 2 ^ 31 from bound) store⟩

/-- **From every held heap a later one gives an object any count of one thread**, when the object
has such a count: the store of `lean_inc_ref_n` and of `lean_dec_ref`. No other block changes. -/
theorem exists_count (held : HeapHeld need code strings reserved allocation state memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (found : state.heap address = some object) {before : Nat}
    (single : object.header.references = .singleThreaded before) {count : Nat}
    (positive : 0 < count) (bound : count < 2 ^ 31) :
    ∃ laterMemory, (∀ block, block ≠ allocation.embedding address →
        memory.AgreesAt laterMemory block) ∧
      HeapHeld need code strings reserved allocation
        (state.replaceObject address (object.withReferences (.singleThreaded count)))
        laterMemory := by
  obtain ⟨laterMemory, store, after⟩ := held.exists_countStore found single positive bound
  exact ⟨laterMemory, fun _ different => Memory.State.store_agreesAt_of_ne different store, after⟩

end HeapHeld

end CertiLean.CompCert.V318.Concrete.Runtime
