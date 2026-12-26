/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Data.ReleaseCascade
import CertiLean.Simulation.Concrete.Heap.Header.Keeps
import CertiLean.Simulation.Concrete.Heap.Header.Alloc

/-!
# The headers of the special kinds along the steps of a body

`PayloadHeaders select counted` (`Data/ReleaseCascade.lean`) asks the header of its kind
(`SpecialHeader`) at the block of every heap object that `select` picks (only those not persistent
when `counted = true`): the premise of the release of a big number, a string, a scalar
array, a file or a lock by `lean_del_core`. The header is read from the block only
(`SpecialHeader.iff_of_agreesAt`), so the headers survive every step that keeps the block of every
older object, as the string tie does (`Tactic.Certify.StringCall.StringTie`):

* `PayloadHeaders.ofAgreesAt`: every memory that agrees at the block of every heap object;
* `.preserveTarget`, `.write`, `.heap`, `.freeList`: every memory that preserves the existing
  blocks at every world that extends the earlier one, the write of a source local with the
  assignment of a local block, a state with the same heap, the release of blocks that the world
  avoids;
* `.allocateConstructor`, `.replace`, `.allocate`: the allocation of a constructor object when
  `select` picks no constructor, the replacement of a heap object whose replacement, if picked, has
  its header, and the allocation of an object that, if picked, has its header at its new block;
* `.keeps`: the laws of `TieKeeps`, when `select` picks no constructor; `.keepsIncrementZero`,
  `.keepsReplaceStore`, `.keepsErase`, `.keepsFree`, `.keepsPreserveTarget`: the laws
  `KeepsIncrementZero`, `KeepsReplaceStore`, `KeepsErase`, `KeepsFree` and `KeepsPreserveTarget`
  (`.keepsDecrement` and `.keepsRelease` are in `Data/ReleaseCascade.lean`).

The fresh block of `stringAllocationMemory`, the model of `lean_mk_string_unchecked`, has the header
of a string (`SpecialHeader.stringAllocation`), and `Payload.ScalarOf` (the strings, the scalar
arrays and the external objects of a plain class) picks no constructor and no big number
(`Payload.ScalarOf.not_constructor`, `Payload.ScalarOf.not_mpz`), so the headers of these objects
have all these laws.

Every result holds for every selection, program, world, memory and heap.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The fresh block of `stringAllocationMemory` has the header of a string (`SpecialHeader`, tag
249) that the release of a string reads and frees: the string tag, the size word that `malloc`
stored at byte `-8` (the five stores, the copy of the bytes and the terminator all write at byte 0
or above), the freeable range `[-8, stringAllocationBytes)` that `malloc` allocated, and the
capacity word at byte 16, from which the C computes the same size. -/
theorem SpecialHeader.stringAllocation {memory finalMemory : Memory.State} {source : Block}
    {sourceOffset : Int} {byteCount length : Nat}
    (allocated :
      stringAllocationMemory memory source sourceOffset byteCount length = some finalMemory) :
    SpecialHeader .string finalMemory memory.nextBlock := by
  obtain ⟨fits, _, _, _, _, _, written, _, _, mallocEquation, countedStore, headedStore,
    sizedStore, capacityStore, lengthStore, _, copyStore, terminatorStore⟩ :=
    stringAllocationMemory_stores allocated
  -- The copy and the terminator write behind the fields.
  have fields : ∀ {offset : Int}, offset ≤ 24 →
      finalMemory.load .int64 memory.nextBlock offset =
        written.load .int64 memory.nextBlock offset := fun {offset} below => by
    rw [Memory.State.load_store_other_same_block terminatorStore
        (by right; simp [Memory.chunkSize, stringDataOffset]; omega),
      Memory.State.load_storeBytes_of_le copyStore
        (by simp [Memory.chunkSize, stringDataOffset]; omega)]
  have word : finalMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (stringAllocationBytes byteCount))) := by
    rw [fields (by decide),
      Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block countedStore (by simp [Memory.chunkSize])]
    exact Memory.State.load_malloc mallocEquation
  refine ⟨(HeaderTagRelation.stringAllocation allocated).tagRead, ⟨_, word, ?_⟩,
    UInt64.ofNat (byteCount + 1), ?_, word.trans ?_⟩
  · rw [Offset.intOfNat_toNat_ofInt (by unfold stringAllocationBytes; omega)
        (by simp only [stringAllocationBytes]; simp [UInt64.size] at fits; omega),
      Memory.State.rangePermission_store terminatorStore,
      Memory.State.rangePermission_storeBytes copyStore,
      Memory.State.rangePermission_store lengthStore,
      Memory.State.rangePermission_store capacityStore,
      Memory.State.rangePermission_store sizedStore,
      Memory.State.rangePermission_store headedStore,
      Memory.State.rangePermission_store countedStore,
      Memory.State.rangePermission_store mallocEquation]
    exact memory.allocate_rangePermission (-8) _ .freeable
  · rw [fields (by decide),
      Memory.State.load_store_other_same_block lengthStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_same capacityStore,
      Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
        (chunk := .int64) (value := .long _) (by rfl) trivial]
  · rw [stringAllocationBytes, ← Int.ofNat_eq_natCast, Offset.ofInt_natCast, UInt64.ofNat_add]
    rfl

/-- A constructor is no object of `Payload.ScalarOf`. -/
theorem _root_.CertiLean.Runtime.Payload.ScalarOf.not_constructor
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {kind : CertiLean.Runtime.SpecialTag} :
    ¬ (CertiLean.Runtime.Payload.constructor objectFields usizeFields scalarBytes).ScalarOf
      kind := by
  rintro (⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, payload, _⟩) <;>
    cases payload

/-- A big number is no object of `Payload.ScalarOf`. -/
theorem _root_.CertiLean.Runtime.Payload.ScalarOf.not_mpz {value : Int}
    {kind : CertiLean.Runtime.SpecialTag} :
    ¬ (CertiLean.Runtime.Payload.mpz value).ScalarOf kind := by
  rintro (⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, payload, _⟩) <;>
    cases payload

namespace PayloadHeaders

variable {select : CertiLean.Runtime.Payload → CertiLean.Runtime.SpecialTag → Prop}
  {counted : Bool} {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}

/-- The headers survive every memory that agrees with `memory` at the block of every object of the
heap, in the same world and state. -/
theorem ofAgreesAt {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State}
    (headers : PayloadHeaders select counted allocation state memory)
    (agrees : ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      state.heap address = some object → memory.AgreesAt later (allocation.embedding address)) :
    PayloadHeaders select counted allocation state later :=
  fun address object kind found selected isCounted below =>
    (SpecialHeader.iff_of_agreesAt (agrees found)).mpr
      (headers address object kind found selected isCounted below)

/-- The headers of a heap related to `memory` survive every memory that preserves the existing
blocks of `memory`, in every world that extends `allocation`: every heap object keeps its block
(`BlockAllocation.Extends.toBlock_eq`) and that block is valid. -/
theorem preserveTarget {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (headers : PayloadHeaders select counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks later) :
    PayloadHeaders select counted laterAllocation state later := by
  intro address object kind found selected isCounted _
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact (SpecialHeader.iff_of_agreesAt
    (preservation.agrees _ (relation.heapBlockValid found))).mpr
    (headers address object kind found selected isCounted (relation.heapAddressBelow found))

/-- The headers survive the write of a source local with the assignment of a local block of the
generated function: the write keeps the heap, and the block of an allocated source address is not
a local block (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem write {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (headers : PayloadHeaders select counted allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    PayloadHeaders select counted allocation (state.write fvarId value) laterMemory := by
  intro address object kind finalLookup selected isCounted below
  have found := finalLookup
  rw [CertiLean.Runtime.State.write_heap] at found
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact laterRelation.localBlock lookup)
  exact (SpecialHeader.iff_of_agreesAt
    (Memory.assignLocation_agreesAt_of_ne different assignment)).mpr
    (headers address object kind found selected isCounted below)

/-- The headers read the source state only through its heap. -/
theorem heap {allocation : BlockAllocation} {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (headers : PayloadHeaders select counted allocation state memory)
    (same : later.heap = state.heap) : PayloadHeaders select counted allocation later memory :=
  fun address object kind found => headers address object kind (same ▸ found)

/-- The headers survive the release of blocks of `reserved` (`Memory.State.freeList`) at a source
heap related to the released memory, whose world avoids `reserved`. -/
theorem freeList {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (headers : PayloadHeaders select counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    PayloadHeaders select counted allocation state freed :=
  headers.ofAgreesAt fun address _ found => memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation

/-- The headers survive the allocation of a constructor object and the write of a source local,
at every later world and every memory that keeps the block of each older object, when `select`
picks no constructor (`constructors`): every older object keeps its block and its contents. -/
theorem allocateConstructor {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (constructors : ∀ objectFields usizeFields scalarBytes kind,
      ¬ select (.constructor objectFields usizeFields scalarBytes) kind)
    (headers : PayloadHeaders select counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    PayloadHeaders select counted laterAllocation
      ((state.allocateConstructor info fields).1.write fvarId value) laterMemory := by
  intro address object kind found selected isCounted _
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    exact (constructors _ _ _ kind selected).elim
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact (SpecialHeader.iff_of_agreesAt (agrees old)).mpr
      (headers address object kind old selected isCounted (relation.heapAddressBelow old))

/-- The headers survive the replacement of the object `o` at `a` by `replacement`, in every memory
`later` that agrees with `memory` at every block other than that of `a` (`agree`), when
`replacement`, if `select` picks it, has the header of its kind at the block of `a` in `later`
(`held`): every other object keeps its block, apart from that of `a` by the injectivity of the
world below `next`. -/
theorem replace {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (headers : PayloadHeaders select counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (held : ∀ kind, select replacement.payload kind →
      (counted = true → replacement.header.references ≠ .uncounted) →
        SpecialHeader kind later (allocation.embedding a)) :
    PayloadHeaders select counted allocation (state.replaceObject a replacement) later := by
  intro address object kind found' selected isCounted below
  by_cases here : address = a
  · subst here
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at found'
    subst found'
    exact held kind selected isCounted
  · have old : state.heap address = some object := by
      simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, here,
        ↓reduceIte] using found'
    exact (SpecialHeader.iff_of_agreesAt (agree _ fun same => here
      (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow found) same))).mpr
      (headers address object kind old selected isCounted below)

/-- The headers survive the allocation of `object` at the source frontier, in every memory that
preserves the existing blocks of `memory` and every world that extends `allocation`, when
`object`, if `select` picks it, has the header of its kind at its new block (`fresh`; a string by
`SpecialHeader.stringAllocation`): every older object keeps its block (`preserveTarget`). -/
theorem allocate {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (headers : PayloadHeaders select counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks later)
    (fresh : ∀ kind, select object.payload kind →
      (counted = true → object.header.references ≠ .uncounted) →
        SpecialHeader kind later (laterAllocation.embedding allocation.sourceNext)) :
    PayloadHeaders select counted laterAllocation (state.allocate object).1 later := by
  intro address candidate kind found selected isCounted below
  by_cases new : address = state.next
  · subst new
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    rw [relation.sourceNext_eq]
    exact fresh kind selected isCounted
  · have old : state.heap address = some candidate :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state object address new).symm.trans
        found
    exact headers.preserveTarget relation extension preservation address candidate kind old
      selected isCounted below

/-- The headers of the strings, scalar arrays, files and locks survive the allocation of the
string object of `text` by `stringAllocationMemory` (the model of `lean_mk_string_unchecked`), in
every world that extends `allocation` and maps the new address to the fresh block: that block has
the header of a string (`SpecialHeader.stringAllocation`), and every older object keeps its block
(`allocate`). -/
theorem allocateString {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State} {text : String}
    {source : Block} {sourceOffset : Int} {byteCount length : Nat}
    (headers : PayloadHeaders CertiLean.Runtime.Payload.ScalarOf counted allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (allocated : stringAllocationMemory memory source sourceOffset byteCount length = some later)
    (mapped : laterAllocation.embedding allocation.sourceNext = memory.nextBlock) :
    PayloadHeaders CertiLean.Runtime.Payload.ScalarOf counted laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 later :=
  headers.allocate relation extension (stringAllocationMemory_preservesExistingBlocks allocated)
    fun kind selected _ => by
      rcases selected with ⟨rfl, -⟩ | ⟨-, _, _, _, _, payload⟩ | ⟨-, _, _, payload, _⟩
      · rw [mapped]
        exact SpecialHeader.stringAllocation allocated
      · simp [CertiLean.Runtime.HeapObject.initialString] at payload
      · simp [CertiLean.Runtime.HeapObject.initialString] at payload

/-- The headers have the laws of `TieKeeps` when `select` picks no constructor. -/
theorem keeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (constructors : ∀ objectFields usizeFields scalarBytes kind,
      ¬ select (.constructor objectFields usizeFields scalarBytes) kind) :
    TieKeeps projectionIds (PayloadHeaders select counted) where
  preserve := fun _ _ _ _ _ _ headers relation extension preserved =>
    headers.preserveTarget relation extension preserved
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ headers laterRelation lookup assignment =>
    headers.write laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ headers relation freedReserved freedEquation =>
    headers.freeList relation freedReserved freedEquation
  heap := fun _ _ _ _ headers same => headers.heap same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ headers relation extension agrees =>
    allocateConstructor constructors headers relation extension
      fun _ _ found => (agrees found).agrees _ rfl

/-- The headers are kept by the pair of a source increment and its target count write
(`IncrementTarget`), for every `select`: the write stores the count word of the incremented block
(`SpecialHeader.iff_of_storeCount`), an increment keeps an uncounted object uncounted, and every
other object keeps its block (`replace`). -/
theorem keepsIncrementZero : KeepsIncrementZero (PayloadHeaders select counted) := by
  intro _ _ allocation _ _ memory _ _ n _ relation _ step effect headers
  cases step with
  | taggedChecked =>
      have same : _ = _ := effect
      subst same
      exact headers
  | @heap object address _ _ _ lookup =>
      simp only [IncrementTarget] at effect
      have held : ∀ kind, select object.payload kind →
          (counted = true →
            (object.withReferences (object.header.references.increment n.toNat)).header.references ≠
              .uncounted) →
            SpecialHeader kind memory (allocation.embedding address) :=
          fun kind selected isCounted =>
        headers _ _ kind lookup selected (fun countedTrue uncounted => isCounted countedTrue
          (by simp [CertiLean.Runtime.HeapObject.withReferences, uncounted,
            CertiLean.Runtime.RefCount.increment]))
          (relation.heapAddressBelow lookup)
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact headers.replace relation lookup
          (fun _ different => Memory.State.store_agreesAt_of_ne different stored)
          fun kind selected isCounted =>
            (SpecialHeader.iff_of_storeCount stored).mpr (held kind selected isCounted)
      · exact headers.replace relation lookup (fun block _ => Memory.State.AgreesAt.refl _ block)
          held

/-- The headers are kept by the replacement of a heap object by a constructor object with a store
at byte 4 or above into its block, when `select` picks no constructor (`replace`). -/
theorem keepsReplaceStore
    (constructors : ∀ objectFields usizeFields scalarBytes kind,
      ¬ select (.constructor objectFields usizeFields scalarBytes) kind) :
    KeepsReplaceStore (PayloadHeaders select counted) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ storedEquation headers
  obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ := constructor
  exact headers.replace relation lookup
    (fun _ different => Memory.State.store_agreesAt_of_ne different storedEquation)
    fun kind selected _ => (constructors objectFields usizeFields scalarBytes kind
      (payload ▸ selected)).elim

/-- The headers are kept by the source erasure of a heap object with no target write. -/
theorem keepsErase : KeepsErase (PayloadHeaders select counted) :=
  fun _ _ headers => headers.eraseObject _

/-- The headers are kept by the free of a range of a block that holds no object of the heap. -/
theorem keepsFree : KeepsFree (PayloadHeaders select counted) := by
  intro _ _ _ _ _ _ _ _ _ _ avoids freedEquation headers
  exact headers.ofAgreesAt fun _ _ found =>
    Memory.State.free_agreesAt_of_ne (avoids found) freedEquation

/-- The headers are kept by target-only activity that preserves every existing block, for a world
that extends the earlier one (`preserveTarget`). -/
theorem keepsPreserveTarget : KeepsPreserveTarget (PayloadHeaders select counted) :=
  fun relation extension preservation headers =>
    headers.preserveTarget relation extension preservation

end PayloadHeaders

end CertiLean.CompCert.V318.Concrete.Runtime
