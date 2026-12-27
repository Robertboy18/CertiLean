/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.SetGuard
public import CertiLean.Simulation.Concrete.Heap.Counted
public import CertiLean.Simulation.Concrete.Heap.Shape
public import CertiLean.Simulation.Concrete.Layers.CountedIncrement

/-!
# The heap boundary of the simulation points

`HeapBoundary ids reserved shapes headroom world source memory` is the heap part of the
simulation relation at a simulation point of a generated body, in one record:

* `invariant`: the source shapes, `HeapInvariant shapes source` (`Heap/Shape.lean`);
* `relation`: the source-to-target heap relation of the framed steps,
  `AllocationStateRelation ids reserved world source memory` (`State.lean`), with its frozen fields;
* `counts`: the per-object count facts, `CountsReady headroom world source memory`
  (`Heap/Counts.lean`): the `m_rc` word of every heap object, of any kind, encodes its count,
  has room for increments by `headroom`, and is writable.

The target permissions of constructor blocks follow from the field `storage` of
`ConstructorHeaderRelation` (`ConstructorStorage`): the block of a counted object, and a block whose
`m_rc` word is writable (as `counts` gives), is a heap block, freeable from byte `-8` (its
`malloc` size word) to the end of its `constructorBlockBytes …` bytes, so every aligned access
inside them is permitted at every level (`constructorBlock_validAccess`,
`ConstructorHeaderRelation.validAccess`).

* Derived premises: `HeapBoundary.exists_incrementTarget` (the target count write of a counted
  increment, the premise of `IncrementTarget`) and `HeapBoundary.exists_decrementMemory` (that of
  a non-final `lean_dec_ref`, from `CountsReady.exists_decrementMemory` at any ready counts); the
  premise of the scalar and `size_t` setters is `AllocationStateRelation.scalarAreaWritable` of the
  field `relation` at a counted object, and that of the object `cases` is
  `HeapInvariant.discriminantShape` of the field `invariant`.
* Preservation: `HeapBoundary.increment`, `HeapBoundary.decrement`, `HeapBoundary.allocate` (an
  object that is not a constructor, such as a string or an MPZ number), and
  `HeapBoundary.enter`, the boundary at the entry of a callee from that of the caller (as
  `HeapInvariant.bindParams_enter`).
* At the simulation points of the counted framed steps (`Heap/Counted.lean`) the boundary holds
  at every entry (`HeapBoundary`'s anonymous constructor on the invariant, the runtime field of the
  located entry and `CountsReady`) when their source fact carries the invariant; `framedIncHeapRecursive`, `framedDecHeapRecursive` and
  `framedCheckedDecHeapRecursive` are the counted steps at the fact
  `HeapInvariant shapes ∧ CountsAbove floor`, and the persistent steps keep every fact
  (`countedPersistentIncRecursive`, `countedPersistentDecRecursive`).
* Input placement: `HeapBoundary.of_heapImage`, the boundary of the source state of a well-formed
  heap image (`HeapImage.lean`) in the memory that places it in any initial memory, with every
  image value related to its C value and every block of the initial memory avoided;
  `HeapBoundary.of_imageArgumentsFresh`, the same for arguments placed by a heap image
  (`ImageArguments`), with the source and C arguments related, and `HeapBoundary.of_imageArguments`
  without the avoided blocks.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- Freeable permission at an offset grants every permission there. -/
theorem State.hasPermission_of_freeable {memory : State} {kind : PermissionKind}
    {block : Block} {offset : Int}
    (freeable : memory.hasPermission kind block offset .freeable = true)
    (requested : Permission) :
    memory.hasPermission kind block offset requested = true := by
  unfold State.hasPermission at freeable ⊢
  revert freeable
  cases memory.permissionAt kind block offset with
  | none => intro freeable; cases freeable
  | some actual =>
      intro freeable
      cases actual <;> cases requested <;>
        first
          | rfl
          | simp [Permission.implies, Permission.rank] at freeable

/-- Freeable permission on a range grants every permission on it. -/
theorem State.rangePermission_of_freeable {memory : State} {kind : PermissionKind}
    {block : Block} {low high : Int}
    (freeable : memory.rangePermission kind block low high .freeable = true)
    (requested : Permission) :
    memory.rangePermission kind block low high requested = true := by
  unfold State.rangePermission at freeable ⊢
  exact
    allOffsets_true_of_imp (fun _ holds => State.hasPermission_of_freeable holds requested)
      _ _ freeable

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-! ## Target permissions of constructor blocks -/

/--
Every aligned access from byte `-8` (the `malloc` size word) to the end of the
`constructorBlockBytes …` bytes of a block with freeable current permission on them is permitted at
every level.
-/
theorem constructorBlock_validAccess {objectFields usizeFields scalarBytes : Nat}
    {memory : Memory.State} {block : Block}
    (freeable :
      memory.rangePermission .current block (-8)
          (constructorBlockBytes objectFields usizeFields scalarBytes) .freeable =
        true)
    (chunk : Clight.MemoryChunk) {offset : Int} (lowerBound : -8 ≤ offset)
    (inside :
      offset + Int.ofNat (Memory.chunkSize chunk) ≤
        constructorBlockBytes objectFields usizeFields scalarBytes)
    (isAligned : Memory.aligned chunk offset = true) (requested : Memory.Permission) :
    memory.validAccess chunk block offset requested = true := by
  unfold Memory.State.validAccess
  rw [isAligned, Bool.and_true]
  have size : (0 : Int) ≤ Int.ofNat (Memory.chunkSize chunk) := Int.natCast_nonneg _
  apply Memory.State.rangePermission_of_freeable
  exact
    memory.rangePermission_of_subrange .current block (-8)
      (constructorBlockBytes objectFields usizeFields scalarBytes) offset
      (offset + Int.ofNat (Memory.chunkSize chunk)) .freeable freeable
      (by omega) lowerBound inside (by omega)

namespace ConstructorHeaderRelation

/--
Every aligned access from byte `-8` to the end of the `constructorBlockBytes …` bytes of a related
constructor block whose `m_rc` word is writable is permitted at every level: a block with a
writable `m_rc` word is a heap block (`ConstructorStorage.freeable_of_countWritable`), freeable on
that range.
-/
theorem validAccess {header : CertiLean.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat} {memory : Memory.State} {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes memory block)
    (writable : memory.validAccess .int32 block 0 .writable = true)
    (chunk : Clight.MemoryChunk) {offset : Int} (lowerBound : -8 ≤ offset)
    (inside :
      offset + Int.ofNat (Memory.chunkSize chunk) ≤
        constructorBlockBytes objectFields usizeFields scalarBytes)
    (isAligned : Memory.aligned chunk offset = true) (requested : Memory.Permission) :
    memory.validAccess chunk block offset requested = true :=
  constructorBlock_validAccess (relation.storage.freeable_of_countWritable writable) chunk
    lowerBound inside isAligned requested

/-- The `size_t` and scalar area of a related constructor block whose `m_rc` word is writable is
writable. -/
theorem scalarSuffixWritable {header : CertiLean.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat} {memory : Memory.State} {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes memory block)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    ConstructorScalarSuffixWritable objectFields usizeFields scalarBytes memory block := by
  intro chunk offset inside isAligned
  have lower := constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes
  refine relation.validAccess writable chunk
    (Int.le_trans (show (-8 : Int) ≤ 0 by decide) (Int.natCast_nonneg _)) ?_ isAligned .writable
  have bound :
      8 + 8 * objectFields + offset + Memory.chunkSize chunk ≤
        8 + 8 * objectFields + constructorScalarBytes usizeFields scalarBytes := by
    omega
  simp [constructorAllocationBytes] at lower ⊢
  omega

/-- The `m_rc` word of a related constructor block of a counted object is writable: the block of a
counted object is a heap block (`ConstructorStorage.freeable_of_ne_uncounted`). -/
theorem countWritable {header : CertiLean.Runtime.Header}
    {objectFields usizeFields scalarBytes : Nat} {memory : Memory.State} {block : Block}
    (relation :
      ConstructorHeaderRelation header objectFields usizeFields scalarBytes memory block)
    (counted : header.references ≠ .uncounted) :
    memory.validAccess .int32 block 0 .writable = true := by
  have lower := constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes
  refine
    constructorBlock_validAccess (relation.storage.freeable_of_ne_uncounted counted) .int32
      (by decide) ?_ rfl .writable
  simp [constructorAllocationBytes, Memory.chunkSize] at lower ⊢
  omega

end ConstructorHeaderRelation

/--
`ScalarAreaWritable`, the premise of the scalar and `size_t` setters, holds for every local `target`
whose object is counted (`State.CountedAt`), in every memory related to the source state: the
block of a counted constructor object is a heap block, so its `m_rc` word is writable
(`ConstructorHeaderRelation.countWritable`), and with it the `size_t` and scalar area
(`ConstructorHeaderRelation.scalarSuffixWritable`).
-/
theorem AllocationStateRelation.scalarAreaWritable {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {blockAllocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    {target : FVarId} (counted : source.CountedAt target) :
    ScalarAreaWritable blockAllocation source memory target :=
  fun read lookup payload =>
    let header := (relation.constructors _ _ _ _ _ lookup payload).headerRead
    header.scalarSuffixWritable (header.countWritable (counted _ read _ lookup))

/-- The `m_rc` word of every counted constructor object of a related source state is writable. -/
theorem AllocationStateRelation.countWritable {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {blockAllocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State} (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    {objectFields : List SourceValue} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (lookup : source.heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (counted : object.header.references ≠ .uncounted) :
    memory.validAccess .int32 (blockAllocation.embedding address) 0 .writable = true :=
  (relation.constructors _ _ _ _ _ lookup payload).headerRead.countWritable counted

/--
A fresh `malloc` block (`Memory.State.malloc`) of `bytes ≥ 4` bytes whose `m_rc` word holds `rc`
inhabits the one-object allocation boundary, with that count word at the old frontier
`memory.nextBlock`, writable.
-/
theorem ObjectAllocationMemory.exists_counted (memory : Memory.State) (rc : Int32) {bytes : Int}
    (large : 4 ≤ bytes) :
    ∃ finalMemory,
      ObjectAllocationMemory memory finalMemory ∧
        DecRef.CountAt finalMemory memory.nextBlock Offset.zero rc ∧
          finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true := by
  obtain ⟨allocated, mallocEquation⟩ := memory.malloc_exists bytes (by omega)
  have writable : allocated.validAccess .int32 memory.nextBlock 0 .writable = true := by
    rw [Memory.State.validAccess_malloc mallocEquation]
    exact memory.allocate_validAccess (-8) bytes .int32 0 .writable (by decide)
      (by simp [Memory.chunkSize]; omega) rfl
  obtain ⟨finalMemory, stored⟩ :=
    allocated.store_exists_of_validAccess .int32 _ 0 (.int rc.toUInt32) writable
  have fresh : ¬ memory.validBlock memory.nextBlock := fun valid =>
    memory.validBlock_ne_nextBlock _ valid rfl
  refine ⟨finalMemory, ⟨?_, ?_, ?_⟩, DecRef.CountAt.of_store stored, ?_⟩
  · exact (Memory.State.malloc_preservesExistingBlocks mallocEquation).store fresh stored
  · have valid := memory.allocate_validBlock_new (-8) bytes
    rw [Memory.allocate_block] at valid
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.State.nextBlock_store stored, Memory.State.nextBlock_malloc mallocEquation]
    exact valid
  · rw [Memory.State.nextBlock_store stored, Memory.State.nextBlock_malloc mallocEquation]
  · rw [Memory.State.validAccess_store stored]
    exact writable

/-- Every object of the source state after allocating `image` from `state` satisfies `P` when
every object of `state` does and the source object of every constructor image
(`ConstructorImage.sourceObject`) does. -/
theorem HeapImage.sourceFrom_heap {P : CertiLean.Runtime.HeapObject → Prop}
    (constructors :
      ∀ (object : ConstructorImage) objectFields, P (object.sourceObject objectFields)) :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      (∀ address object, state.heap address = some object → P object) →
      ∀ address object, (HeapImage.sourceFrom state image).heap address = some object → P object
  | [], _, objects => objects
  | _ :: rest, state, objects =>
      HeapImage.sourceFrom_heap constructors rest _ fun address candidate lookup => by
        simp only [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert] at lookup
        split at lookup
        · cases lookup
          exact constructors _ _
        · exact objects address candidate lookup

/--
Arguments placed by a heap image: the well-formed heap image `image` and the argument values
`values`, each a boxed scalar that fits `lean_box` or a reference to an object of `image`
(`ImageValue.WellFormed`).
-/
structure ImageArguments where
  /-- The constructor objects that the arguments point to, children before parents. -/
  image : HeapImage
  /-- The arguments, in order. -/
  values : List ImageValue
  /-- The image is well-formed. -/
  wellFormed : image.WellFormed
  /-- Every argument is a boxed scalar that fits `lean_box` or a reference to an image object. -/
  valuesWellFormed : ∀ value ∈ values, value.WellFormed image.length

namespace ImageArguments

/-- The source arguments: the source values of `values`. -/
def sources (inputs : ImageArguments) : List CertiLean.Runtime.Value :=
  inputs.values.map ImageValue.source

/-- The C arguments in the memory built from `initialMemory`: the C values of `values` at the
object pointers of `image.target initialMemory`. -/
def targets (inputs : ImageArguments) (initialMemory : Memory.State) : List Value :=
  inputs.values.map (ImageValue.target (inputs.image.target initialMemory).2)

end ImageArguments

/--
The non-final `lean_dec_ref(o)` on a heap object whose count is single-threaded and above 1 has a
memory effect (`DecrementMemory`) wherever the counts are ready (`CountsReady`, at any headroom):
its count word holds the count, above 1, and is writable.
-/
theorem CountsReady.exists_decrementMemory {headroom : Nat} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (counts : CountsReady headroom allocation source memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {references : Nat}
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded references) (above : 1 < references) :
    ∃ laterMemory, DecrementMemory memory (allocation.embedding address) laterMemory := by
  obtain ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts address object lookup
  have rcValue : rc.toInt = references := by
    rw [single] at encodes
    exact encodes.2
  have rcAbove : 1 < rc := by
    rw [Int32.lt_iff_toInt_lt]
    have one : (1 : Int32).toInt = 1 := by decide
    omega
  obtain ⟨laterMemory, stored⟩ :=
    DecRef.store_some (.int (rc - 1).toUInt32) (writable (by rw [single]; nofun))
  exact ⟨laterMemory, rc, rc - 1, count, CertiLean.Runtime.RcModel.decRef_of_one_lt rcAbove,
    stored⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-! ## The boundary -/

/--
`HeapBoundary ids reserved shapes headroom world source memory`: the heap part of the simulation
relation between the source state `source` and the target memory `memory` in the world `allocation`,
at a simulation point whose generated frame owns the blocks `reserved`:

* `invariant`: the source shapes (`HeapInvariant shapes source`);
* `relation`: the source-to-target heap relation of the framed steps (`AllocationStateRelation`);
* `counts`: the per-object count facts (`CountsReady headroom`).

The target permissions of constructor blocks follow from `relation`
(`ConstructorHeaderRelation.validAccess`), and the writable `m_rc` word of every object is part of
`counts`.
-/
structure HeapBoundary (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (shapes : ShapeContext) (headroom : Nat) (blockAllocation : BlockAllocation)
    (source : CertiLean.Runtime.State) (memory : Memory.State) : Prop where
  /-- The source shapes: every object lies below `next` and every local has its claimed shape. -/
  invariant : HeapInvariant shapes source
  /-- The source-to-target heap relation of the framed steps. -/
  relation : AllocationStateRelation ids reserved blockAllocation source memory
  /-- The `m_rc` word of every heap object encodes its count, with room for `headroom` more, and
  is writable. -/
  counts : CountsReady headroom blockAllocation source memory

namespace HeapBoundary

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {shapes : ShapeContext} {headroom : Nat} {blockAllocation : BlockAllocation}
  {source : CertiLean.Runtime.State} {memory : Memory.State}

/-- The boundary does not read the table of digits of the world. -/
theorem withDigits
    (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    (digits : DigitTable) :
    HeapBoundary ids reserved shapes headroom (blockAllocation.withDigits digits) source memory :=
  ⟨boundary.invariant, boundary.relation.withDigits digits, boundary.counts⟩

/-! ### Derived premises -/

/--
`lean_inc_ref_n(o, n)` on a heap object has a memory effect, for every `n`: the count word holds
a count, writable when the object is counted (an uncounted object's word is `0`, which the increment
keeps).
-/
theorem exists_incrementMemory
    (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (lookup : source.heap address = some object) (n : USize) :
    ∃ laterMemory,
      RefCountRuntimeLayer.IncrementMemory memory (blockAllocation.embedding address) n laterMemory := by
  obtain ⟨⟨_, count, encodes⟩, _, writable⟩ := boundary.counts address object lookup
  exact RefCountRuntimeLayer.exists_incrementMemory_of_encodes count encodes writable

/--
The target count write of every nonpersistent source increment by `n` exists
(`IncrementTarget`): memory is unchanged for a tagged value, and a heap object's count word has
the effect of `lean_inc_ref_n` (`exists_incrementMemory`).
-/
theorem exists_incrementTarget
    (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {value : CertiLean.Runtime.Value} {n : USize} {check : Bool}
    {later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value n.toNat check false source later) :
    ∃ laterMemory, IncrementTarget blockAllocation value n memory laterMemory := by
  cases step with
  | taggedChecked => exact ⟨memory, rfl⟩
  | heap lookup => exact boundary.exists_incrementMemory lookup n

/--
The non-final `lean_dec_ref(o)` on a heap object whose count is single-threaded and above 1 has a
memory effect (`DecrementMemory`) at every boundary: `CountsReady.exists_decrementMemory` at its
counts.
-/
theorem exists_decrementMemory
    (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {references : Nat}
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded references) (above : 1 < references) :
    ∃ laterMemory, DecrementMemory memory (blockAllocation.embedding address) laterMemory :=
  boundary.counts.exists_decrementMemory lookup single above

/-- The count write of an increment of the object at `address` keeps the block of every other
object of the heap: the embedding is injective on allocated addresses. -/
theorem incrementTarget_agreesAt
    (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {address other : SourceAddress} {object otherObject : CertiLean.Runtime.HeapObject}
    {n : USize} {laterMemory : Memory.State}
    (lookup : source.heap address = some object)
    (otherLookup : source.heap other = some otherObject) (different : other ≠ address)
    (effect : IncrementTarget blockAllocation (.heap address) n memory laterMemory) :
    memory.AgreesAt laterMemory (blockAllocation.embedding other) := by
  obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
  · exact
      Memory.State.store_agreesAt_of_ne
        (fun same =>
          different
            (blockAllocation.embedding.address_unique (boundary.relation.heapAddressBelow otherLookup)
              (boundary.relation.heapAddressBelow lookup) same))
        stored
  · exact Memory.State.AgreesAt.refl _ _

/-! ### Preservation -/

/--
A nonpersistent source increment by `n ≤ LEAN_RC_INC_MAX` within the headroom, paired with its
target count write, keeps the boundary at `headroom - n`: it is a shape step
(`ShapeStep.increment`), keeps the relation (`AllocationStateRelation.increment`) and the counts
(`CountsReady.increment`).
-/
theorem increment (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {value : CertiLean.Runtime.Value} {n : USize} {check : Bool}
    {later : CertiLean.Runtime.State} {laterMemory : Memory.State}
    (small : n ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX) (room : n.toNat ≤ headroom)
    (step : CertiLean.Runtime.Increment value n.toNat check false source later)
    (effect : IncrementTarget blockAllocation value n memory laterMemory) :
    HeapBoundary ids reserved shapes (headroom - n.toNat) blockAllocation later laterMemory :=
  ⟨boundary.invariant.step (ShapeStep.increment step),
    boundary.relation.increment small step effect,
    boundary.counts.increment boundary.relation small room step effect⟩

/--
A nonpersistent non-final source decrement of a heap object, paired with the count write of
`lean_dec_ref`, keeps the boundary: it is a shape step (`ShapeStep.decrementNonfinal`), keeps the
relation (`AllocationStateRelation.decrement`) and the counts (`CountsReady.decrement`).
-/
theorem decrement (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {address : SourceAddress} {check : Bool} {knownObjects : Option Nat}
    {later : CertiLean.Runtime.State} {laterMemory : Memory.State}
    (step :
      CertiLean.Runtime.DecrementNonfinal (.heap address) check false knownObjects source
        later)
    (effect : DecrementMemory memory (blockAllocation.embedding address) laterMemory) :
    HeapBoundary ids reserved shapes headroom blockAllocation later laterMemory :=
  ⟨boundary.invariant.step (ShapeStep.decrementNonfinal step),
    boundary.relation.decrement step effect,
    boundary.counts.decrement boundary.relation step effect⟩

/--
Target-only activity that preserves every existing block keeps the boundary in a later world with
the same source frontier (`AllocationStateRelation.preserveTarget`, `CountsReady.preserveTarget`).
-/
theorem preserveTarget (boundary : HeapBoundary ids reserved shapes headroom blockAllocation source memory)
    {laterMemory : Memory.State} (preservation : memory.PreservesExistingBlocks laterMemory) :
    ∃ laterAllocation,
      blockAllocation.Extends laterAllocation ∧ laterAllocation.sourceNext = blockAllocation.sourceNext ∧
        HeapBoundary ids reserved shapes headroom laterAllocation source laterMemory := by
  obtain ⟨laterAllocation, extension, next_eq, relation⟩ :=
    boundary.relation.preserveTarget preservation
  exact
    ⟨laterAllocation, extension, next_eq,
      ⟨boundary.invariant, relation,
        boundary.counts.preserveTarget boundary.relation extension preservation⟩⟩

/--
The allocation of one valid object that is not a constructor (a string, an MPZ number, …) in the
fresh block of `ObjectAllocationMemory` keeps the boundary in the extended world, when the
runtime's allocation leaves at the fresh block a writable count word that encodes the count of
the new object, with room for `headroom`: allocation is a shape step (`ShapeStep.allocate`), the
relation follows from `GeneratedFunctionStateRelation.allocateNonConstructorObject`, and the
counts from `CountsReady.allocate`.
-/
theorem allocate {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {finalMemory : Memory.State}
    (boundary : HeapBoundary ids (LocalBlock locals) shapes headroom blockAllocation source memory)
    (allocation : Memory.LocalAllocationInvariant composites locals memory)
    (object : CertiLean.Runtime.HeapObject) (valid : object.Valid RuntimeLimits.lean64)
    (nonConstructor :
      ∀ objectFields usizeFields scalarBytes,
        object.payload ≠ .constructor objectFields usizeFields scalarBytes)
    (transition : ObjectAllocationMemory memory finalMemory)
    (freshCount :
      ∃ rc : Int32,
        DecRef.CountAt finalMemory memory.nextBlock Offset.zero rc ∧
          object.header.references.Encodes rc)
    (freshFits : object.header.references.IncrementFits headroom)
    (freshWritable : finalMemory.validAccess .int32 memory.nextBlock 0 .writable = true) :
    HeapBoundary ids (LocalBlock locals) shapes headroom blockAllocation.extend (source.allocate object).1
      finalMemory :=
  ⟨boundary.invariant.step (ShapeStep.allocate boundary.invariant.heapBelowNext object),
    ((GeneratedFunctionStateRelation.allocateNonConstructorObject
        ⟨boundary.relation, allocation⟩ object valid nonConstructor transition).1).runtime,
    boundary.counts.allocate boundary.relation transition.preservesExistingBlocks freshCount
      freshFits freshWritable⟩

/--
**Entry.** Binding arguments with the parameter shapes in the fresh frame
`CertiLean.Source.Model.enter source` of a source state with a relation and counts gives a state
with the boundary: the invariant holds by `HeapInvariant.bindParams_enter`, and binding keeps the
heap and the frontier, so the relation and the counts carry over.
-/
theorem enter {primitives : CertiLean.Runtime.Primitives} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {entryState : CertiLean.Runtime.State}
    (relation : AllocationStateRelation ids reserved blockAllocation source memory)
    (counts : CountsReady headroom blockAllocation source memory)
    (shaped : ParametersShaped shapes source.heap parameters arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) parameters arguments
        (CertiLean.Source.Model.enter source) = some entryState) :
    HeapBoundary ids reserved shapes headroom blockAllocation entryState memory := by
  obtain ⟨heap_eq, next_eq, _⟩ :=
    bindParams_shaped (context := shapes) (state := CertiLean.Source.Model.enter source) bound
      shaped (fun _ _ read => nomatch read)
  refine ⟨HeapInvariant.bindParams_enter shaped relation.sourceWellFormed.heapBelowNext bound,
    relation.ofSameHeap heap_eq next_eq, ?_⟩
  intro address object lookup
  rw [heap_eq] at lookup
  exact counts address object lookup

/--
**Input placement: a heap image gives the boundary.** For every well-formed heap image `image`,
every initial memory `initialMemory` and every headroom with `1 + headroom < 2 ^ 31`, some world
carries the `HeapBoundary` of the source state `image.source` in the memory
`(image.target initialMemory).1` that places the image in `initialMemory`, with no shape claims
and the blocks of no local reserved, and relates every image value well-formed among the image
objects to its C value at the object pointers `(image.target initialMemory).2`; it maps no object
to a block valid in `initialMemory` (the image objects get fresh blocks). Every object of
`image.source` is a constructor with count 1, so the count words have room for `headroom`
increments, and the world relates the `size_t` fields and scalar bytes of every object to the
words and bytes placed after its object fields.
-/
theorem of_heapImage (ids : ProjectionHeaderClight.Identifiers) (image : HeapImage)
    (wellFormed : image.WellFormed) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          image.source (image.target initialMemory).1 ∧
        EmbeddedConstructorScalarHeapRelation allocation.embedding image.source.heap
          (image.target initialMemory).1 ∧
        (∀ value : ImageValue, value.WellFormed image.length →
          allocation.ValueRelation value.source
            (value.target (image.target initialMemory).2)) ∧
        allocation.embedding.Avoids fun block => initialMemory.validBlock block := by
  have base :=
    GeneratedFunctionStateRelation.ofEmptyHeap (ids := ids) (digits := .witness)
      (source := CertiLean.Runtime.State.empty) rfl rfl
      (show Memory.LocalAllocationInvariant CompositeEnvironment.empty HeapImage.noLocals
          initialMemory by
        constructor <;> intros <;> simp_all [HeapImage.noLocals])
  obtain ⟨allocation, relation, values, avoids, -, scalarHeap⟩ :=
    HeapImage.exists_stateRelation_targetFrom ids image [] _ _ initialMemory base rfl
      (fun value valueWellFormed => by
        cases value with
        | tagged payload =>
            exact
              { representation := .tagged payload valueWellFormed
                allocated := trivial }
        | ref index => exact absurd valueWellFormed (Nat.not_lt_zero index))
      wellFormed
  have objects :=
    HeapImage.sourceFrom_heap
      (P := fun object =>
        (∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes) ∧
          object.header.references = .singleThreaded 1)
      (fun _ _ => ⟨⟨_, _, _, rfl⟩, rfl⟩) image CertiLean.Runtime.State.empty
      (fun _ _ lookup => by
        simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup)
  refine
    ⟨allocation,
      ⟨⟨relation.runtime.sourceWellFormed.heapBelowNext, fun _ value _ => Shaped.none _ value⟩,
        relation.runtime, ?_⟩,
      scalarHeap (EmbeddedConstructorScalarHeapRelation.empty _ initialMemory),
      fun value valueWellFormed => values value (by simpa using valueWellFormed),
      avoids _ (fun _ valid => valid) fun _ below => absurd below (Nat.not_lt_zero _)⟩
  exact CountsReady.of_constructors relation.runtime fun address object lookup => by
    obtain ⟨⟨objectFields, usizeFields, scalarBytes, payload⟩, references⟩ :=
      objects address object lookup
    exact
      ⟨⟨_, _, _, payload⟩, by rw [references]; exact room,
        relation.runtime.countWritable lookup payload (by rw [references]; nofun)⟩

/--
**Input placement of arguments, in fresh blocks.** For arguments placed by a heap image
(`ImageArguments`), every initial memory `initialMemory` and every headroom with
`1 + headroom < 2 ^ 31`, some world carries the `HeapBoundary` of `inputs.image.source` in the
memory `(inputs.image.target initialMemory).1` (`of_heapImage`), relates the source arguments
`inputs.sources` to the C arguments `inputs.targets initialMemory`, relates the `size_t` fields
and scalar bytes of the source heap to the placed memory, and maps no object to a block valid in
`initialMemory`: every set of blocks of the caller's memory (such as the globals of the statics)
is avoided.
-/
theorem of_imageArgumentsFresh (ids : ProjectionHeaderClight.Identifiers)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      (HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          inputs.image.source (inputs.image.target initialMemory).1 ∧
        allocation.ArgumentsRelation inputs.sources (inputs.targets initialMemory) ∧
        EmbeddedConstructorScalarHeapRelation allocation.embedding inputs.image.source.heap
          (inputs.image.target initialMemory).1) ∧
        allocation.embedding.Avoids fun block => initialMemory.validBlock block := by
  obtain ⟨allocation, boundary, scalarHeap, values, avoids⟩ :=
    of_heapImage ids inputs.image inputs.wellFormed initialMemory room
  refine ⟨allocation, ⟨boundary, ?_, scalarHeap⟩, avoids⟩
  have related :
      ∀ arguments : List ImageValue,
        (∀ value ∈ arguments, value.WellFormed inputs.image.length) →
          allocation.ArgumentsRelation (arguments.map ImageValue.source)
            (arguments.map (ImageValue.target (inputs.image.target initialMemory).2)) := by
    intro arguments
    induction arguments with
    | nil => intro _; exact .nil
    | cons value rest ih =>
        intro wellFormed
        exact
          .cons (values value (wellFormed value (.head _)))
            (ih fun other member => wellFormed other (.tail _ member))
  exact related inputs.values inputs.valuesWellFormed

/--
**Input placement of arguments.** For arguments placed by a heap image (`ImageArguments`), every
initial memory `initialMemory` and every headroom with `1 + headroom < 2 ^ 31`, some world carries
the `HeapBoundary` of `inputs.image.source` in the memory `(inputs.image.target initialMemory).1`
(`of_heapImage`), relates the source arguments `inputs.sources` to the C arguments
`inputs.targets initialMemory` and relates the `size_t` fields and scalar bytes of the source heap
to the placed memory (`of_imageArgumentsFresh` without the fresh blocks).
-/
theorem of_imageArguments (ids : ProjectionHeaderClight.Identifiers) (inputs : ImageArguments)
    (initialMemory : Memory.State) {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          inputs.image.source (inputs.image.target initialMemory).1 ∧
        allocation.ArgumentsRelation inputs.sources (inputs.targets initialMemory) ∧
        EmbeddedConstructorScalarHeapRelation allocation.embedding inputs.image.source.heap
          (inputs.image.target initialMemory).1 :=
  (of_imageArgumentsFresh ids inputs initialMemory room).imp fun _ => And.left

end HeapBoundary

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace LocatedEntryRelation

section FramedIncHeapRecursive

variable
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}

include moduleName declarationNames output resolved runtimeBoundary runtimeHeader main certified
    program runtime primitives

/--
`countedIncRecursive` at the fact `HeapInvariant shapes ∧ CountsAbove floor`: a nonpersistent
increment `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX` extends a counted framed simulation of
its continuation `next` at `headroom` to one of `inc x n c false; next` at `headroom + n`, keeping
the source shapes (`ShapeStep.increment`) and the floor (`CountsAbove.increment`). With the
located entry and `CountsReady` these facts are the `HeapBoundary` at every entry (its anonymous
constructor).
-/
theorem framedIncHeapRecursive
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {shapes : ShapeContext}
    (small : count ≤ 0x10000)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom
        (fun source => HeapInvariant shapes source ∧ CountsAbove floor source) next) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (headroom + count)
      (fun source => HeapInvariant shapes source ∧ CountsAbove floor source)
      (.inc objectId count check false next) :=
  countedIncRecursive (certified := certified) includes checkedProgramInput header
    directTarget functionNames small
    (fun holds _ step room =>
      ⟨holds.1.step (ShapeStep.increment step), holds.2.increment step room⟩)
    nextRecursive

/--
`countedDecRecursive` at the fact `HeapInvariant shapes ∧ CountsAbove floor`: a nonpersistent
single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends a counted
framed simulation of its continuation `next` at the floor `fun y => floor y - 1` to one of
`dec x 1 false false none; next` at `floor`, when `0 < floor x`, keeping the source shapes
(`ShapeStep.decrementNonfinal`). The premises are those of `countedDecRecursive`.
-/
theorem framedDecHeapRecursive
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {shapes : ShapeContext}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom
        (fun source =>
          HeapInvariant shapes source ∧ CountsAbove (fun fvarId => floor fvarId - 1) source)
        next) :
    CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom
      (fun source => HeapInvariant shapes source ∧ CountsAbove floor source)
      (.dec objectId 1 false false none next) :=
  countedDecRecursive (certified := certified) decrementRefinement checkedProgramInput release
    objectLayout namesNodup functionNames positive (fun _ holds => holds.2)
    (fun holds _ step =>
      ⟨holds.1.step (ShapeStep.decrementNonfinal step), holds.2.decrementNonfinal step⟩)
    nextRecursive

end FramedIncHeapRecursive

/--
`countedCheckedDecRecursive` at the fact `HeapInvariant shapes ∧ CountsAbove floor`: a
nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a
counted framed simulation of its continuation `next` at the floor `fun y => floor y - 1` to one of
`dec x 1 true false none; next` at `floor`, when `0 < floor x`, keeping the source shapes
(`ShapeStep.decrementNonfinal`). The premises are those of `countedCheckedDecRecursive`.
-/
theorem framedCheckedDecHeapRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {shapes : ShapeContext}
    (positive : 0 < floor objectId)
    (nextRecursive :
      CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult headroom
        (fun source =>
          HeapInvariant shapes source ∧ CountsAbove (fun fvarId => floor fvarId - 1) source)
        next) :
    CountedFramedLocatedRecursive program (IsScalarRuntimeLayer.extend base) primitives
      ids.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom
      (fun source => HeapInvariant shapes source ∧ CountsAbove floor source)
      (.dec objectId 1 true false none next) :=
  countedCheckedDecRecursive (certified := certified) decrementRefinement checkedProgramInput
    release objectLayout namesNodup functionNames positive (fun _ holds => holds.2)
    (fun holds _ step =>
      ⟨holds.1.step (ShapeStep.decrementNonfinal step), holds.2.decrementNonfinal step⟩)
    nextRecursive

end LocatedEntryRelation

namespace LocatedRoot

/--
**A counted body from the heap boundary at its root.** A counted framed simulation of `code` at
`headroom` and the fact `HeapInvariant shapes ∧ CountsAbove floor` gives every source execution
of `code` from the root an exact generated-body certificate, when the heap boundary
`HeapBoundary ids boundaryReserved shapes headroom world sourceState outerMemory` holds at the
root (its `counts` and `invariant` fields are the entry premises) and `CountsAbove floor` holds at
the root source state (`CountsAbove.zero` for the zero floor). The other premises are those of
the simulation at the located root (`body_of_located`).
-/
theorem body_of_heapBoundary
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds ids : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {rootAllocation blockAllocation : BlockAllocation}
    {reserved boundaryReserved : Block → Prop}
    {rootMemory outerMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {shapes : ShapeContext}
    {floor : FVarId → Nat}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps blockAllocation outerMemory
        sourceJoins sourceState code emitted)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (recursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered continuation continuation entryLocals rootAllocation reserved rootMemory returnType
        sourceJoins sourceResult headroom
        (fun source => HeapInvariant shapes source ∧ CountsAbove floor source) code)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (rootAvoids : rootAllocation.embedding.Avoids reserved)
    (rootBelow : rootMemory.nextBlock.toNat ≤ rootAllocation.targetNext.toNat)
    (localsUnreserved :
      ∀ {identifier block type}, entryLocals identifier = some (block, type) →
        ¬ reserved block)
    (boundary :
      HeapBoundary ids boundaryReserved shapes headroom blockAllocation sourceState outerMemory)
    (above : CountsAbove floor sourceState)
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (rootExtension : rootAllocation.Extends blockAllocation)
    (rootFrame : rootMemory.PreservesReservedBlocks reserved outerMemory)
    (sourceExecution :
      Exec (Runtime.model primitives) sourceJoins sourceState code
        sourceResult) :
    Nonempty
      (BodyCertificate
        (FramedResultRelation reserved rootMemory returnType
          (ResultRelation program runtime primitives projectionIds
            continuation.callContinuation entryLocals rootAllocation))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program runtime) lowered continuation
        entryLocals entryTemps outerMemory sourceJoins sourceState code
        sourceResult emitted) :=
  root.body_of_located joinPoints fun located => recursive reservedValid rootAvoids
    rootBelow localsUnreserved located boundary.counts ⟨boundary.invariant, above⟩ sourceTyped
    rootExtension rootFrame sourceExecution

end LocatedRoot

end CertiLean.CompCert.V318.Concrete.Runtime
