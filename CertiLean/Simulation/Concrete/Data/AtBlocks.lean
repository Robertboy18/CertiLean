/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseKinds
public import CertiLean.Simulation.Concrete.Data.Release

/-!
# Facts about the blocks of the heap objects

The release of an object by `lean_del_core` reads its block: the header, the size words and the
words of its children. The state relation gives these facts for a constructor; for an object of
another kind they are a premise. This file states such a premise for the whole heap and proves
its laws once:

* `AtBlocks held allocation source memory`: `held` relates every object of the heap of `source`
  to its block in `memory`.
* `BlockLocal held`: `held` reads only the contents and the permissions of the block, and a later
  world keeps it. Then `AtBlocks held` survives every step that keeps the blocks of the other
  objects: `AtBlocks.ofAgreesAt`, `.jump`, `.allocate`, `.replace`, `.eraseObject`,
  `.keepsRelease`, `.keepsErase`, `.keepsFree`, `.keepsPreserveTarget`, `.keepsReplaceStore`.
* `BlockFact held`: in addition the write of a count word and the change of a count keep `held`.
  Then `AtBlocks held` survives the count steps too: `AtBlocks.keepsDecrement`,
  `.keepsIncrementZero`.
* `mallocFree_isSome_iff`: `free` takes a block when its size word names freeable bytes. A store at
  byte 0 or above keeps this (`mallocFree_isSome_store`), and the block of a constructor or a closure
  that is not persistent has it (`ConstructorStorage.mallocFree_isSome`).
* `ContainersHeld`: the instance for the objects that hold children outside a constructor and a
  closure. The block of every counted array, thunk and reference (`RefCount.count?`: its count is
  single-threaded or thread-shared) has the header that `lean_del_core` reads (`SpecialHeader`) and
  the words of its children (`ContainerBlock`). A persistent or stuck object is left out: no release
  frees it, and a persistent object need not have the size word that `malloc` stores.
* `ReleaseKindsAt`: the release of a worklist frees only objects of the kinds of the loop. With its
  switch `containers` it may also free arrays, thunks and references, and the counted ones of the
  heap are at their blocks; without it this is `Runtime.ReleaseKinds`, and says nothing of the
  memory.

All results hold for every heap, world and memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-! ## The blocks that `free` takes -/

/-- `free` takes the block exactly when the size word at byte `-8`, which `malloc` stores, names a range
of freeable bytes. -/
theorem mallocFree_isSome_iff {memory : Memory.State} {block : Block} :
    (memory.mallocFree block).isSome = true ↔
      ∃ size : UInt64, memory.load .int64 block (-8) = some (.long size) ∧
        memory.rangePermission .current block (-8) (Int.ofNat size.toNat) .freeable = true := by
  constructor
  · intro freed
    obtain ⟨_, freeing⟩ := Option.isSome_iff_exists.mp freed
    obtain ⟨size, word, taken⟩ := Memory.State.mallocFree_eq_some freeing
    refine ⟨size, word, ?_⟩
    unfold Memory.State.free at taken
    split at taken
    · assumption
    · cases taken
  · rintro ⟨size, word, freeable⟩
    rw [Memory.State.mallocFree_eq_free word]
    unfold Memory.State.free
    rw [ite_eq_left freeable]
    rfl

/-- `free` takes a block of `size` freeable bytes with the size word that `malloc` stores for it. -/
theorem mallocFree_isSome_of_size {memory : Memory.State} {block : Block} {size : Int}
    (nonnegative : 0 ≤ size) (word : memory.load .int64 block (-8) = some (.long (Offset.ofInt size)))
    (freeable : memory.rangePermission .current block (-8) size .freeable = true) :
    (memory.mallocFree block).isSome = true :=
  mallocFree_isSome_iff.mpr ⟨_, word, Memory.State.rangePermission_of_subrange _ _ _ _ _ (-8) _ _
    freeable (by omega) (Int.le_refl _)
    (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)
    (by simp only [Offset.ofInt, UInt64.toNat_ofNat', Int.ofNat_eq_natCast]; omega)⟩

/-- A change that keeps the size word and the permissions of a block keeps whether `free` takes it. -/
theorem mallocFree_isSome_congr {memory later : Memory.State} {block : Block}
    (word : later.load .int64 block (-8) = memory.load .int64 block (-8))
    (freeable : ∀ high : Int, later.rangePermission .current block (-8) high .freeable =
      memory.rangePermission .current block (-8) high .freeable) :
    (later.mallocFree block).isSome = (memory.mallocFree block).isSome := by
  rw [Bool.eq_iff_iff, mallocFree_isSome_iff, mallocFree_isSome_iff, word]
  simp only [freeable]

/-- `free` takes a block in every memory that agrees at it. -/
theorem mallocFree_isSome_agreesAt {memory later : Memory.State} {block : Block}
    (agreement : memory.AgreesAt later block) :
    (later.mallocFree block).isSome = (memory.mallocFree block).isSome :=
  mallocFree_isSome_congr (agreement.load _ _).symm fun _ => (agreement.rangePermission _ _ _ _).symm

/-- A store at byte 0 or above of a block keeps whether `free` takes it. -/
theorem mallocFree_isSome_store {memory later : Memory.State} {block : Block}
    {chunk : Clight.MemoryChunk} {offset : Int} {word : Value}
    (stored : memory.store chunk block offset word = some later) (above : 0 ≤ offset) :
    (later.mallocFree block).isSome = (memory.mallocFree block).isSome :=
  mallocFree_isSome_congr
    (Memory.State.load_store_other_same_block stored
      (.inr (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)))
    fun _ => Memory.State.rangePermission_store stored ..

/-- `free` takes the block of a constructor that is not persistent. For a closure with `n` fixed
arguments this is a constructor with `n + 2` fields (`ClosureStorage`). -/
theorem ConstructorStorage.mallocFree_isSome {references : CertiLean.Runtime.RefCount}
    {objectFields usizeFields scalarBytes : Nat} {memory : Memory.State} {block : Block}
    (storage : ConstructorStorage references objectFields usizeFields scalarBytes memory block)
    (counted : references ≠ .uncounted) : (memory.mallocFree block).isSome = true := by
  cases storage with
  | heap freeable sizeWord =>
      have large := Int.le_trans
        (eight_le_constructorAllocationBytes objectFields usizeFields scalarBytes)
        (constructorAllocationBytes_le_blockBytes objectFields usizeFields scalarBytes)
      exact mallocFree_isSome_of_size (by omega) sizeWord freeable
  | persistent uncounted => exact absurd uncounted counted

/-! ## A fact about every object -/

/-- `AtBlocks held allocation source memory`: `held` relates every object of the heap of `source`
to its block in `memory`, at the world `allocation`. -/
def AtBlocks
    (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (allocation : BlockAllocation) (source : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  ∀ address object, source.heap address = some object →
    held allocation object memory (allocation.embedding address)

/-- `BlockLocal held`: the relation `held` between a heap object and its block depends on the
contents and the permissions of that block only, and survives in a later world. -/
def BlockLocal
    (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) : Prop :=
  ∀ ⦃allocation later : BlockAllocation⦄ ⦃object : CertiLean.Runtime.HeapObject⦄
    ⦃memory laterMemory : Memory.State⦄ ⦃block : Block⦄, allocation.Extends later →
      memory.AgreesAt laterMemory block → held allocation object memory block →
        held later object laterMemory block

/-- `BlockFact held`: the relation `held` between a heap object and its block is `BlockLocal`
(`transport`), it survives a store of the 32-bit count word at byte 0 (`storeCount`), and it
survives a non-final decrement and an increment of the count of the object (`references`). -/
structure BlockFact
    (held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) :
    Prop where
  transport : BlockLocal held
  storeCount : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
    {memory stored : Memory.State} {block : Block} {word : Value},
      memory.store .int32 block 0 word = some stored → held allocation object memory block →
        held allocation object stored block
  references : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
    {memory : Memory.State} {block : Block} {references : CertiLean.Runtime.RefCount},
      (object.header.references.decrementNonfinal = some references ∨
        ∃ count, references = object.header.references.increment count) →
      held allocation object memory block →
        held allocation (object.withReferences references) memory block

namespace AtBlocks

variable
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation laterAllocation : BlockAllocation} {source later : CertiLean.Runtime.State}
  {memory laterMemory : Memory.State} {address : SourceAddress}
  {object replacement : CertiLean.Runtime.HeapObject}

/-- The facts survive a step to a memory that agrees at the block of every heap object, at the same
world and heap. -/
theorem ofAgreesAt (transport : BlockLocal held) (holds : AtBlocks held allocation source memory)
    (heap_eq : later.heap = source.heap)
    (agrees : ∀ address object, source.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address)) :
    AtBlocks held allocation later laterMemory := by
  intro address object lookup
  rw [heap_eq] at lookup
  exact transport (BlockAllocation.Extends.refl _) (agrees address object lookup)
    (holds address object lookup)

/-- The facts of a heap related to `memory` survive a step that keeps the heap, to a later world
and a memory that agrees at the block of every heap object. -/
theorem jump (transport : BlockLocal held) (holds : AtBlocks held allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (heap_eq : later.heap = source.heap) (extension : allocation.Extends laterAllocation)
    (agrees : ∀ address object, source.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address)) :
    AtBlocks held laterAllocation later laterMemory := by
  intro address object lookup
  rw [heap_eq] at lookup
  rw [extension.toBlock_eq (relation.heapAddressBelow lookup)]
  exact transport extension (agrees address object lookup) (holds address object lookup)

/-- The facts of a heap related to `memory` survive the allocation of an object that has the fact at
its new block, at every later world and every memory that agrees at the block of every older
object. -/
theorem allocate (transport : BlockLocal held) (holds : AtBlocks held allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (heap_eq : later.heap = source.heap.insert source.next object)
    (extension : allocation.Extends laterAllocation)
    (agrees : ∀ address object, source.heap address = some object →
      memory.AgreesAt laterMemory (allocation.embedding address))
    (fresh : held laterAllocation object laterMemory (laterAllocation.embedding source.next)) :
    AtBlocks held laterAllocation later laterMemory := by
  intro address candidate found
  rw [heap_eq] at found
  by_cases new : address = source.next
  · subst new
    rw [CertiLean.Runtime.Heap.insert_self] at found
    exact Option.some.inj found ▸ fresh
  · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ new] at found
    exact holds.jump transport relation rfl extension agrees address candidate found

/-- The facts survive the replacement of the object at `address`, in every memory that agrees off
its block, when the replacement has the fact at that block. -/
theorem replace (transport : BlockLocal held) (holds : AtBlocks held allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (agree : ∀ block, block ≠ allocation.embedding address → memory.AgreesAt laterMemory block)
    (replaced : held allocation replacement laterMemory (allocation.embedding address)) :
    AtBlocks held allocation (source.replaceObject address replacement) laterMemory := by
  intro candidate candidateObject found
  by_cases same : candidate = address
  · subst same
    simp only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert,
      ↓reduceIte, Option.some.injEq] at found
    exact found ▸ replaced
  · have old : source.heap candidate = some candidateObject := by
      simpa only [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same,
        ↓reduceIte] using found
    exact transport (BlockAllocation.Extends.refl _)
      (agree _ fun equal => same (allocation.embedding.injective_below
        (relation.heapAddressBelow old) (relation.heapAddressBelow lookup) equal))
      (holds candidate candidateObject old)

/-- The facts survive the erasure of the object at `address`, in every memory that agrees off its
block. -/
theorem eraseObject (transport : BlockLocal held)
    (holds : AtBlocks held allocation source memory)
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (lookup : source.heap address = some object)
    (agree : ∀ block, block ≠ allocation.embedding address → memory.AgreesAt laterMemory block) :
    AtBlocks held allocation (source.eraseObject address) laterMemory := by
  intro candidate candidateObject found
  obtain ⟨different, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some found
  exact transport (BlockAllocation.Extends.refl _)
    (agree _ fun equal => different (allocation.embedding.injective_below
      (relation.heapAddressBelow old) (relation.heapAddressBelow lookup) equal))
    (holds candidate candidateObject old)

/-- The facts survive a non-final decrement with its count write. -/
theorem keepsDecrement (fact : BlockFact held) : KeepsDecrement (AtBlocks held) := by
  intro _ _ _ _ _ _ _ _ _ _ relation step effect holds
  cases step with
  | heap lookup decrement =>
      obtain ⟨_, _, _, _, stored⟩ := effect
      exact holds.replace fact.transport relation lookup
        (fun _ different => Memory.State.store_agreesAt_of_ne different stored)
        (fact.storeCount stored (fact.references (.inl decrement) (holds _ _ lookup)))

/-- The facts survive an increment with its count write. -/
theorem keepsIncrementZero (fact : BlockFact held) : KeepsIncrementZero (AtBlocks held) := by
  intro _ _ _ _ _ _ _ _ n _ relation _ step effect holds
  cases step with
  | taggedChecked =>
      have same : _ = _ := effect
      subst same
      exact holds
  | heap lookup =>
      simp only [IncrementTarget] at effect
      have changed := fact.references (.inr ⟨n.toNat, rfl⟩) (holds _ _ lookup)
      obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := effect
      · exact holds.replace fact.transport relation lookup
          (fun _ different => Memory.State.store_agreesAt_of_ne different stored)
          (fact.storeCount stored changed)
      · exact holds.replace fact.transport relation lookup
          (fun _ _ => Memory.State.AgreesAt.refl _ _) changed

/-- The facts survive the erasure of an object with a free of its block. -/
theorem keepsRelease (transport : BlockLocal held) : KeepsRelease (AtBlocks held) :=
  fun relation lookup freed holds => holds.eraseObject transport relation lookup
    fun _ different => Memory.State.free_agreesAt_of_ne different freed

/-- The facts survive the erasure of an object with no write. -/
theorem keepsErase (transport : BlockLocal held) : KeepsErase (AtBlocks held) :=
  fun relation lookup holds => holds.eraseObject transport relation lookup
    fun _ _ => Memory.State.AgreesAt.refl _ _

/-- The facts survive target activity that keeps every existing block, at a later world. -/
theorem keepsPreserveTarget (transport : BlockLocal held) : KeepsPreserveTarget (AtBlocks held) :=
  fun relation extension preserved holds => holds.jump transport relation rfl extension
    fun _ _ found => preserved.agrees _ (relation.heapBlockValid found)

/-- The facts survive the replacement of an object by a constructor object with a store at byte 4
or above into its block, when every constructor object has the fact at every block. -/
theorem keepsReplaceStore (transport : BlockLocal held)
    (constructors : ∀ {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject}
      {memory : Memory.State} {block : Block} {objectFields : List SourceValue}
      {usizeFields : List UInt64} {scalarBytes : List UInt8},
        object.payload = .constructor objectFields usizeFields scalarBytes →
          held allocation object memory block) :
    KeepsReplaceStore (AtBlocks held) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ relation lookup _ constructor _ stored holds
  obtain ⟨_, _, _, payload⟩ := constructor
  exact holds.replace transport relation lookup
    (fun _ different => Memory.State.store_agreesAt_of_ne different stored) (constructors payload)

end AtBlocks

/-! ## Arrays, thunks and references -/

/-- `WordHeld allocation memory block index value`: the 8-byte word at byte `8 + 8 * index` of
`block`, the word `index` after the object header, is the C word of `value` at the world
`allocation`. -/
def WordHeld (allocation : BlockAllocation) (memory : Memory.State) (block : Block) (index : Nat)
    (value : SourceValue) : Prop :=
  ∃ word, allocation.ValueRelation value word ∧
    memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some word

/-- `NullableHeld allocation memory block index value?`: the word `index` after the header is the C
word of the value, or the null pointer when there is none. -/
def NullableHeld (allocation : BlockAllocation) (memory : Memory.State) (block : Block)
    (index : Nat) : Option SourceValue → Prop
  | none => memory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long 0)
  | some value => WordHeld allocation memory block index value

/-- `ContainerBlock allocation payload memory block`: what `lean_del_core` of Lean 4.37
`object.cpp` reads in the block of an array, a thunk or a reference, at the world `allocation`.

* An array: its header (`SpecialHeader`: the tag and the size word of `malloc`), its size at byte
  8 (`m_size`) and its elements from byte 24 on (`m_data`).
* A thunk: its header, its value at byte 8 (`m_value`) and its closure at byte 16 (`m_closure`),
  each null when the thunk has none.
* A reference: its header and its value at byte 8 (`m_value`), null when it has none.

It asks nothing of an object of another kind. -/
def ContainerBlock (allocation : BlockAllocation) (payload : CertiLean.Runtime.Payload)
    (memory : Memory.State) (block : Block) : Prop :=
  match payload with
  | .array size _ elements =>
      SpecialHeader .array memory block ∧
        memory.load .int64 block 8 = some (.long (UInt64.ofNat size)) ∧
          ∀ index value, elements[index]? = some value →
            WordHeld allocation memory block (2 + index) value
  | .thunk value closure =>
      SpecialHeader .thunk memory block ∧ NullableHeld allocation memory block 0 value ∧
        NullableHeld allocation memory block 1 closure
  | .ref value => SpecialHeader .ref memory block ∧ NullableHeld allocation memory block 0 value
  | _ => True

section Blocks

variable {allocation laterAllocation : BlockAllocation} {memory laterMemory : Memory.State}
  {block : Block} {index : Nat}

/-- A word survives a change that keeps the words of the block after its header, at a later
world. -/
theorem WordHeld.of_load {value : SourceValue}
    (extension : allocation.Extends laterAllocation)
    (loads : ∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
      memory.load .int64 block (Int.ofNat (8 + 8 * index)))
    (held : WordHeld allocation memory block index value) :
    WordHeld laterAllocation laterMemory block index value := by
  obtain ⟨word, related, load⟩ := held
  exact ⟨word, BlockAllocation.ValueRelation.transport extension related,
    (loads index).trans load⟩

/-- A word that may be null survives a change that keeps the words of the block after its header,
at a later world. -/
theorem NullableHeld.of_load {value : Option SourceValue}
    (extension : allocation.Extends laterAllocation)
    (loads : ∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
      memory.load .int64 block (Int.ofNat (8 + 8 * index)))
    (held : NullableHeld allocation memory block index value) :
    NullableHeld laterAllocation laterMemory block index value := by
  cases value with
  | none => exact (loads index).trans held
  | some value => exact WordHeld.of_load extension loads held

/-- The block of a container keeps its facts when the headers and the words after the header are
kept, at a later world. -/
theorem ContainerBlock.of_load {payload : CertiLean.Runtime.Payload}
    (extension : allocation.Extends laterAllocation)
    (headers : ∀ kind, SpecialHeader kind memory block → SpecialHeader kind laterMemory block)
    (loads : ∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
      memory.load .int64 block (Int.ofNat (8 + 8 * index)))
    (held : ContainerBlock allocation payload memory block) :
    ContainerBlock laterAllocation payload laterMemory block := by
  cases payload with
  | array =>
      exact ⟨headers _ held.1, (loads 0).trans held.2.1, fun index value found =>
        (held.2.2 index value found).of_load extension loads⟩
  | thunk =>
      exact ⟨headers _ held.1, held.2.1.of_load extension loads, held.2.2.of_load extension loads⟩
  | ref => exact ⟨headers _ held.1, held.2.of_load extension loads⟩
  | _ => trivial

/-- The block of a container is that of an array, or that of a thunk or a reference: the header of
its kind and the words that the C drops (`RefCountRuntimeLayer.nullableWords`), each holding a child
or null (`NullableHeld`). The children of the words, in the order of the C, are a permutation of the
children of the payload: the C drops the closure of a thunk before its value. -/
theorem ContainerBlock.array_or_words {payload : CertiLean.Runtime.Payload}
    {children : List SourceValue} (found : payload.elements? true true = some children)
    (held : ContainerBlock allocation payload memory block) :
    (∃ size capacity, payload = .array size capacity children) ∨
      ∃ (kind : CertiLean.Runtime.SpecialTag) (cells : List (Nat × Option SourceValue)),
        RefCountRuntimeLayer.nullableWords kind = some (cells.map Prod.fst) ∧
          SpecialHeader kind memory block ∧
          (∀ cell ∈ cells, NullableHeld allocation memory block cell.1 cell.2) ∧
          children.Perm (cells.filterMap Prod.snd) := by
  cases payload with
  | array size capacity elements =>
      cases found
      exact .inl ⟨size, capacity, rfl⟩
  | thunk value closure =>
      cases found
      obtain ⟨header, valueHeld, closureHeld⟩ := held
      refine .inr ⟨.thunk, [(1, closure), (0, value)], rfl, header, by
        simp [valueHeld, closureHeld], ?_⟩
      cases value <;> cases closure <;>
        first | exact .refl _ | exact List.perm_append_comm (l₁ := [_]) (l₂ := [_])
  | ref value =>
      cases found
      exact .inr ⟨.ref, [(0, value)], rfl, held.1, by simpa using held.2,
        by cases value <;> exact .refl _⟩
  | _ => cases found

end Blocks

/-- A property `kept` of the block of a payload, asked of the objects whose count meets `asked`, is a fact about the
block when it survives at a later world every memory that keeps the headers of the block, the words after the header,
the right to write them and that `free` takes the block, and when a count that meets `asked` after a decrement or an
increment met it before. -/
theorem BlockFact.of_asked {asked : CertiLean.Runtime.RefCount → Prop}
    {kept : BlockAllocation → CertiLean.Runtime.Payload → Memory.State → Block → Prop}
    (before : ∀ {references next : CertiLean.Runtime.RefCount},
      (references.decrementNonfinal = some next ∨ ∃ count, next = references.increment count) →
        asked next → asked references)
    (survives : ∀ {allocation laterAllocation : BlockAllocation} {payload : CertiLean.Runtime.Payload}
      {memory laterMemory : Memory.State} {block : Block}, allocation.Extends laterAllocation →
      (∀ kind, SpecialHeader kind memory block → SpecialHeader kind laterMemory block) →
      (∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
        memory.load .int64 block (Int.ofNat (8 + 8 * index))) →
      (∀ offset : Int, laterMemory.validAccess .int64 block offset .writable =
        memory.validAccess .int64 block offset .writable) →
      (laterMemory.mallocFree block).isSome = (memory.mallocFree block).isSome →
      kept allocation payload memory block → kept laterAllocation payload laterMemory block) :
    BlockFact fun allocation object memory block =>
      asked object.header.references → kept allocation object.payload memory block where
  transport := fun _ _ _ _ _ _ extension agreement held counted =>
    survives extension (fun _ header => (SpecialHeader.iff_of_agreesAt agreement).mpr header)
      (fun _ => (agreement.load _ _).symm) (fun _ => (agreement.validAccess _ _ _).symm)
      (mallocFree_isSome_agreesAt agreement) (held counted)
  storeCount stored held counted :=
    survives (BlockAllocation.Extends.refl _)
      (fun _ header => (SpecialHeader.iff_of_storeCount stored).mpr header)
      (fun index => Memory.State.load_store_other_same_block stored
        (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)))
      (fun _ => Memory.State.validAccess_store stored _ _ _ _)
      (mallocFree_isSome_store stored (Int.le_refl _)) (held counted)
  references change held counted := held (before change counted)

/-- A property `kept` of the block of a payload, asked of the objects that are counted (`RefCount.count?`), is a fact
about the block when it survives at a later world every memory that keeps the headers of the block, the words after the
header and the right to write them. An object that is counted after a decrement or an increment was counted before it. -/
theorem BlockFact.of_counted
    {kept : BlockAllocation → CertiLean.Runtime.Payload → Memory.State → Block → Prop}
    (survives : ∀ {allocation laterAllocation : BlockAllocation} {payload : CertiLean.Runtime.Payload}
      {memory laterMemory : Memory.State} {block : Block}, allocation.Extends laterAllocation →
      (∀ kind, SpecialHeader kind memory block → SpecialHeader kind laterMemory block) →
      (∀ index : Nat, laterMemory.load .int64 block (Int.ofNat (8 + 8 * index)) =
        memory.load .int64 block (Int.ofNat (8 + 8 * index))) →
      (∀ offset : Int, laterMemory.validAccess .int64 block offset .writable =
        memory.validAccess .int64 block offset .writable) →
      kept allocation payload memory block → kept laterAllocation payload laterMemory block) :
    BlockFact fun allocation object memory block =>
      (∃ count, object.header.references.count? = some count) →
        kept allocation object.payload memory block :=
  .of_asked (asked := fun references => ∃ count, references.count? = some count)
    (by
      rintro _ _ (decrement | ⟨_, rfl⟩) ⟨_, counted⟩
      · exact ⟨_, CertiLean.Runtime.RefCount.count?_of_decrementNonfinal _ _ _ decrement counted⟩
      · exact (CertiLean.Runtime.RefCount.count?_of_increment counted).imp fun _ found => found.1)
    fun extension headers loads access _ => survives extension headers loads access

/-- `HeldContainer allocation object memory block`: when `object` is counted (`RefCount.count?`),
`block` holds what the release of an array, a thunk or a reference reads (`ContainerBlock`). -/
def HeldContainer (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) : Prop :=
  (∃ count, object.header.references.count? = some count) →
    ContainerBlock allocation object.payload memory block

/-- The facts about the block of a container are facts about the block. -/
theorem HeldContainer.blockFact : BlockFact HeldContainer :=
  .of_counted fun extension headers loads _ => ContainerBlock.of_load extension headers loads

/-- **The blocks of the counted arrays, thunks and references of a heap**: every one whose count is
single-threaded or thread-shared has at its block what its release reads (`ContainerBlock`). Every
other object is free. -/
abbrev ContainersHeld : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  AtBlocks HeldContainer

/-- An object that is no array, thunk or reference (`Payload.elements?`) asks nothing of its
block. -/
theorem HeldContainer.of_elements_none {allocation : BlockAllocation}
    {object : CertiLean.Runtime.HeapObject} {memory : Memory.State} {block : Block}
    (none : object.payload.elements? true true = none) :
    HeldContainer allocation object memory block := by
  intro _
  unfold ContainerBlock
  split <;> first | trivial | (rename_i same; rw [same] at none; cases none)

/-- An object that is an array, a thunk or a reference only when no release changes its count asks
nothing of its block: the released kinds without the containers have no block to describe. -/
theorem _root_.CertiLean.Runtime.HeapObject.Released.heldContainer {closures bigs scalars : Bool}
    {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject} {memory : Memory.State}
    {block : Block} (released : object.Released closures bigs scalars) :
    HeldContainer allocation object memory block := by
  rintro ⟨count, counted⟩
  cases found : object.payload.elements? true true with
  | none => exact HeldContainer.of_elements_none found ⟨count, counted⟩
  | some elements =>
      rcases released count elements counted (CertiLean.Runtime.Payload.elements?_spec found).1 with
        ⟨_, _, _, payload⟩ | ⟨_, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
        ⟨_, _, ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, payload, _⟩⟩ |
        ⟨_, ⟨⟩, _⟩ <;>
      · rw [payload] at found
        cases found

/-- `ReleaseKindsAt allocation source memory worklist closures bigs scalars containers`: the release
of `worklist` from `source` frees only objects of the kinds that the loop of `lean_dec_ref_cold`
frees, at the world `allocation` and in `memory`. At `containers = false` this is `ReleaseKinds` at
the other flags, which excludes every counted array, thunk and reference that the worklist owns and
says nothing of the memory. At `containers = true` the release may also free these, and the counted
ones of the heap are at their blocks (`ContainersHeld`). -/
def ReleaseKindsAt (allocation : BlockAllocation) (source : CertiLean.Runtime.State)
    (memory : Memory.State) (worklist : List SourceValue)
    (closures bigs scalars containers : Bool := false) : Prop :=
  match containers with
  | false => CertiLean.Runtime.ReleaseKinds source worklist closures bigs scalars
  | true => CertiLean.Runtime.ReleaseKinds source worklist closures bigs scalars true true ∧
      ContainersHeld allocation source memory

/-- `ReleaseKindsAt` at every value of `containers`: the kinds, with arrays, thunks and references
at the switch, and the blocks of these when it holds. -/
theorem ReleaseKindsAt.kinds {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory : Memory.State} {worklist : List SourceValue} {closures bigs scalars containers : Bool}
    (released :
      ReleaseKindsAt allocation source memory worklist closures bigs scalars containers) :
    CertiLean.Runtime.ReleaseKinds source worklist closures bigs scalars containers containers ∧
      ((containers || containers) = true → ContainersHeld allocation source memory) := by
  cases containers with
  | false => exact ⟨released, nofun⟩
  | true => exact ⟨released.1, fun _ => released.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
