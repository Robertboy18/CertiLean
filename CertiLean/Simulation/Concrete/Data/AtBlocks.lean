/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseKinds
import CertiLean.Simulation.Concrete.Data.Release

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
* `ContainersHeld`: the instance for the objects that hold children outside a constructor and a
  closure. The block of every single-threaded array, thunk and reference has the header that
  `lean_del_core` reads (`SpecialHeader`) and the words of its children (`ContainerBlock`). An
  object with another count is left out: no release frees it, and a persistent object need not have
  the size word that `malloc` stores.
* `ReleaseKindsAt`: the release of a worklist meets only objects that the loop frees. With its
  switch `containers` it may also meet counted arrays, thunks and references, and those of the heap
  are at their blocks; without it this is `Runtime.ReleaseKinds`, and says nothing of the memory.

All results hold for every heap, world and memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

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

/-- The facts survive the free of a range of a block that holds no object of the heap. -/
theorem keepsFree (transport : BlockLocal held) : KeepsFree (AtBlocks held) :=
  fun _ avoids freed holds => holds.ofAgreesAt transport rfl fun _ _ found =>
    Memory.State.free_agreesAt_of_ne (avoids found) freed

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
* A reference: its header and its value at byte 8 (`m_value`).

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
  | .ref value => SpecialHeader .ref memory block ∧ WordHeld allocation memory block 0 value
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
      exact .inr ⟨.ref, [(0, some value)], rfl, held.1, by simpa [NullableHeld] using held.2,
        .refl _⟩
  | _ => cases found

end Blocks

/-- `HeldContainer allocation object memory block`: when `object` is single-threaded, `block` holds
what the release of an array, a thunk or a reference reads (`ContainerBlock`). -/
def HeldContainer (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) : Prop :=
  (∃ count, object.header.references = .singleThreaded count) →
    ContainerBlock allocation object.payload memory block

/-- The facts about the block of a container are facts about the block: a count that stays
single-threaded was single-threaded. -/
theorem HeldContainer.blockFact : BlockFact HeldContainer where
  transport := fun _ _ _ _ _ _ extension agreement held single =>
    (held single).of_load extension
      (fun _ header => (SpecialHeader.iff_of_agreesAt agreement).mpr header)
      fun _ => (agreement.load _ _).symm
  storeCount stored held single :=
    (held single).of_load (BlockAllocation.Extends.refl _)
      (fun _ header => (SpecialHeader.iff_of_storeCount stored).mpr header)
      fun index => Memory.State.load_store_other_same_block stored
        (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))
  references := by
    intro _ object _ _ references change held ⟨count, single⟩
    refine held ?_
    replace single : references = .singleThreaded count := single
    subst single
    cases counted : object.header.references with
    | singleThreaded current => exact ⟨current, rfl⟩
    | uncounted | stuck =>
        rw [counted] at change
        rcases change with change | ⟨_, change⟩ <;> cases change
    | multiThreaded current =>
        rw [counted] at change
        rcases change with change | ⟨added, change⟩
        · match current, change with
          | 0, change | 1, change | _ + 2, change => cases change
        · simp only [CertiLean.Runtime.RefCount.increment] at change
          split at change <;> cases change

/-- **The blocks of the counted arrays, thunks and references of a heap**: every single-threaded
one has at its block what its release reads (`ContainerBlock`). Every other object is free. -/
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

/-- An object that is an array, a thunk or a reference only when no release frees it asks nothing
of its block: the released kinds without the containers have no block to describe. -/
theorem _root_.CertiLean.Runtime.HeapObject.Released.heldContainer {closures bigs scalars : Bool}
    {allocation : BlockAllocation} {object : CertiLean.Runtime.HeapObject} {memory : Memory.State}
    {block : Block} (released : object.Released closures bigs scalars) :
    HeldContainer allocation object memory block := by
  rintro ⟨count, single⟩
  refine HeldContainer.of_elements_none ?_ ⟨count, single⟩
  rcases released with uncounted | stuck | ⟨_, _, cascades⟩
  · rw [single] at uncounted
    cases uncounted
  · rw [single] at stuck
    cases stuck
  · rcases cascades with ⟨_, _, _, payload⟩ | ⟨_, _, _, _, payload, _⟩ | ⟨_, _, payload⟩ |
      ⟨_, _, ⟨_, _, _, _, _, payload⟩ | ⟨_, _, _, _, _, payload⟩⟩ | ⟨_, ⟨⟩, _⟩ <;>
    · rw [payload]
      rfl

/-- `ReleaseKindsAt allocation source memory worklist closures bigs scalars containers`: the release
of `worklist` from `source` meets only objects of the kinds that the loop of `lean_dec_ref_cold`
frees, at the world `allocation` and in `memory`. At `containers = false` this is `ReleaseKinds` at
the other flags, which excludes every counted array, thunk and reference and says nothing of the
memory. At `containers = true` the release may also meet these, and the counted ones of the heap are
at their blocks (`ContainersHeld`). -/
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
