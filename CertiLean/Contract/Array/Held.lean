/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Copy
public import CertiLean.Contract.Array.Replicate
public import CertiLean.Simulation.Concrete.Data.AtBlocks
public import CertiLean.Simulation.Concrete.Heap.Header.Alloc

/-!
# The blocks of the arrays that the runtime makes are ones that a release frees

The release of a counted array reads its block: the header with the size word of `malloc`, the size
and the elements (`ContainerBlock`). The arrays of the contracts have these facts: the empty array
of `lean_mk_empty_array_with_capacity` (`Source.Claim.arrayAllocationMemory`), and the array after
every sequence of the pushes in place of `lean_array_push` (`ArrayPushes`).

* `SpecialHeader.arrayAllocation`: the fresh block of the empty array has the header of an array.
* `ArrayPushes.load_outside`, `ArrayPushes.rangePermission`: pushes keep every load of a block that
  ends at or below byte 8 or lies between byte 16 and byte 24, and every permission; so they keep
  the header of every block, with the capacity word of an array (`ArrayPushes.specialHeader`).
* `ContainerBlock.array`: a block with the header, the fields and the slots of an array, whose
  slots hold the C values of the elements, is what the release of the array reads.

Every result holds for every memory, capacity and list of elements.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots arrayAllocationBytes
  arrayAllocationMemory arrayAllocationMemory_exists)

/-- The fresh block of `arrayAllocationMemory`, the model of `lean_mk_empty_array_with_capacity`,
has the header of an array that the release of an array reads and frees: the tag 246, the size word
that `malloc` stored at byte `-8` (the five stores write at byte 0 or above), the freeable range
`[-8, arrayAllocationBytes)` that `malloc` allocated, and the capacity word at byte 16, from which
the C computes the same size. -/
theorem SpecialHeader.arrayAllocation {memory finalMemory : Memory.State} {capacity : Nat}
    (fits : arrayDataOffset + 8 * capacity < UInt64.size)
    (allocated : arrayAllocationMemory memory capacity = some finalMemory) :
    SpecialHeader .array finalMemory memory.nextBlock := by
  obtain ⟨_, equation, ⟨⟨_, headed⟩, -, capacityRead, -⟩, -, -, valid⟩ :=
    arrayAllocationMemory_exists memory fits
  cases allocated.symm.trans equation
  simp only [arrayAllocationMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨_, mallocEquation, _, countedStore, _, headedStore, _, sizedStore, capacityStore⟩ :=
    allocated
  have word : finalMemory.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt (arrayAllocationBytes capacity))) := by
    rw [Memory.State.load_store_other_same_block capacityStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block sizedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block headedStore (by simp [Memory.chunkSize]),
      Memory.State.load_store_other_same_block countedStore (by simp [Memory.chunkSize])]
    exact Memory.State.load_malloc mallocEquation
  refine ⟨(HeaderTagRelation.ofHeaderWord valid (by decide) headed
      (extractBitfield_setHeaderTagOther _ _ _ (by decide))).tagRead, ⟨_, word, ?_⟩,
    UInt64.ofNat capacity, capacityRead, word.trans ?_⟩
  · rw [Offset.intOfNat_toNat_ofInt (by unfold arrayAllocationBytes; omega)
        (by simp only [arrayAllocationBytes]; simp [UInt64.size] at fits; omega),
      Memory.State.rangePermission_store capacityStore,
      Memory.State.rangePermission_store sizedStore,
      Memory.State.rangePermission_store headedStore,
      Memory.State.rangePermission_store countedStore,
      Memory.State.rangePermission_store mallocEquation]
    exact memory.allocate_rangePermission (-8) _ .freeable
  · rw [arrayAllocationBytes, ← Int.ofNat_eq_natCast, Offset.ofInt_natCast, UInt64.ofNat_add,
      UInt64.ofNat_mul]
    rfl

/-- **A write into the array at a block keeps the header of the block**, of every kind but that of an
external object, whose class word is where an array has its size: the header word, the capacity word,
the size word of `malloc` and the freeable range. -/
theorem Contract.ArrayHeaderKept.specialHeader {kind : CertiLean.Runtime.SpecialTag} {block : Block}
    {memory later : Memory.State} (kept : ArrayHeaderKept block memory later)
    (other : kind ≠ .external := by nofun) :
    SpecialHeader kind later block ↔ SpecialHeader kind memory block :=
  have bits (position : Int) :
      Memory.dereferenceLocation ProjectionHeaderClight.signedIntType later block
          Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) =
        Memory.dereferenceLocation ProjectionHeaderClight.signedIntType memory block
          Layout.packedHeaderOffset (.bits .i32 .unsigned position 8) := by
    simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
      ProjectionHeaderClight.signedIntType, Memory.bitfieldCarrierChunk]
    rw [kept.load _ (.inl (by decide))]
  SpecialHeader.iff_of_eq (bits 24) (kept.load _ (.inl (by decide)))
    (fun _ => kept.rangePermission ..) (fun _ => kept.load _ (.inr (by decide)))
    (fun _ => bits 16) fun named => absurd named other

namespace Contract.ArrayPushes

variable {array : Value} {values : List Value} {memory finalMemory : Memory.State}

/-- Pushes keep every load of a block that ends at or below byte 8 or lies between byte 16 and byte
24: they write the size at byte 8 and the slots from byte 24 on. -/
theorem load_outside (pushes : ArrayPushes array values memory finalMemory)
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int}
    (outside : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 8 ∨
      16 ≤ offset ∧ offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24) :
    finalMemory.load chunk block offset = memory.load chunk block offset := by
  induction pushes with
  | nil => rfl
  | cons call _ rest =>
      obtain ⟨pushed, _, _, _, -, -, -, -, -, stores, -⟩ := call
      obtain ⟨_, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
      rw [rest]
      by_cases same : block = pushed
      · subst same
        rw [Memory.State.load_store_other_same_block finalStore (outside.symm.imp_left And.left),
          Memory.State.load_store_other_same_block filledStore
            (.inr (by simp only [arrayDataOffset]; omega))]
      · rw [← (Memory.State.store_agreesAt_of_ne same finalStore).load,
          ← (Memory.State.store_agreesAt_of_ne same filledStore).load]

/-- Pushes keep every range of permissions. -/
theorem rangePermission (pushes : ArrayPushes array values memory finalMemory)
    (kind : Memory.PermissionKind) (block : Block) (low high : Int)
    (permission : Memory.Permission) :
    finalMemory.rangePermission kind block low high permission =
      memory.rangePermission kind block low high permission := by
  induction pushes with
  | nil => rfl
  | cons call _ rest =>
      obtain ⟨_, _, _, _, -, -, -, -, -, stores, -⟩ := call
      obtain ⟨_, filledStore, finalStore⟩ := Option.bind_eq_some_iff.mp stores
      rw [rest, Memory.State.rangePermission_store finalStore,
        Memory.State.rangePermission_store filledStore]

/-- **Pushes keep the header of every block**, of every kind but that of an external object
(`ArrayHeaderKept.specialHeader`). -/
theorem specialHeader (pushes : ArrayPushes array values memory finalMemory)
    {kind : CertiLean.Runtime.SpecialTag} {block : Block} (other : kind ≠ .external := by nofun) :
    SpecialHeader kind finalMemory block ↔ SpecialHeader kind memory block :=
  ArrayHeaderKept.specialHeader
    ⟨fun _ _ => pushes.load_outside, fun _ => pushes.rangePermission _ _⟩ other

end Contract.ArrayPushes

/-- **A block with the header, the fields and the slots of an array is what the release of the array
reads**, when its slots hold the C values of the elements at the world. -/
theorem ContainerBlock.array {allocation : BlockAllocation} {memory : Memory.State} {block : Block}
    {size capacity : Nat} {elements : List SourceValue} {values : List Value}
    (header : SpecialHeader .array memory block) (fields : ArrayFields memory block size capacity)
    (slots : ArraySlots memory block values) (length : values.length = elements.length)
    (related : ∀ i (he : i < elements.length) (hv : i < values.length),
      allocation.ValueRelation elements[i] values[i]) :
    ContainerBlock allocation (.array size capacity elements) memory block := by
  refine ⟨header, fields.2.1, fun index value found => ?_⟩
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨values[index]'(length ▸ inside), related index inside _, ?_⟩
  rw [← slots index (length ▸ inside)]
  exact congrArg (memory.load .int64 block)
    (by simp only [arrayDataOffset, Int.ofNat_eq_natCast]; omega)

end CertiLean.CompCert.V318.Concrete.Runtime
