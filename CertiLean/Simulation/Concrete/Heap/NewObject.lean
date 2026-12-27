/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ReleaseKnown
public import CertiLean.Simulation.Concrete.Heap.Counted.Set
public import CertiLean.Simulation.Concrete.Jump.Frontier

/-!
# The laws of a tie at a new object of the heap

A tie is a predicate of the world, the source state and the memory that the simulation of a counted
body carries from node to node. This file states the laws of a tie at the steps that bring an object
to an address of the heap.

* `KeepsInsert fresh good`: at one memory, `good` survives a new object at any address of the heap,
  when `fresh` holds of the object at its block. Two laws of a step follow from it.
* `KeepsAllocation fresh good`: `good` survives the allocation of an object of any kind, when
  `fresh` holds of the new object at its block (`KeepsInsert.keepsAllocation`).
* `CountsReady.keepsInsert`, `CountsReady.keepsAllocation`: the counts have both laws, at the
  condition `CountsReady.Fresh`.
* `KeepsReplacement fresh good`: `good` survives the replacement of an object by one of any kind,
  with writes into its block, when `fresh` holds of the new object there
  (`KeepsInsert.keepsReplacement`).
* `KeepsJumpUp.keepsPreserveTarget`, `.keepsFree`, `.keepsLetAssign`: the law of a jump gives those
  of target activity, of the free of a dead block and of a `let` run as a call.

All results hold for every world, memory and tie.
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

/-! ## The laws that follow from the law of a jump -/

section Jump

variable {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A premise that survives a jump survives target activity that preserves every existing block. -/
theorem KeepsJumpUp.keepsPreserveTarget (keeps : KeepsJumpUp premise) :
    KeepsPreserveTarget premise :=
  fun relation extension preserved holds =>
    keeps relation rfl extension preserved.frontierMonotone
      (fun _ _ found => preserved.agrees _ (relation.heapBlockValid found)) holds

/-- A premise that survives a jump survives the free of a range of a block that holds no object of
the heap. -/
theorem KeepsJumpUp.keepsFree (keeps : KeepsJumpUp premise) : KeepsFree premise :=
  fun relation avoids freed holds =>
    keeps relation rfl (BlockAllocation.Extends.refl _)
      (by rw [Memory.State.nextBlock_free freed]; exact Nat.le_refl _)
      (fun _ _ found => Memory.State.free_agreesAt_of_ne (avoids found) freed) holds

/-- A premise that survives a jump survives a `let` run as a call that preserves every existing
block, followed by the assignment of a local block: no heap object has its block there
(`AllocationStateRelation.heapBlock_not_reserved`). -/
theorem KeepsJumpUp.keepsLetAssign (keeps : KeepsJumpUp premise) : KeepsLetAssign premise := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ relation laterRelation heap_eq extension preserved
    lookup assignment holds
  refine keeps relation heap_eq extension ?_ (fun address object found => ?_) holds
  · rw [Memory.nextBlock_assignLocation assignment]
    exact preserved.frontierMonotone
  · refine (preserved.agrees _ (relation.heapBlockValid found)).trans
      (Memory.assignLocation_agreesAt_of_ne (fun equal => ?_) assignment)
    refine laterRelation.heapBlock_not_reserved (address := address) (heap_eq ▸ found) ?_
    rw [extension.toBlock_eq (relation.heapAddressBelow found), equal]
    exact ⟨_, _, lookup⟩

end Jump

/-! ## A new object at an address -/

/-- A lookup in a heap with a new object finds the new object at its address, or an older one. -/
theorem _root_.CertiLean.Runtime.Heap.insert_cases {heap : CertiLean.Runtime.Heap}
    {fresh address : CertiLean.Runtime.Address} {object found : CertiLean.Runtime.HeapObject}
    (lookup : heap.insert fresh object address = some found) :
    address = fresh ∧ found = object ∨ heap address = some found := by
  by_cases here : address = fresh
  · subst here
    rw [CertiLean.Runtime.Heap.insert_self] at lookup
    exact .inl ⟨rfl, (Option.some.inj lookup).symm⟩
  · exact .inr (by rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at lookup)

/-- `KeepsInsert fresh good`: at one world and one memory, the tie `good` survives a new object at
an address of the heap, whether it held one or not, when `fresh` holds of the object at its
block. -/
def KeepsInsert
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄
    ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
    later.heap = state.heap.insert address object →
    fresh allocation object memory (allocation.embedding address) →
    good allocation state memory → good allocation later memory

/-- `KeepsAllocation fresh good`: the tie `good` survives the allocation of an object, from a state
with the allocation state relation to every later world, every later state whose heap is the earlier
one with the new object at the source frontier, and every later memory whose frontier is at least
the earlier one and that agrees with the earlier one at the block of every older object, when
`fresh` holds of the new object at its block. -/
def KeepsAllocation
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
    ⦃memory laterMemory : Memory.State⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
    AllocationStateRelation ids reserved allocation state memory →
    later.heap = state.heap.insert state.next object →
    allocation.Extends laterAllocation →
    memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat →
    (∀ address found, state.heap address = some found →
      memory.AgreesAt laterMemory (allocation.embedding address)) →
    fresh laterAllocation object laterMemory (laterAllocation.embedding state.next) →
    good allocation state memory → good laterAllocation later laterMemory

section Allocation

variable
  {fresh other : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- **The law of an allocation from the law of a jump.** A tie that survives a jump and the
insertion of a new object into the heap, at one world and one memory, survives the allocation. -/
theorem KeepsJumpUp.keepsAllocation (jump : KeepsJumpUp good)
    (insert :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        later.heap = state.heap.insert state.next object →
          fresh allocation object memory (allocation.embedding state.next) →
            good allocation state memory → good allocation later memory) :
    KeepsAllocation fresh good :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh holds =>
    insert heap_eq isFresh (jump relation rfl extension frontier agrees holds)

/-- A tie that survives a jump and a new object at any address survives the allocation. -/
theorem KeepsInsert.keepsAllocation (insert : KeepsInsert fresh good) (jump : KeepsJumpUp good) :
    KeepsAllocation fresh good :=
  jump.keepsAllocation fun _ _ _ _ _ heap_eq => insert heap_eq

/-- The law of an allocation at a stronger condition on the new object. -/
theorem KeepsAllocation.mono (keeps : KeepsAllocation fresh good)
    (weaker : ∀ ⦃allocation object memory block⦄,
      other allocation object memory block → fresh allocation object memory block) :
    KeepsAllocation other good :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh =>
    keeps relation heap_eq extension frontier agrees (weaker isFresh)

/-- Two ties that survive an allocation survive it together, under both conditions. -/
theorem KeepsAllocation.and (keeps : KeepsAllocation fresh good)
    (keepsSecond : KeepsAllocation other second) :
    KeepsAllocation
      (fun allocation object memory block =>
        fresh allocation object memory block ∧ other allocation object memory block)
      fun allocation state memory =>
        good allocation state memory ∧ second allocation state memory :=
  fun _ _ _ _ _ _ _ _ _ relation heap_eq extension frontier agrees isFresh both =>
    ⟨keeps relation heap_eq extension frontier agrees isFresh.1 both.1,
      keepsSecond relation heap_eq extension frontier agrees isFresh.2 both.2⟩

end Allocation

/-- What the counts ask of a new object at its block (`CountsReady`): the count word there encodes
its count, which has room for increments by `headroom`, and can be written if the object is
counted. -/
def CountsReady.Fresh (headroom : Nat) (_ : BlockAllocation) (object : CertiLean.Runtime.HeapObject)
    (memory : Memory.State) (block : Block) : Prop :=
  (∃ rc : Int32, DecRef.CountAt memory block Offset.zero rc ∧
      object.header.references.Encodes rc) ∧
    object.header.references.IncrementFits headroom ∧
      (object.header.references ≠ .uncounted →
        memory.validAccess .int32 block 0 .writable = true)

/-- An object with one reference meets the condition of the counts without headroom, when its count
word is 1 and can be written. -/
theorem CountsReady.Fresh.one {allocation : BlockAllocation}
    {object : CertiLean.Runtime.HeapObject} {memory : Memory.State} {block : Block}
    (single : object.header.references = .singleThreaded 1)
    (count : DecRef.CountAt memory block Offset.zero 1)
    (writable : memory.validAccess .int32 block 0 .writable = true) :
    CountsReady.Fresh 0 allocation object memory block := by
  unfold CountsReady.Fresh
  rw [single]
  exact ⟨⟨1, count, Nat.one_pos, by decide⟩, (show 1 + 0 < 2 ^ 31 by decide), fun _ => writable⟩

/-- **The counts survive a new object** that meets their condition at its block. -/
theorem CountsReady.keepsInsert (headroom : Nat) :
    KeepsInsert (CountsReady.Fresh headroom) (CountsReady headroom) :=
  fun _ _ _ _ _ _ heap_eq isFresh counts _ _ found => by
    rw [heap_eq] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · exact isFresh
    · exact counts _ _ old

/-- **The counts survive an allocation** of an object that meets their condition at its block. -/
theorem CountsReady.keepsAllocation (headroom : Nat) :
    KeepsAllocation (CountsReady.Fresh headroom) (CountsReady headroom) :=
  (CountsReady.keepsInsert headroom).keepsAllocation (KeepsJump.up (CountsReady.keepsJump headroom))

/-! ## The replacement of an object -/

/-- `KeepsReplacement fresh good`: the tie `good` survives the replacement of the object at an
address, from a state with the allocation state relation to every later memory whose frontier is at
least the earlier one and that agrees with the earlier one at the block of every other object, when
`fresh` holds of the new object at its block. The new object may have another payload and another
count, and the step may write any bytes of the block. -/
def KeepsReplacement
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
    ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄
    ⦃object replacement : CertiLean.Runtime.HeapObject⦄,
    AllocationStateRelation ids reserved allocation state memory →
    state.heap address = some object →
    memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat →
    (∀ other found, other ≠ address → state.heap other = some found →
      memory.AgreesAt laterMemory (allocation.embedding other)) →
    fresh allocation replacement laterMemory (allocation.embedding address) →
    good allocation state memory →
    good allocation (state.replaceObject address replacement) laterMemory

/-- **The law of a replacement.** A tie that survives the erasure of an object, a jump and a new
object of the heap survives a replacement: the old object is erased, the memory changes at its
block only, which no object has any more, and the new object comes to its address. -/
theorem KeepsInsert.keepsReplacement
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (insert : KeepsInsert fresh good) (erase : KeepsErase good) (jump : KeepsJumpUp good) :
    KeepsReplacement fresh good :=
  fun _ _ _ state _ _ address _ replacement relation lookup frontier agrees isFresh holds => by
    refine insert (state := state.eraseObject address) (object := replacement)
      (funext fun other => ?_) isFresh
      (jump (relation.eraseObject address) rfl (BlockAllocation.Extends.refl _) frontier
        (fun other found erased => ?_) (erase relation lookup holds))
    · by_cases same : other = address <;>
        simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.State.eraseObject,
          CertiLean.Runtime.Heap.insert, CertiLean.Runtime.Heap.erase, same]
    · obtain ⟨different, old⟩ := CertiLean.Runtime.State.eraseObject_heap_some erased
      exact agrees other found different old

end CertiLean.CompCert.V318.Concrete.Runtime
