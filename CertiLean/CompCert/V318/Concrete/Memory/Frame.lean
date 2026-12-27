/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas

/-!
# Memory operations on a block without write permission

`State.store_agreesAt_of_not_writable` and `State.storeBytes_agreesAt_of_not_writable`: a store
and a byte store keep the contents and permissions (`State.AgreesAt`) of a block none of whose
offsets has writable current permission. `State.free_agreesAt_of_not_freeable`: a free keeps a
block none of whose offsets has freeable current permission. For a different block they are
`State.store_agreesAt_of_ne`, `State.storeBytes_agreesAt_of_ne` and `State.free_agreesAt_of_ne`;
for the block itself, the permission check of a nonempty operation fails and an empty one changes
nothing. Allocation keeps every valid block by `State.allocate_agreesAt_of_ne` and
`State.validBlock_ne_nextBlock`.

`State.PreservesReadOnlyBlocks earlier later` packages them: `later` keeps the allocation frontier
of `earlier` and agrees with it on every valid block of `earlier` none of whose offsets has
writable current permission. It is reflexive and transitive, follows from
`State.PreservesExistingBlocks`, and holds across a store, a byte store, an assignment
(`assignLocation`), a free and a list of frees (`State.preservesReadOnlyBlocks_store`,
`State.preservesReadOnlyBlocks_storeBytes`, `State.preservesReadOnlyBlocks_assignLocation`,
`State.preservesReadOnlyBlocks_free`, `State.preservesReadOnlyBlocks_freeList`): a byte without
writable permission has no freeable permission either (`State.hasPermission_freeable_of_writable`).
These are the memory-operation cases of a frame theorem for the read-only blocks of the ground
statics.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A store keeps the contents and permissions of a block none of whose offsets has writable
current permission: a store into that block fails its permission check. -/
theorem State.store_agreesAt_of_not_writable {memory stored : State}
    {chunk : Clight.MemoryChunk} {storedBlock block : Block} {offset : Int} {value : Value}
    (notWritable : ∀ offset, memory.hasPermission .current block offset .writable = false)
    (storedEquation : memory.store chunk storedBlock offset value = some stored) :
    memory.AgreesAt stored block := by
  by_cases same : block = storedBlock
  · subst same
    unfold State.store State.validAccess State.rangePermission at storedEquation
    obtain ⟨count, count_eq⟩ :
        ∃ count, (offset + Int.ofNat (chunkSize chunk) - offset).toNat = count + 1 :=
      ⟨chunkSize chunk - 1, by
        rw [Int.ofNat_eq_natCast]
        cases chunk <;> simp only [chunkSize] <;> omega⟩
    rw [count_eq] at storedEquation
    simp [allOffsets, notWritable] at storedEquation
  · exact State.store_agreesAt_of_ne same storedEquation

/-- A byte store keeps the contents and permissions of a block none of whose offsets has writable
current permission: a nonempty byte store into that block fails its permission check, and an
empty one writes no cell. -/
theorem State.storeBytes_agreesAt_of_not_writable {memory stored : State}
    {storedBlock block : Block} {offset : Int} {cells : List MemValue}
    (notWritable : ∀ offset, memory.hasPermission .current block offset .writable = false)
    (storedEquation : memory.storeBytes storedBlock offset cells = some stored) :
    memory.AgreesAt stored block := by
  by_cases same : block = storedBlock
  · subst same
    cases cells with
    | nil =>
      simp only [State.storeBytes] at storedEquation
      split at storedEquation
      · cases storedEquation
        exact {
          contents := by simp [updateBlock, setCells]
          currentPermission := rfl
          maximumPermission := rfl }
      · contradiction
    | cons cell cells =>
      unfold State.storeBytes State.rangePermission at storedEquation
      obtain ⟨count, count_eq⟩ :
          ∃ count, (offset + Int.ofNat (cell :: cells).length - offset).toNat = count + 1 :=
        ⟨cells.length, by rw [Int.ofNat_eq_natCast, List.length_cons]; omega⟩
      rw [count_eq] at storedEquation
      simp [allOffsets, notWritable] at storedEquation
  · exact State.storeBytes_agreesAt_of_ne same storedEquation

/-- A free keeps the contents and permissions of a block none of whose offsets has freeable
current permission: a free of a nonempty interval of that block fails its permission check, and
a free of an empty one clears no permission. -/
theorem State.free_agreesAt_of_not_freeable {memory freed : State}
    {freedBlock block : Block} {low high : Int}
    (notFreeable : ∀ offset, memory.hasPermission .current block offset .freeable = false)
    (freedEquation : memory.free freedBlock low high = some freed) :
    memory.AgreesAt freed block := by
  by_cases same : block = freedBlock
  · subst same
    by_cases empty : high ≤ low
    · simp only [State.free] at freedEquation
      split at freedEquation
      · cases freedEquation
        have outside : ∀ offset, ¬(block = block ∧ low ≤ offset ∧ offset < high) :=
          fun _ ⟨_, lower, upper⟩ => by omega
        exact {
          contents := rfl
          currentPermission := by
            funext offset
            show _ = clearRange memory.currentPermission block low high block offset
            unfold clearRange
            rw [ite_eq_right (outside offset)]
          maximumPermission := by
            funext offset
            show _ = clearRange memory.maximumPermission block low high block offset
            unfold clearRange
            rw [ite_eq_right (outside offset)] }
      · contradiction
    · obtain ⟨count, count_eq⟩ : ∃ count, (high - low).toNat = count + 1 :=
        ⟨(high - low).toNat - 1, by omega⟩
      simp [State.free, State.rangePermission, count_eq, allOffsets,
        notFreeable] at freedEquation
  · exact State.free_agreesAt_of_ne same freedEquation

/-- A byte without writable permission has no freeable permission: freeable permission implies
writable permission. -/
theorem State.hasPermission_freeable_of_writable {memory : State} {kind : PermissionKind}
    {block : Block} {offset : Int}
    (notWritable : memory.hasPermission kind block offset .writable = false) :
    memory.hasPermission kind block offset .freeable = false := by
  unfold State.hasPermission at notWritable ⊢
  revert notWritable
  cases memory.permissionAt kind block offset with
  | none => exact fun _ => rfl
  | some actual => cases actual <;> decide

/-- The memory `later` keeps the allocation frontier of `earlier` and the contents and
permissions (`State.AgreesAt`) of every valid block of `earlier` none of whose offsets has
writable current permission in `earlier`. -/
structure State.PreservesReadOnlyBlocks (earlier later : State) : Prop where
  frontierMonotone : earlier.nextBlock.toNat ≤ later.nextBlock.toNat
  agrees : ∀ block, earlier.validBlock block →
    (∀ offset, earlier.hasPermission .current block offset .writable = false) →
    earlier.AgreesAt later block

/-- Every memory preserves its own read-only blocks. -/
theorem State.PreservesReadOnlyBlocks.refl (memory : State) :
    memory.PreservesReadOnlyBlocks memory where
  frontierMonotone := Nat.le_refl _
  agrees block _ _ := State.AgreesAt.refl memory block

/-- Preservation of the read-only blocks composes: a block that agrees between the first two
memories is valid and has no writable byte in the second. -/
theorem State.PreservesReadOnlyBlocks.trans {first second third : State}
    (firstSecond : first.PreservesReadOnlyBlocks second)
    (secondThird : second.PreservesReadOnlyBlocks third) :
    first.PreservesReadOnlyBlocks third where
  frontierMonotone := Nat.le_trans firstSecond.frontierMonotone secondThird.frontierMonotone
  agrees block valid notWritable := by
    have agreement := firstSecond.agrees block valid notWritable
    have frontier := firstSecond.frontierMonotone
    refine agreement.trans (secondThird.agrees block ?_ fun offset => ?_)
    · unfold State.validBlock at valid ⊢
      omega
    · rw [← agreement.hasPermission .current offset .writable]
      exact notWritable offset

/-- A memory that preserves every valid block preserves the read-only ones. -/
theorem State.PreservesExistingBlocks.preservesReadOnlyBlocks {earlier later : State}
    (preservation : earlier.PreservesExistingBlocks later) :
    earlier.PreservesReadOnlyBlocks later where
  frontierMonotone := preservation.frontierMonotone
  agrees block valid _ := preservation.agrees block valid

/-- A store preserves the read-only blocks. -/
theorem State.preservesReadOnlyBlocks_store {memory stored : State}
    {chunk : Clight.MemoryChunk} {block : Block} {offset : Int} {value : Value}
    (storedEquation : memory.store chunk block offset value = some stored) :
    memory.PreservesReadOnlyBlocks stored where
  frontierMonotone := by
    rw [State.nextBlock_store storedEquation]
    exact Nat.le_refl _
  agrees _ _ notWritable := State.store_agreesAt_of_not_writable notWritable storedEquation

/-- A byte store preserves the read-only blocks. -/
theorem State.preservesReadOnlyBlocks_storeBytes {memory stored : State} {block : Block}
    {offset : Int} {cells : List MemValue}
    (storedEquation : memory.storeBytes block offset cells = some stored) :
    memory.PreservesReadOnlyBlocks stored where
  frontierMonotone := by
    rw [State.nextBlock_storeBytes storedEquation]
    exact Nat.le_refl _
  agrees _ _ notWritable := State.storeBytes_agreesAt_of_not_writable notWritable storedEquation

/-- An assignment (`assignLocation`), a store or a byte store, preserves the read-only blocks. -/
theorem State.preservesReadOnlyBlocks_assignLocation {composites : CompositeEnvironment}
    {type : Clight.CType} {memory assignedMemory : State} {block : Block} {offset : Offset}
    {bitfield : Bitfield} {value : Value}
    (assignment :
      assignLocation composites type memory block offset bitfield value = some assignedMemory) :
    memory.PreservesReadOnlyBlocks assignedMemory := by
  rcases assignLocation_store_or_storeBytes assignment with
    ⟨_, _, _, storedEquation⟩ | ⟨_, _, storedEquation⟩
  · exact State.preservesReadOnlyBlocks_store storedEquation
  · exact State.preservesReadOnlyBlocks_storeBytes storedEquation

/-- A free preserves the read-only blocks: none of their bytes is freeable. -/
theorem State.preservesReadOnlyBlocks_free {memory freed : State} {block : Block}
    {low high : Int} (freedEquation : memory.free block low high = some freed) :
    memory.PreservesReadOnlyBlocks freed where
  frontierMonotone := by
    rw [State.nextBlock_free freedEquation]
    exact Nat.le_refl _
  agrees _ _ notWritable :=
    State.free_agreesAt_of_not_freeable
      (fun offset => State.hasPermission_freeable_of_writable (notWritable offset)) freedEquation

/-- A list of frees preserves the read-only blocks. -/
theorem State.preservesReadOnlyBlocks_freeList {memory freed : State}
    {ranges : List (Block × Int × Int)} (freedEquation : memory.freeList ranges = some freed) :
    memory.PreservesReadOnlyBlocks freed := by
  induction ranges generalizing memory with
  | nil =>
      simp only [State.freeList, Option.some.injEq] at freedEquation
      subst freedEquation
      exact State.PreservesReadOnlyBlocks.refl memory
  | cons range ranges inductionHypothesis =>
      obtain ⟨block, low, high⟩ := range
      simp only [State.freeList] at freedEquation
      split at freedEquation
      · contradiction
      · rename_i first firstEquation
        exact (State.preservesReadOnlyBlocks_free firstEquation).trans
          (inductionHypothesis freedEquation)

end CertiLean.CompCert.V318.Concrete.Memory
