/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Memory.Lemmas

/-!
# Byte ranges in concrete memory

Byte range reads (`State.loadBytes`, CompCert `Mem.loadbytes`) and copies (`State.storeBytes`,
`Mem.storebytes`), as `memcpy` performs them:

* `length_getCells`, `State.length_of_loadBytes`: a read of `count` cells returns `count` cells;
* `take_getCells`, `drop_getCells`, `State.loadBytes_of_loadBytes_sub`: a read of `n` cells reads
  every sub-range of it; `State.loadBytes_of_loadBytes_add`, its first `count` cells;
* `State.storeBytes_exists_of_rangePermission`: a copy succeeds when its range is writable;
* `State.validAccess_storeBytes`, `State.PreservesExistingBlocks.storeBytes`: a copy keeps every
  permission and, into a fresh block, every earlier block;
* `State.loadBytes_storeBytes_same`, `State.load_storeBytes_of_le`, `State.loadBytes_store_of_le`:
  a copy reads back its cells and leaves a typed load before it unchanged, and a typed store
  leaves a range read before it unchanged.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A cell read returns as many cells as it was asked for. -/
theorem length_getCells (contents : Int → MemValue) (offset : Int) (count : Nat) :
    (getCells contents offset count).length = count := by
  induction count generalizing offset with
  | zero => rfl
  | succ count inductionHypothesis =>
      simp only [getCells, List.length_cons, inductionHypothesis]

/-- A successful byte range read returns as many cells as it was asked for. -/
theorem State.length_of_loadBytes {memory : State} {block : Block} {offset : Int}
    {count : Nat} {cells : List MemValue}
    (loaded : memory.loadBytes block offset (count : Int) = some cells) :
    cells.length = count := by
  simp only [State.loadBytes] at loaded
  split at loaded
  · simp only [Option.some.injEq] at loaded
    rw [← loaded, length_getCells, Int.toNat_natCast]
  · contradiction

/-- The first `count` cells of a read of `count + extra` cells are the read of `count` cells. -/
theorem take_getCells (contents : Int → MemValue) (offset : Int) (count extra : Nat) :
    (getCells contents offset (count + extra)).take count = getCells contents offset count := by
  induction count generalizing offset with
  | zero => rfl
  | succ count inductionHypothesis =>
      rw [Nat.succ_add]
      simp only [getCells, List.take_succ_cons, inductionHypothesis]

/-- Dropping the first `skip` cells of a read of `skip + count` cells is the read of `count`
cells from `skip` cells further. -/
theorem drop_getCells (contents : Int → MemValue) (offset : Int) (skip count : Nat) :
    (getCells contents offset (skip + count)).drop skip =
      getCells contents (offset + skip) count := by
  induction skip generalizing offset with
  | zero => simp
  | succ skip inductionHypothesis =>
      rw [Nat.add_right_comm, getCells, List.drop_succ_cons, inductionHypothesis]
      congr 1
      push_cast
      omega

/-- A successful byte range read of `n` cells reads every sub-range of it: `count` cells from
`skip` cells after its start, for `skip + count ≤ n`. -/
theorem State.loadBytes_of_loadBytes_sub {memory : State} {block : Block} {offset : Int}
    {n skip count : Nat} {cells : List MemValue}
    (loaded : memory.loadBytes block offset (n : Int) = some cells) (within : skip + count ≤ n) :
    memory.loadBytes block (offset + skip) (count : Int) =
      some ((cells.drop skip).take count) := by
  simp only [State.loadBytes] at loaded ⊢
  split at loaded
  · rename_i readable
    simp only [Option.some.injEq] at loaded
    subst cells
    have subrange :=
      memory.rangePermission_of_subrange .current block offset (offset + (n : Int))
        (offset + skip) (offset + skip + (count : Int)) .readable readable (by omega) (by omega)
        (by omega) (by omega)
    obtain ⟨extra, rfl⟩ : ∃ extra, n = skip + count + extra := ⟨n - (skip + count), by omega⟩
    simp only [subrange, ↓reduceIte, Int.toNat_natCast, Nat.add_assoc, drop_getCells,
      take_getCells]
  · contradiction

/-- A successful byte range read of `count + extra` cells reads its first `count` cells. -/
theorem State.loadBytes_of_loadBytes_add {memory : State} {block : Block} {offset : Int}
    {count extra : Nat} {cells : List MemValue}
    (loaded : memory.loadBytes block offset ((count + extra : Nat) : Int) = some cells) :
    memory.loadBytes block offset (count : Int) = some (cells.take count) := by
  simpa using State.loadBytes_of_loadBytes_sub (skip := 0) loaded (by omega)

/-- A byte store succeeds when its whole range is writable. -/
theorem State.storeBytes_exists_of_rangePermission (memory : State) (block : Block)
    (offset : Int) (cells : List MemValue)
    (writable :
      memory.rangePermission .current block offset (offset + Int.ofNat cells.length)
        .writable = true) :
    ∃ stored, memory.storeBytes block offset cells = some stored := by
  simp only [State.storeBytes, writable, ↓reduceIte, Option.some.injEq, exists_eq']

/-- Every successful byte store preserves every typed access permission. -/
theorem State.validAccess_storeBytes {memory stored : State} {block : Block} {offset : Int}
    {cells : List MemValue} (storedEquation : memory.storeBytes block offset cells = some stored)
    (chunk : Clight.MemoryChunk) (trackedBlock : Block) (trackedOffset : Int)
    (permission : Permission) :
    stored.validAccess chunk trackedBlock trackedOffset permission =
      memory.validAccess chunk trackedBlock trackedOffset permission := by
  simp only [State.storeBytes] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    rfl
  · contradiction

/-- A typed load that ends before the range of a byte store in the same block reads the memory
before the store. -/
theorem State.load_storeBytes_of_le {memory stored : State} {block : Block} {offset : Int}
    {cells : List MemValue} (storedEquation : memory.storeBytes block offset cells = some stored)
    {chunk : Clight.MemoryChunk} {readOffset : Int}
    (before : readOffset + Int.ofNat (chunkSize chunk) ≤ offset) :
    stored.load chunk block readOffset = memory.load chunk block readOffset := by
  have access := State.validAccess_storeBytes storedEquation chunk block readOffset .readable
  simp only [State.storeBytes] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [State.load] at access ⊢
    rw [access, updateBlock_same,
      getCells_setCells_of_read_before cells _ offset readOffset _ before]
  · contradiction

/-- A byte store's own range reads back its cells. -/
theorem State.loadBytes_storeBytes_same {memory stored : State} {block : Block} {offset : Int}
    {cells : List MemValue} (storedEquation : memory.storeBytes block offset cells = some stored) :
    stored.loadBytes block offset (cells.length : Int) = some cells := by
  have range :=
    State.rangePermission_storeBytes storedEquation .current block offset
      (offset + (cells.length : Int)) .readable
  simp only [State.storeBytes] at storedEquation
  split at storedEquation
  · rename_i writable
    simp only [Option.some.injEq] at storedEquation
    subst stored
    have readable :=
      State.rangePermission_readable_of_writable memory .current block offset _ writable
    simp only [Int.ofNat_eq_natCast] at readable
    simp only [State.loadBytes, range, readable, ↓reduceIte, updateBlock_same,
      Int.toNat_natCast, getCells_setCells]
  · contradiction

/-- A byte range read that ends before a typed store in the same block reads the memory before
the store. -/
theorem State.loadBytes_store_of_le {memory stored : State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (storedEquation : memory.store chunk block offset value = some stored) {readOffset : Int}
    {count : Nat} (before : readOffset + (count : Int) ≤ offset) :
    stored.loadBytes block readOffset (count : Int) =
      memory.loadBytes block readOffset (count : Int) := by
  have range :=
    State.rangePermission_store storedEquation .current block readOffset
      (readOffset + (count : Int)) .readable
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    simp only [State.loadBytes] at range ⊢
    rw [range, updateBlock_same, Int.toNat_natCast,
      getCells_setCells_of_read_before _ _ offset readOffset count before]
  · contradiction

/-- A successful byte store to a block that was not valid in the earlier memory preserves every
earlier block. -/
theorem State.PreservesExistingBlocks.storeBytes {earlier memory stored : State}
    {storedBlock : Block} {offset : Int} {cells : List MemValue}
    (preservation : earlier.PreservesExistingBlocks memory)
    (storedFresh : ¬ earlier.validBlock storedBlock)
    (storedEquation : memory.storeBytes storedBlock offset cells = some stored) :
    earlier.PreservesExistingBlocks stored where
  frontierMonotone := by
    rw [State.nextBlock_storeBytes storedEquation]
    exact preservation.frontierMonotone
  agrees := by
    intro block valid
    have different : block ≠ storedBlock := by
      intro equal
      subst block
      exact storedFresh valid
    exact (preservation.agrees block valid).trans
      (State.storeBytes_agreesAt_of_ne different storedEquation)

end CertiLean.CompCert.V318.Concrete.Memory
