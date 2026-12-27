/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Basic

/-!
# Lemmas about the concrete memory

Locality of the executable memory operations: agreement on one block transfers
permissions, loads and dereferences, allocation leaves earlier blocks unchanged, `free` and
`free_list` touch only their blocks, `State.PreservesExistingBlocks` is closed under
allocation and under stores, assignments and frees of blocks that were not valid before,
canonical typed scalars read back as stored, stores preserve every permission map, and the facts
about `State.malloc` and `State.mallocFree`.
-/

@[expose] public section

/-!
## Properties of the concrete CompCert 3.18 memory

This module develops reusable locality properties for the executable memory
model. Agreement at one block is sufficient to transfer permission queries,
typed loads, and raw loads. Typed and raw stores preserve agreement at every
other block.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
Two concrete memories agree on the observable state of one block.

The allocation frontier is intentionally absent: loads and assignments at an
already selected block depend only on that block's cells and permissions.
-/
structure State.AgreesAt
    (left right : State)
    (block : Block) : Prop where
  contents :
    left.contents block = right.contents block
  currentPermission :
    left.currentPermission block =
      right.currentPermission block
  maximumPermission :
    left.maximumPermission block =
      right.maximumPermission block

/-- Every memory agrees with itself at every block. -/
theorem State.AgreesAt.refl
    (memory : State)
    (block : Block) :
    memory.AgreesAt memory block where
  contents := rfl
  currentPermission := rfl
  maximumPermission := rfl

/-- Agreement at a block is symmetric. -/
theorem State.AgreesAt.symm
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block) :
    right.AgreesAt left block where
  contents := agreement.contents.symm
  currentPermission := agreement.currentPermission.symm
  maximumPermission := agreement.maximumPermission.symm

/-- Agreement at a block is transitive. -/
theorem State.AgreesAt.trans
    {first second third : State}
    {block : Block}
    (firstSecond : first.AgreesAt second block)
    (secondThird : second.AgreesAt third block) :
    first.AgreesAt third block where
  contents := firstSecond.contents.trans secondThird.contents
  currentPermission :=
    firstSecond.currentPermission.trans
      secondThird.currentPermission
  maximumPermission :=
    firstSecond.maximumPermission.trans
      secondThird.maximumPermission

/-- `updateBlock map block value` maps `block` to `value`. -/
@[simp]
theorem updateBlock_same
    {α : Type}
    (map : Block → α)
    (block : Block)
    (value : α) :
    updateBlock map block value block = value := by
  simp [updateBlock]

/-- `updateBlock map updated value` maps every block other than `updated` as `map` does. -/
@[simp]
theorem updateBlock_of_ne
    {α : Type}
    (map : Block → α)
    (updated queried : Block)
    (different : queried ≠ updated)
    (value : α) :
    updateBlock map updated value queried = map queried := by
  simp [updateBlock, different]

/-- `updateOffset map offset value` maps `offset` to `value`. -/
@[simp]
theorem updateOffset_same
    {α : Type}
    (map : Int → α)
    (offset : Int)
    (value : α) :
    updateOffset map offset value offset = value := by
  simp [updateOffset]

/-- `updateOffset map updated value` maps every offset other than `updated` as `map` does. -/
@[simp]
theorem updateOffset_of_ne
    {α : Type}
    (map : Int → α)
    (updated queried : Int)
    (different : queried ≠ updated)
    (value : α) :
    updateOffset map updated value queried = map queried := by
  simp [updateOffset, different]

/-- `allOffsets` gives the same answer for two predicates that agree at every offset. -/
theorem allOffsets_congr
    {left right : Int → Bool}
    (equal : ∀ offset, left offset = right offset)
    (offset : Int)
    (count : Nat) :
    allOffsets left offset count =
      allOffsets right offset count := by
  induction count generalizing offset with
  | zero =>
      rfl
  | succ count inductionHypothesis =>
      simp only [allOffsets]
      rw [equal offset]
      rw [inductionHypothesis]

/--
If `left` implies `right` at every offset, then `allOffsets right` succeeds wherever
`allOffsets left` succeeds.
-/
theorem allOffsets_true_of_imp
    {left right : Int → Bool}
    (implication :
      ∀ offset, left offset = true → right offset = true)
    (offset : Int)
    (count : Nat)
    (holds : allOffsets left offset count = true) :
    allOffsets right offset count = true := by
  induction count generalizing offset with
  | zero =>
      rfl
  | succ count inductionHypothesis =>
      simp only [allOffsets, Bool.and_eq_true] at holds ⊢
      exact
        ⟨implication offset holds.1,
          inductionHypothesis (offset + 1) holds.2⟩

/--
An `allOffsets` query succeeds exactly when its predicate succeeds at every
integer offset in the represented half-open interval.
-/
theorem allOffsets_eq_true_iff_range
    (predicate : Int → Bool)
    (offset : Int)
    (count : Nat) :
    allOffsets predicate offset count = true ↔
      ∀ current,
        offset ≤ current →
        current < offset + Int.ofNat count →
        predicate current = true := by
  induction count generalizing offset with
  | zero =>
      constructor
      · intro _ current lower upper
        change current < offset + 0 at upper
        omega
      · intro _
        rfl
  | succ count inductionHypothesis =>
      have castSucc :
          Int.ofNat (count + 1) =
            Int.ofNat count + 1 := by
        simp
      simp only [allOffsets, Bool.and_eq_true]
      constructor
      · intro holds current lower upper
        by_cases atStart : current = offset
        · subst current
          exact holds.1
        · apply
            (inductionHypothesis (offset := offset + 1)).mp
              holds.2 current
          · omega
          · rw [castSucc] at upper
            omega
      · intro holds
        constructor
        · apply holds offset
          · exact Int.le_refl offset
          · rw [castSucc]
            have countNonnegative :
                0 ≤ Int.ofNat count :=
              Int.natCast_nonneg count
            omega
        · apply
            (inductionHypothesis (offset := offset + 1)).mpr
          intro current lower upper
          apply holds current
          · omega
          · rw [castSucc]
            omega

/--
For `low ≤ high`, `rangePermission` succeeds exactly when `hasPermission` succeeds at every offset
of `[low, high)`.
-/
theorem State.rangePermission_eq_true_iff
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (low high : Int)
    (requested : Permission)
    (ordered : low ≤ high) :
    memory.rangePermission kind block low high requested = true ↔
      ∀ current,
        low ≤ current →
        current < high →
        memory.hasPermission kind block current requested = true := by
  unfold State.rangePermission
  rw [allOffsets_eq_true_iff_range]
  have differenceNonnegative :
      0 ≤ high - low := by
    omega
  have differenceCast :
      Int.ofNat (high - low).toNat = high - low :=
    Int.toNat_of_nonneg differenceNonnegative
  rw [differenceCast]
  constructor
  · intro holds current lower upper
    apply holds current lower
    omega
  · intro holds current lower upper
    apply holds current lower
    omega

/-- A permitted interval grants the same permission on every subinterval. -/
theorem State.rangePermission_of_subrange
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (low high subLow subHigh : Int)
    (requested : Permission)
    (available :
      memory.rangePermission kind block low high requested = true)
    (ordered : low ≤ high)
    (subLowInside : low ≤ subLow)
    (subHighInside : subHigh ≤ high)
    (subOrdered : subLow ≤ subHigh) :
    memory.rangePermission kind block subLow subHigh requested = true := by
  apply
    (memory.rangePermission_eq_true_iff
      kind block subLow subHigh requested subOrdered).mpr
  intro current lower upper
  apply
    (memory.rangePermission_eq_true_iff
      kind block low high requested ordered).mp
      available current
  · omega
  · omega

/-- `setCells cells start` leaves every offset below `start` unchanged. -/
theorem setCells_of_lt
    (cells : List MemValue)
    (contents : Int → MemValue)
    {start query : Int}
    (before : query < start) :
    setCells cells start contents query = contents query := by
  induction cells generalizing start contents with
  | nil =>
      rfl
  | cons cell cells inductionHypothesis =>
      simp only [setCells]
      rw [inductionHypothesis
        (updateOffset contents start cell) (by omega)]
      have different : query ≠ start := by
        omega
      simp [updateOffset, different]

/-- `setCells cells start` leaves every offset at or after `start + cells.length` unchanged. -/
theorem setCells_of_ge
    (cells : List MemValue)
    (contents : Int → MemValue)
    {start query : Int}
    (after :
      start + Int.ofNat cells.length ≤ query) :
    setCells cells start contents query = contents query := by
  induction cells generalizing start contents with
  | nil =>
      rfl
  | cons cell cells inductionHypothesis =>
      change
        start + (Int.ofNat cells.length + 1) ≤ query at after
      simp only [setCells]
      rw [inductionHypothesis
        (contents := updateOffset contents start cell)
        (start := start + 1) (by
          have lengthNonnegative :
              0 ≤ (Int.ofNat cells.length : Int) :=
            Int.natCast_nonneg cells.length
          omega)]
      apply updateOffset_of_ne
      have lengthNonnegative :
          0 ≤ (Int.ofNat cells.length : Int) :=
        Int.natCast_nonneg cells.length
      omega

/-- Reading `cells.length` cells at the offset where `setCells` wrote `cells` returns `cells`. -/
@[simp]
theorem getCells_setCells
    (cells : List MemValue)
    (offset : Int)
    (contents : Int → MemValue) :
    getCells (setCells cells offset contents)
        offset cells.length =
      cells := by
  induction cells generalizing offset contents with
  | nil =>
      rfl
  | cons cell cells inductionHypothesis =>
      simp only [setCells, List.length_cons, getCells]
      rw [setCells_of_lt cells
        (updateOffset contents offset cell) (by omega)]
      rw [updateOffset_same]
      rw [inductionHypothesis]

/--
A read that starts at or after the end of the write `setCells cells writeOffset` returns the old
cells.
-/
theorem getCells_setCells_of_write_before
    (cells : List MemValue)
    (contents : Int → MemValue)
    (writeOffset readOffset : Int)
    (readCount : Nat)
    (disjoint :
      writeOffset + Int.ofNat cells.length ≤ readOffset) :
    getCells (setCells cells writeOffset contents)
        readOffset readCount =
      getCells contents readOffset readCount := by
  induction readCount generalizing readOffset with
  | zero =>
      rfl
  | succ readCount inductionHypothesis =>
      simp only [getCells]
      rw [setCells_of_ge cells contents disjoint]
      rw [inductionHypothesis (readOffset := readOffset + 1) (by omega)]

/--
A read of `readCount` cells that ends at or before `writeOffset` is unchanged by
`setCells cells writeOffset`.
-/
theorem getCells_setCells_of_read_before
    (cells : List MemValue)
    (contents : Int → MemValue)
    (writeOffset readOffset : Int)
    (readCount : Nat)
    (disjoint :
      readOffset + Int.ofNat readCount ≤ writeOffset) :
    getCells (setCells cells writeOffset contents)
        readOffset readCount =
      getCells contents readOffset readCount := by
  induction readCount generalizing readOffset with
  | zero =>
      rfl
  | succ readCount inductionHypothesis =>
      change
        readOffset + (Int.ofNat readCount + 1) ≤
          writeOffset at disjoint
      simp only [getCells]
      rw [setCells_of_lt cells contents (by
        have countNonnegative :
            0 ≤ (Int.ofNat readCount : Int) :=
          Int.natCast_nonneg readCount
        omega)]
      rw [inductionHypothesis (readOffset := readOffset + 1) (by
        omega)]

/-- Memories that agree at `block` have the same current and maximal permissions there. -/
theorem State.AgreesAt.permissionAt
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (kind : PermissionKind)
    (offset : Int) :
    left.permissionAt kind block offset =
      right.permissionAt kind block offset := by
  cases kind with
  | maximum =>
      exact congrFun agreement.maximumPermission offset
  | current =>
      exact congrFun agreement.currentPermission offset

/-- Memories that agree at `block` answer every `hasPermission` query on `block` alike. -/
theorem State.AgreesAt.hasPermission
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (kind : PermissionKind)
    (offset : Int)
    (requested : Permission) :
    left.hasPermission kind block offset requested =
      right.hasPermission kind block offset requested := by
  simp only [State.hasPermission]
  rw [agreement.permissionAt kind offset]

/-- Memories that agree at `block` answer every `rangePermission` query on `block` alike. -/
theorem State.AgreesAt.rangePermission
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (kind : PermissionKind)
    (low high : Int)
    (requested : Permission) :
    left.rangePermission kind block low high requested =
      right.rangePermission kind block low high requested := by
  apply allOffsets_congr
  intro offset
  exact agreement.hasPermission kind offset requested

/-- Memories that agree at `block` answer every `validAccess` query on `block` alike. -/
theorem State.AgreesAt.validAccess
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (chunk : Clight.MemoryChunk)
    (offset : Int)
    (requested : Permission) :
    left.validAccess chunk block offset requested =
      right.validAccess chunk block offset requested := by
  simp only [State.validAccess]
  rw [agreement.rangePermission .current
    offset (offset + Int.ofNat (chunkSize chunk)) requested]

/-- Writable permission at an offset implies readable permission there, for either permission kind. -/
theorem State.hasPermission_readable_of_writable
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (offset : Int)
    (writable :
      memory.hasPermission kind block offset .writable = true) :
    memory.hasPermission kind block offset .readable = true := by
  unfold State.hasPermission at writable ⊢
  cases permissionEquation :
      memory.permissionAt kind block offset with
  | none =>
      simp [permissionEquation] at writable
  | some permission =>
      cases permission <;>
        simp_all [Permission.implies, Permission.rank]

/-- A range with writable permission has readable permission. -/
theorem State.rangePermission_readable_of_writable
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (low high : Int)
    (writable :
      memory.rangePermission kind block low high .writable = true) :
    memory.rangePermission kind block low high .readable = true := by
  apply
    allOffsets_true_of_imp
      (fun offset permission =>
        memory.hasPermission_readable_of_writable
          kind block offset permission)
      low (high - low).toNat
  exact writable

/-- A typed access valid for writing is valid for reading. -/
theorem State.validAccess_readable_of_writable
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Int)
    (writable :
      memory.validAccess chunk block offset .writable = true) :
    memory.validAccess chunk block offset .readable = true := by
  simp only [State.validAccess, Bool.and_eq_true] at writable ⊢
  exact
    ⟨memory.rangePermission_readable_of_writable
        .current block offset
        (offset + Int.ofNat (chunkSize chunk)) writable.1,
      writable.2⟩

/-- Memories that agree at `block` give the same typed loads from `block`. -/
theorem State.AgreesAt.load
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (chunk : Clight.MemoryChunk)
    (offset : Int) :
    left.load chunk block offset =
      right.load chunk block offset := by
  simp only [State.load]
  rw [agreement.validAccess chunk offset .readable]
  rw [agreement.contents]

/-- Memories that agree at `block` give the same byte-range loads from `block`. -/
theorem State.AgreesAt.loadBytes
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (offset count : Int) :
    left.loadBytes block offset count =
      right.loadBytes block offset count := by
  simp only [State.loadBytes]
  rw [agreement.rangePermission .current
    offset (offset + count) .readable]
  rw [agreement.contents]

/-- A successful typed store writes the encoded value into its block and changes nothing else. -/
theorem State.eq_of_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored) :
    stored =
      { memory with
        contents :=
          updateBlock memory.contents block
            (setCells (encode chunk value) offset (memory.contents block)) } := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    exact storedEquation.symm
  · contradiction

/-- A successful byte store writes its cells into its block and changes nothing else. -/
theorem State.eq_of_storeBytes
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {cells : List MemValue}
    (storedEquation :
      memory.storeBytes block offset cells = some stored) :
    stored =
      { memory with
        contents :=
          updateBlock memory.contents block
            (setCells cells offset (memory.contents block)) } := by
  simp only [State.storeBytes] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    exact storedEquation.symm
  · contradiction

/--
A successful typed store to `storedBlock` leaves every other block unchanged: the memories agree
there.
-/
theorem State.store_agreesAt_of_ne
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {storedBlock observedBlock : Block}
    {offset : Int}
    {value : Value}
    (different : observedBlock ≠ storedBlock)
    (storedEquation :
      memory.store chunk storedBlock offset value = some stored) :
    memory.AgreesAt stored observedBlock := by
  obtain rfl := State.eq_of_store storedEquation
  exact
    {
      contents := by
        simp [different]
      currentPermission := rfl
      maximumPermission := rfl
    }

/--
A successful byte store to `storedBlock` leaves every other block unchanged: the memories agree
there.
-/
theorem State.storeBytes_agreesAt_of_ne
    {memory stored : State}
    {storedBlock observedBlock : Block}
    {offset : Int}
    {cells : List MemValue}
    (different : observedBlock ≠ storedBlock)
    (storedEquation :
      memory.storeBytes storedBlock offset cells = some stored) :
    memory.AgreesAt stored observedBlock := by
  obtain rfl := State.eq_of_storeBytes storedEquation
  exact
    {
      contents := by
        simp [different]
      currentPermission := rfl
      maximumPermission := rfl
    }

/--
Loading the exact location of a successful typed store returns the decoded
stored representation.
-/
theorem State.load_store_same
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored) :
    stored.load chunk block offset =
      some (decode chunk (encode chunk value)) := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · rename_i writable
    simp only [Option.some.injEq] at storedEquation
    subst stored
    have readable :
        memory.validAccess chunk block offset .readable = true :=
      memory.validAccess_readable_of_writable
        chunk block offset writable
    change
      (if memory.validAccess chunk block offset .readable then
          some
            (decode chunk
              (getCells
                (updateBlock memory.contents block
                  (setCells (encode chunk value) offset
                    (memory.contents block))
                  block)
                offset (chunkSize chunk)))
        else
          none) =
        some (decode chunk (encode chunk value))
    rw [ite_eq_left readable]
    rw [updateBlock_same]
    rw [← encode_length chunk value]
    rw [getCells_setCells]
  · contradiction

/--
A successful typed store leaves a disjoint typed load unchanged, including
when both accesses are in the same memory block.
-/
theorem State.load_store_other_same_block
    {memory stored : State}
    {assignedChunk readChunk : Clight.MemoryChunk}
    {block : Block}
    {assignedOffset readOffset : Int}
    {assignedValue : Value}
    (storedEquation :
      memory.store assignedChunk block assignedOffset assignedValue =
        some stored)
    (disjoint :
      assignedOffset + Int.ofNat (chunkSize assignedChunk) ≤ readOffset ∨
      readOffset + Int.ofNat (chunkSize readChunk) ≤ assignedOffset) :
    stored.load readChunk block readOffset =
      memory.load readChunk block readOffset := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · simp only [Option.some.injEq] at storedEquation
    subst stored
    have validAccessUnchanged :
        ({
          memory with
          contents :=
            updateBlock memory.contents block
              (setCells (encode assignedChunk assignedValue)
                assignedOffset (memory.contents block))
        } : State).validAccess
            readChunk block readOffset .readable =
          memory.validAccess
            readChunk block readOffset .readable := by
      rfl
    simp only [State.load]
    rw [validAccessUnchanged]
    rw [updateBlock_same]
    by_cases readable :
        memory.validAccess readChunk block readOffset .readable =
          true
    · rw [ite_eq_left readable, ite_eq_left readable]
      congr 2
      rcases disjoint with writeBefore | readBefore
      · apply getCells_setCells_of_write_before
        simpa only [encode_length] using writeBefore
      · apply getCells_setCells_of_read_before
        exact readBefore
    · rw [ite_eq_right readable, ite_eq_right readable]
  · contradiction

/--
Every successful Clight location assignment ends in a concrete store to the
selected destination block.
-/
theorem assignLocation_store_or_storeBytes
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assignedMemory : State}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (assignedEquation :
      assignLocation composites type memory assignedBlock
          assignedOffset assignedBitfield assignedValue =
        some assignedMemory) :
    (∃ chunk offset storedValue,
        memory.store chunk assignedBlock offset storedValue =
          some assignedMemory) ∨
      (∃ offset cells,
        memory.storeBytes assignedBlock offset cells =
          some assignedMemory) := by
  cases assignedBitfield with
  | full =>
      cases accessEquation : accessMode type with
      | byValue chunk =>
          simp only [assignLocation, State.storePointer_eq, accessEquation] at assignedEquation
          exact
            Or.inl
              ⟨chunk, Int.ofNat assignedOffset.toNat,
                assignedValue, assignedEquation⟩
      | byReference =>
          simp [assignLocation, accessEquation] at assignedEquation
      | byCopy =>
          cases assignedValue with
          | pointer sourceBlock sourceOffset =>
              simp only [assignLocation, accessEquation] at assignedEquation
              split at assignedEquation
              · rename_i copyValid
                cases loadedEquation :
                    memory.loadBytes sourceBlock
                      (Int.ofNat sourceOffset.toNat)
                      (sizeOf composites type) with
                | none =>
                    rw [loadedEquation] at assignedEquation
                    contradiction
                | some cells =>
                    rw [loadedEquation] at assignedEquation
                    exact
                      Or.inr
                        ⟨Int.ofNat assignedOffset.toNat, cells,
                          assignedEquation⟩
              · contradiction
          | _ =>
              simp [assignLocation, accessEquation] at assignedEquation
      | byNothing =>
          simp [assignLocation, accessEquation] at assignedEquation
  | bits size signedness position width =>
      cases type with
      | int valueSize valueSignedness attributes =>
          cases assignedValue with
          | int inserted =>
              simp only [assignLocation, State.loadPointer_eq,
                State.storePointer_eq] at assignedEquation
              split at assignedEquation
              · rename_i rangeValid
                cases loadedEquation :
                    memory.load (bitfieldCarrierChunk size)
                      assignedBlock
                      (Int.ofNat assignedOffset.toNat) with
                | none =>
                    rw [loadedEquation] at assignedEquation
                    contradiction
                | some loaded =>
                    cases loaded with
                    | int carrier =>
                        rw [loadedEquation] at assignedEquation
                        exact
                          Or.inl
                            ⟨bitfieldCarrierChunk size,
                              Int.ofNat assignedOffset.toNat,
                              .int
                                (insertBitfield position width carrier
                                  inserted),
                              assignedEquation⟩
                    | _ =>
                        rw [loadedEquation] at assignedEquation
                        contradiction
              · contradiction
          | _ =>
              simp [assignLocation] at assignedEquation
      | _ =>
          simp [assignLocation] at assignedEquation

/--
A successful `assignLocation` to `assignedBlock` leaves every other block unchanged: the memories
agree there.
-/
theorem assignLocation_agreesAt_of_ne
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assignedMemory : State}
    {assignedBlock observedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (different : observedBlock ≠ assignedBlock)
    (assignedEquation :
      assignLocation composites type memory assignedBlock
          assignedOffset assignedBitfield assignedValue =
        some assignedMemory) :
    memory.AgreesAt assignedMemory observedBlock := by
  rcases assignLocation_store_or_storeBytes assignedEquation with
    ⟨chunk, offset, storedValue, storedEquation⟩ |
      ⟨offset, cells, storedEquation⟩
  · exact
      State.store_agreesAt_of_ne different storedEquation
  · exact
      State.storeBytes_agreesAt_of_ne different storedEquation

/--
Memories that agree at `block` give the same `dereferenceLocation` results at `block`, for every
type, offset and bit-field selector.
-/
theorem State.AgreesAt.dereferenceLocation
    {left right : State}
    {block : Block}
    (agreement : left.AgreesAt right block)
    (type : Clight.CType)
    (offset : Offset)
    (bitfield : Bitfield) :
    dereferenceLocation type left block offset bitfield =
      dereferenceLocation type right block offset bitfield := by
  cases bitfield with
  | full =>
      cases accessEquation : accessMode type with
      | byValue chunk =>
          simpa only [
            CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation,
            State.loadPointer_eq, accessEquation
          ] using
            agreement.load chunk (Int.ofNat offset.toNat)
      | byReference =>
          simp only [
            CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation,
            accessEquation
          ]
      | byCopy =>
          simp only [
            CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation,
            accessEquation
          ]
      | byNothing =>
          simp only [
            CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation,
            accessEquation
          ]
  | bits size signedness position width =>
      cases type with
      | int valueSize valueSignedness attributes =>
          simp only [
            CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation,
            State.loadPointer_eq
          ]
          rw [agreement.load]
      | _ =>
          rfl

/--
A successful concrete assignment preserves every dereference in a distinct
memory block.
-/
theorem assign_preserves_other_dereference
    {composites : CompositeEnvironment}
    {assignedType readType : Clight.CType}
    {memory assignedMemory : State}
    {assignedBlock readBlock : Block}
    {assignedOffset readOffset : Offset}
    {assignedBitfield readBitfield : Bitfield}
    {assignedValue readValue : Value}
    (different : assignedBlock ≠ readBlock)
    (assignment :
      assign composites assignedType memory assignedBlock
          assignedOffset assignedBitfield assignedValue
          assignedMemory)
    (read :
      dereference readType memory readBlock readOffset
          readBitfield readValue) :
    dereference readType assignedMemory readBlock readOffset
        readBitfield readValue := by
  have agreement :
      memory.AgreesAt assignedMemory readBlock :=
    assignLocation_agreesAt_of_ne different.symm assignment
  unfold dereference at read ⊢
  rw [← agreement.dereferenceLocation]
  exact read

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete allocation properties

Allocation installs freeable permissions throughout the requested interval,
advances the block frontier, and leaves every earlier block unchanged.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Allocation agrees with the original memory at every non-fresh block. -/
theorem State.allocate_agreesAt_of_ne
    (memory : State)
    (low high : Int)
    (block : Block)
    (different : block ≠ memory.nextBlock) :
    memory.AgreesAt (memory.allocate low high).1 block where
  contents := by
    simp [State.allocate, updateBlock, different]
  currentPermission := by
    simp [State.allocate, updateBlock, different]
  maximumPermission := by
    simp [State.allocate, updateBlock, different]

/-- Allocation preserves every typed-access decision on a non-fresh block. -/
theorem State.allocate_validAccess_of_ne
    (memory : State)
    (low high : Int)
    (block : Block)
    (different : block ≠ memory.nextBlock)
    (chunk : Clight.MemoryChunk)
    (offset : Int)
    (requested : Permission) :
    (memory.allocate low high).1.validAccess
        chunk block offset requested =
      memory.validAccess chunk block offset requested :=
  (memory.allocate_agreesAt_of_ne low high block different).symm.validAccess
    chunk offset requested

/-- The block returned by allocation is valid in the resulting memory. -/
theorem State.allocate_validBlock_new
    (memory : State)
    (low high : Int) :
    (memory.allocate low high).1.validBlock
      (memory.allocate low high).2 := by
  simp only [State.validBlock, State.allocate, FrontendHelpers.positiveSucc_toNat]
  omega

/-- Every previously valid block remains valid after allocation. -/
theorem State.allocate_validBlock_of_valid
    (memory : State)
    (low high : Int)
    (block : Block)
    (valid : memory.validBlock block) :
    (memory.allocate low high).1.validBlock block := by
  simp only [State.validBlock, State.allocate,
    FrontendHelpers.positiveSucc_toNat] at valid ⊢
  omega

/-- A previously valid block differs from the fresh allocation block. -/
theorem State.validBlock_ne_nextBlock
    (memory : State)
    (block : Block)
    (valid : memory.validBlock block) :
    block ≠ memory.nextBlock := by
  intro equal
  subst block
  simp [State.validBlock] at valid

/--
Allocation on `[low, high)` grants every requested permission throughout the
complete fresh block interval. When `high < low` the interval is empty and the
query is vacuously true.
-/
theorem State.allocate_rangePermission
    (memory : State)
    (low high : Int)
    (requested : Permission) :
    (memory.allocate low high).1.rangePermission
        .current (memory.allocate low high).2 low high requested =
      true := by
  by_cases ordered : low ≤ high
  · apply
      ((memory.allocate low high).1.rangePermission_eq_true_iff
        .current (memory.allocate low high).2 low high requested
        ordered).mpr
    intro current lower upper
    simp [State.hasPermission, State.permissionAt, State.allocate,
      updateBlock, lower, upper]
  · unfold State.rangePermission
    have emptyCount :
        (high - low).toNat = 0 := by
      omega
    rw [emptyCount]
    rfl

/--
Allocation on `[low, high)` grants every requested permission to a naturally
aligned chunk whose complete byte range lies inside that interval.
-/
theorem State.allocate_validAccess
    (memory : State)
    (low high : Int)
    (chunk : Clight.MemoryChunk)
    (offset : Int)
    (requested : Permission)
    (lower : low ≤ offset)
    (inside :
      offset + Int.ofNat (chunkSize chunk) ≤ high)
    (alignment :
      aligned chunk offset = true) :
    (memory.allocate low high).1.validAccess
      chunk (memory.allocate low high).2 offset requested =
      true := by
  simp only [State.validAccess, Bool.and_eq_true]
  constructor
  · have sizeNonnegative :
        0 ≤ Int.ofNat (chunkSize chunk) :=
      Int.natCast_nonneg _
    have ordered :
        low ≤ high := by
      omega
    exact
      (memory.allocate low high).1.rangePermission_of_subrange
        .current (memory.allocate low high).2
        low high offset
        (offset + Int.ofNat (chunkSize chunk))
        requested (memory.allocate_rangePermission low high requested)
        ordered lower inside (by omega)
  · exact alignment

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete free and free-list properties

This module proves the locality and existence facts for the executable
CompCert 3.18 `Mem.free` and `Mem.free_list` mirrors. Freeing a local interval
changes only that block's permission maps, and a list of individually freeable
ranges in pairwise distinct blocks can be freed sequentially.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A freeable interval determines one successful concrete `free`. -/
theorem State.free_exists_of_rangePermission
    (memory : State)
    (block : Block)
    (low high : Int)
    (available :
      memory.rangePermission .current block low high .freeable = true) :
    ∃ freed,
      memory.free block low high = some freed := by
  refine
    ⟨{
        memory with
        currentPermission :=
          clearRange memory.currentPermission block low high
        maximumPermission :=
          clearRange memory.maximumPermission block low high
      }, ?_⟩
  simp [State.free, available]

/-- Freeing one interval leaves every different block unchanged. -/
theorem State.free_agreesAt_of_ne
    {memory freed : State}
    {freedBlock observedBlock : Block}
    {low high : Int}
    (different : observedBlock ≠ freedBlock)
    (freedEquation :
      memory.free freedBlock low high = some freed) :
    memory.AgreesAt freed observedBlock := by
  simp only [State.free] at freedEquation
  split at freedEquation
  · simp only [Option.some.injEq] at freedEquation
    subst freed
    exact
      {
        contents := rfl
        currentPermission := by
          funext offset
          simp [clearRange, different]
        maximumPermission := by
          funext offset
          simp [clearRange, different]
      }
  · contradiction

/-- A successful free does not change the allocation frontier. -/
theorem State.nextBlock_free
    {memory freed : State}
    {block : Block}
    {low high : Int}
    (freedEquation :
      memory.free block low high = some freed) :
    freed.nextBlock = memory.nextBlock := by
  simp only [State.free] at freedEquation
  split at freedEquation
  · simp only [Option.some.injEq] at freedEquation
    subst freed
    rfl
  · contradiction

/--
Sequentially freeing ranges whose blocks all differ from an observed block
preserves that observed block.
-/
theorem State.freeList_agreesAt_of_blocks_ne
    {memory freed : State}
    {ranges : List (Block × Int × Int)}
    {observedBlock : Block}
    (different :
      ∀ range ∈ ranges, observedBlock ≠ range.1)
    (freedEquation :
      memory.freeList ranges = some freed) :
    memory.AgreesAt freed observedBlock := by
  induction ranges generalizing memory with
  | nil =>
      simp only [State.freeList, Option.some.injEq] at freedEquation
      subst freed
      exact State.AgreesAt.refl memory observedBlock
  | cons range ranges inductionHypothesis =>
      obtain ⟨block, low, high⟩ := range
      simp only [State.freeList] at freedEquation
      cases freeEquation :
          memory.free block low high with
      | none =>
          rw [freeEquation] at freedEquation
          contradiction
      | some afterHead =>
          rw [freeEquation] at freedEquation
          have headDifferent :
              observedBlock ≠ block :=
            different (block, low, high) (by simp)
          have tailDifferent :
              ∀ range ∈ ranges,
                observedBlock ≠ range.1 := by
            intro tailRange member
            exact different tailRange (by simp [member])
          exact
            (memory.free_agreesAt_of_ne
              headDifferent freeEquation).trans
              (inductionHypothesis tailDifferent freedEquation)

/-- A successful `free_list` does not change the allocation frontier. -/
theorem State.nextBlock_freeList
    {memory freed : State}
    {ranges : List (Block × Int × Int)}
    (freedEquation :
      memory.freeList ranges = some freed) :
    freed.nextBlock = memory.nextBlock := by
  induction ranges generalizing memory with
  | nil =>
      simp only [State.freeList, Option.some.injEq] at freedEquation
      subst freed
      rfl
  | cons range ranges inductionHypothesis =>
      obtain ⟨block, low, high⟩ := range
      simp only [State.freeList] at freedEquation
      cases freeEquation :
          memory.free block low high with
      | none =>
          rw [freeEquation] at freedEquation
          contradiction
      | some afterHead =>
          rw [freeEquation] at freedEquation
          exact
            (inductionHypothesis freedEquation).trans
              (memory.nextBlock_free freeEquation)

/--
A list of ranges in pairwise distinct blocks can be freed sequentially whenever
every range is initially freeable.
-/
theorem State.freeList_exists_of_rangePermissions
    (memory : State)
    (ranges : List (Block × Int × Int))
    (blocksNodup :
      (ranges.map fun range => range.1).Nodup)
    (available :
      ∀ range ∈ ranges,
        memory.rangePermission .current range.1
            range.2.1 range.2.2 .freeable =
          true) :
    ∃ freed,
      memory.freeList ranges = some freed := by
  induction ranges generalizing memory with
  | nil =>
      exact ⟨memory, rfl⟩
  | cons range ranges inductionHypothesis =>
      obtain ⟨block, low, high⟩ := range
      simp only [List.map_cons, List.nodup_cons] at blocksNodup
      have headAvailable :
          memory.rangePermission .current block low high .freeable =
            true :=
        available (block, low, high) (by simp)
      obtain ⟨afterHead, freeEquation⟩ :=
        memory.free_exists_of_rangePermission
          block low high headAvailable
      have tailAvailable :
          ∀ range ∈ ranges,
            afterHead.rangePermission .current range.1
                range.2.1 range.2.2 .freeable =
              true := by
        intro tailRange member
        have blockDifferent :
            tailRange.1 ≠ block := by
          intro equal
          apply blocksNodup.1
          exact
            (List.mem_map.mpr
              ⟨tailRange, member, equal⟩)
        have agreement :
            memory.AgreesAt afterHead tailRange.1 :=
          memory.free_agreesAt_of_ne
            blockDifferent freeEquation
        rw [← agreement.rangePermission]
        exact available tailRange (by simp [member])
      obtain ⟨freed, tailEquation⟩ :=
        inductionHypothesis afterHead blocksNodup.2 tailAvailable
      refine ⟨freed, ?_⟩
      simp only [State.freeList]
      rw [freeEquation]
      exact tailEquation

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Preservation of pre-existing concrete blocks

Internal Clight calls allocate fresh local blocks, write their parameters, and
free those blocks on return. The allocation frontier advances, so the final
memory need not equal the caller memory. This module records the exact useful
property instead: every block valid in the earlier memory keeps its contents
and permissions, and remains valid in the later memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
A later memory preserves every block that was already valid in an earlier
memory. The frontier condition also proves that those blocks remain valid.
-/
structure State.PreservesExistingBlocks
    (earlier later : State) : Prop where
  frontierMonotone :
    earlier.nextBlock.toNat ≤ later.nextBlock.toNat
  agrees :
    ∀ block,
      earlier.validBlock block →
      earlier.AgreesAt later block

/-- Every concrete memory preserves its own existing blocks. -/
theorem State.PreservesExistingBlocks.refl
    (memory : State) :
    memory.PreservesExistingBlocks memory where
  frontierMonotone := Nat.le_refl _
  agrees := by
    intro block _
    exact State.AgreesAt.refl memory block

/-- A preserved block remains valid in the later memory. -/
theorem State.PreservesExistingBlocks.validBlock
    {earlier later : State}
    (preservation :
      earlier.PreservesExistingBlocks later)
    {block : Block}
    (valid : earlier.validBlock block) :
    later.validBlock block := by
  have frontier := preservation.frontierMonotone
  unfold State.validBlock at valid ⊢
  omega

/-- Preservation of existing blocks composes. -/
theorem State.PreservesExistingBlocks.trans
    {first second third : State}
    (firstSecond :
      first.PreservesExistingBlocks second)
    (secondThird :
      second.PreservesExistingBlocks third) :
    first.PreservesExistingBlocks third where
  frontierMonotone :=
    Nat.le_trans firstSecond.frontierMonotone
      secondThird.frontierMonotone
  agrees := by
    intro block valid
    exact
      (firstSecond.agrees block valid).trans
        (secondThird.agrees block
          (firstSecond.validBlock valid))

/-- Transfer a permission query on one pre-existing block. -/
theorem State.PreservesExistingBlocks.rangePermission
    {earlier later : State}
    (preservation :
      earlier.PreservesExistingBlocks later)
    {block : Block}
    (valid : earlier.validBlock block)
    (kind : PermissionKind)
    (low high : Int)
    (requested : Permission) :
    earlier.rangePermission kind block low high requested =
      later.rangePermission kind block low high requested :=
  (preservation.agrees block valid).rangePermission
    kind low high requested

/-- Transfer a typed load on one pre-existing block. -/
theorem State.PreservesExistingBlocks.load
    {earlier later : State}
    (preservation :
      earlier.PreservesExistingBlocks later)
    {block : Block}
    (valid : earlier.validBlock block)
    (chunk : Clight.MemoryChunk)
    (offset : Int) :
    earlier.load chunk block offset =
      later.load chunk block offset :=
  (preservation.agrees block valid).load chunk offset

/-- Transfer a raw byte-range load on one pre-existing block. -/
theorem State.PreservesExistingBlocks.loadBytes
    {earlier later : State}
    (preservation :
      earlier.PreservesExistingBlocks later)
    {block : Block}
    (valid : earlier.validBlock block)
    (offset count : Int) :
    earlier.loadBytes block offset count =
      later.loadBytes block offset count :=
  (preservation.agrees block valid).loadBytes offset count

/-- Transfer a Clight dereference on one pre-existing block. -/
theorem State.PreservesExistingBlocks.dereferenceLocation
    {earlier later : State}
    (preservation :
      earlier.PreservesExistingBlocks later)
    {block : Block}
    (valid : earlier.validBlock block)
    (type : Clight.CType)
    (offset : Offset)
    (bitfield : Bitfield) :
    Memory.dereferenceLocation type earlier block offset bitfield =
      Memory.dereferenceLocation type later block offset bitfield :=
  (preservation.agrees block valid).dereferenceLocation
    type offset bitfield

/-- One allocation preserves all blocks that existed before it. -/
theorem State.PreservesExistingBlocks.allocate
    {earlier current : State}
    (preservation :
      earlier.PreservesExistingBlocks current)
    (low high : Int) :
    earlier.PreservesExistingBlocks
      (current.allocate low high).1 where
  frontierMonotone := by
    have monotone := preservation.frontierMonotone
    simp only [State.allocate,
      FrontendHelpers.positiveSucc_toNat]
    omega
  agrees := by
    intro block valid
    have currentValid :
        current.validBlock block :=
      preservation.validBlock valid
    exact
      (preservation.agrees block valid).trans
        (current.allocate_agreesAt_of_ne low high block
          (current.validBlock_ne_nextBlock block currentValid))

/-- A successful typed store leaves the allocation frontier unchanged. -/
theorem State.nextBlock_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored) :
    stored.nextBlock = memory.nextBlock := by
  obtain rfl := State.eq_of_store storedEquation
  rfl

/-- A successful byte store leaves the allocation frontier unchanged. -/
theorem State.nextBlock_storeBytes
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {cells : List MemValue}
    (storedEquation :
      memory.storeBytes block offset cells = some stored) :
    stored.nextBlock = memory.nextBlock := by
  obtain rfl := State.eq_of_storeBytes storedEquation
  rfl

/--
A successful typed store to a block that was not valid in the earlier memory
preserves every earlier block.
-/
theorem State.PreservesExistingBlocks.store
    {earlier memory stored : State}
    {chunk : Clight.MemoryChunk}
    {storedBlock : Block}
    {offset : Int}
    {value : Value}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (storedFresh :
      ¬ earlier.validBlock storedBlock)
    (storedEquation :
      memory.store chunk storedBlock offset value = some stored) :
    earlier.PreservesExistingBlocks stored where
  frontierMonotone := by
    rw [State.nextBlock_store storedEquation]
    exact preservation.frontierMonotone
  agrees := by
    intro block valid
    have different :
        block ≠ storedBlock := by
      intro equal
      subst block
      exact storedFresh valid
    exact
      (preservation.agrees block valid).trans
        (State.store_agreesAt_of_ne different storedEquation)

/-- A successful Clight assignment leaves the allocation frontier unchanged. -/
theorem nextBlock_assignLocation
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assignedMemory : State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (assignment :
      assignLocation composites type memory block offset
          bitfield value =
        some assignedMemory) :
    assignedMemory.nextBlock = memory.nextBlock := by
  rcases assignLocation_store_or_storeBytes assignment with
    ⟨chunk, storedOffset, storedValue, storedEquation⟩ |
      ⟨storedOffset, cells, storedEquation⟩
  · exact State.nextBlock_store storedEquation
  · exact State.nextBlock_storeBytes storedEquation

/--
Assigning to a block that was not valid in the earlier memory preserves every
block that was valid there.
-/
theorem State.PreservesExistingBlocks.assignLocation
    {composites : CompositeEnvironment}
    {earlier memory assignedMemory : State}
    {type : Clight.CType}
    {assignedBlock : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (assignedFresh :
      ¬ earlier.validBlock assignedBlock)
    (assignment :
      assignLocation composites type memory assignedBlock
          offset bitfield value =
        some assignedMemory) :
    earlier.PreservesExistingBlocks assignedMemory where
  frontierMonotone := by
    rw [nextBlock_assignLocation assignment]
    exact preservation.frontierMonotone
  agrees := by
    intro block valid
    have different :
        block ≠ assignedBlock := by
      intro equal
      subst block
      exact assignedFresh valid
    exact
      (preservation.agrees block valid).trans
        (assignLocation_agreesAt_of_ne different assignment)

/--
Freeing a list whose blocks were not valid in the earlier memory preserves
every block that was valid there.
-/
theorem State.PreservesExistingBlocks.freeList
    {earlier memory freed : State}
    {ranges : List (Block × Int × Int)}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (rangesFresh :
      ∀ range ∈ ranges,
        ¬ earlier.validBlock range.1)
    (freedEquation :
      memory.freeList ranges = some freed) :
    earlier.PreservesExistingBlocks freed where
  frontierMonotone := by
    rw [memory.nextBlock_freeList freedEquation]
    exact preservation.frontierMonotone
  agrees := by
    intro block valid
    have different :
        ∀ range ∈ ranges,
          block ≠ range.1 := by
      intro range member equal
      subst block
      exact rangesFresh range member valid
    exact
      (preservation.agrees block valid).trans
        (memory.freeList_agreesAt_of_blocks_ne
          different freedEquation)

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Typed scalar readback

Canonical CompCert scalar values survive the exact encode/decode operation
selected by their Clight access mode.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The low byte of a word, written as one cell and read back, is the word zero-extended from 8 bits. -/
theorem word_after_one_byte
    (bits : UInt32) :
    UInt32.ofNat
        (natOfBytes (bytesOfNat 1 bits.toNat)) =
      Word32.cast .i8 .unsigned bits := by
  rw [natOfBytes_bytesOfNat]
  apply UInt32.toNat.inj
  simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]

/--
Casting to an 8-bit type of either signedness gives the same result on a word and on its low byte
written and read back.
-/
theorem cast_after_one_byte
    (signedness : Clight.Signedness)
    (bits : UInt32) :
    Word32.cast .i8 signedness
        (UInt32.ofNat
          (natOfBytes (bytesOfNat 1 bits.toNat))) =
      Word32.cast .i8 signedness bits := by
  rw [word_after_one_byte]
  cases signedness <;>
    simp [Word32.cast, Word32.ofBits, FixedWidth.signExtend,
      FixedWidth.zeroExtend] <;>
    simp [BitVec.setWidth_signExtend_of_le]

/--
The two low bytes of a word, written as two cells and read back, are the word zero-extended from
16 bits.
-/
theorem word_after_two_bytes
    (bits : UInt32) :
    UInt32.ofNat
        (natOfBytes (bytesOfNat 2 bits.toNat)) =
      Word32.cast .i16 .unsigned bits := by
  rw [natOfBytes_bytesOfNat]
  apply UInt32.toNat.inj
  simp [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]

/--
Casting to a 16-bit type of either signedness gives the same result on a word and on its two low
bytes written and read back.
-/
theorem cast_after_two_bytes
    (signedness : Clight.Signedness)
    (bits : UInt32) :
    Word32.cast .i16 signedness
        (UInt32.ofNat
          (natOfBytes (bytesOfNat 2 bits.toNat))) =
      Word32.cast .i16 signedness bits := by
  rw [word_after_two_bytes]
  cases signedness <;>
    simp [Word32.cast, Word32.ofBits, FixedWidth.signExtend,
      FixedWidth.zeroExtend] <;>
    simp [BitVec.setWidth_signExtend_of_le]

/-- A word that `Word32.cast .ibool` leaves unchanged is 0 or 1. -/
theorem bool_canonical_cases
    (signedness : Clight.Signedness)
    (bits : UInt32)
    (canonical :
      Word32.cast .ibool signedness bits = bits) :
    bits = Word32.zero ∨ bits = Word32.one := by
  cases signedness <;>
    simp only [Word32.cast] at canonical <;>
    split at canonical
  all_goals
    first
    | exact Or.inl canonical.symm
    | exact Or.inr canonical.symm

/--
For a word that `Word32.cast .ibool` leaves unchanged, `loadResult .bool` of its low byte written
and read back is the word itself.
-/
theorem loadResult_bool_after_one_byte
    (signedness : Clight.Signedness)
    (bits : UInt32)
    (canonical :
      Word32.cast .ibool signedness bits = bits) :
    loadResult .bool
        (.int
          (UInt32.ofNat
            (natOfBytes (bytesOfNat 1 bits.toNat)))) =
      .int bits := by
  rw [word_after_one_byte]
  rcases bool_canonical_cases signedness bits canonical with
    zero | one
  · subst bits
    decide
  · subst bits
    decide

set_option maxHeartbeats 1000000 in
/--
Encoding and decoding a canonical value through the chunk selected for its
Clight type returns the same value.
-/
theorem decode_encode_of_canonical
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {value : Value}
    (accessEquation : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type value) :
    decode chunk (encode chunk value) = value := by
  cases type with
  | void =>
      simp [accessMode] at accessEquation
  | int size signedness attributes =>
      cases size <;> cases signedness <;>
        simp only [accessMode] at accessEquation <;>
        cases accessEquation <;> cases value <;>
        simp_all [Scalar.CanonicalFor, decode, encode, loadResult,
          cast_after_one_byte, cast_after_two_bytes]
      all_goals
        simpa [loadResult, word_after_one_byte] using
          loadResult_bool_after_one_byte
            _ _ canonical
  | long signedness attributes =>
      simp only [accessMode] at accessEquation
      cases accessEquation
      cases value <;>
        simp_all [Scalar.CanonicalFor, decode, encode, loadResult]
  | float size attributes =>
      cases size <;>
        simp only [accessMode] at accessEquation <;>
        cases accessEquation <;> cases value <;>
        simp_all [Scalar.CanonicalFor, decode, encode]
  | pointer pointee attributes =>
      simp only [accessMode] at accessEquation
      cases accessEquation
      cases value <;>
        simp_all [Scalar.CanonicalFor, decode, encode, loadResult]
  | array element length attributes =>
      simp [accessMode] at accessEquation
  | function arguments result convention =>
      simp [accessMode] at accessEquation
  | struct name attributes =>
      simp [accessMode] at accessEquation
  | union name attributes =>
      simp [accessMode] at accessEquation

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Scalar assignment readback

This module lifts the concrete byte-level scalar round trip to Clight's
location assignment and dereference operations.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/--
A successful full-field assignment of a canonical by-value scalar makes that
same value readable at the assigned Clight location.
-/
theorem assignLocation_readback_of_canonical
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {memory assignedMemory : State}
    {block : Block}
    {offset : Offset}
    {value : Value}
    (accessEquation : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type value)
    (assignment :
      assignLocation composites type memory block offset .full value =
        some assignedMemory) :
    dereferenceLocation type assignedMemory block offset .full =
      some value := by
  simp only [assignLocation, State.storePointer_eq, accessEquation] at assignment
  simp only [dereferenceLocation, State.loadPointer_eq, accessEquation]
  rw [State.load_store_same assignment]
  rw [decode_encode_of_canonical accessEquation canonical]

/--
Relational form of `assignLocation_readback_of_canonical`, matching the
operations exposed by the concrete Clight model.
-/
theorem assign_readback_of_canonical
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    {memory assignedMemory : State}
    {block : Block}
    {offset : Offset}
    {value : Value}
    (accessEquation : accessMode type = .byValue chunk)
    (canonical : Scalar.CanonicalFor type value)
    (assignment :
      assign composites type memory block offset .full value
        assignedMemory) :
    dereference type assignedMemory block offset .full value :=
  assignLocation_readback_of_canonical
    accessEquation canonical assignment

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Typed-store availability

Concrete CompCert stores change contents but preserve every permission map.
This module packages that fact as reusable existence and preservation
theorems for typed stores and full-field Clight assignments.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A successful typed store witnesses writable access at its destination. -/
theorem State.validAccess_of_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored) :
    memory.validAccess chunk block offset .writable = true := by
  simp only [State.store] at storedEquation
  split at storedEquation
  · assumption
  · contradiction

/-- Writable access is sufficient to construct a successful typed store. -/
theorem State.store_exists_of_validAccess
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Int)
    (value : Value)
    (valid :
      memory.validAccess chunk block offset .writable = true) :
    ∃ stored,
      memory.store chunk block offset value = some stored := by
  refine
    ⟨{
        memory with
        contents :=
          updateBlock memory.contents block
            (setCells (encode chunk value) offset
              (memory.contents block))
      }, ?_⟩
  simp [State.store, valid]

/-- Every successful typed store preserves every typed-access decision. -/
theorem State.validAccess_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored)
    (trackedChunk : Clight.MemoryChunk)
    (trackedBlock : Block)
    (trackedOffset : Int)
    (trackedPermission : Permission) :
    stored.validAccess trackedChunk trackedBlock trackedOffset
        trackedPermission =
      memory.validAccess trackedChunk trackedBlock trackedOffset
        trackedPermission := by
  obtain rfl := State.eq_of_store storedEquation
  rfl

/-- Every successful typed store preserves every range-permission query. -/
theorem State.rangePermission_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation :
      memory.store chunk block offset value = some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  obtain rfl := State.eq_of_store storedEquation
  rfl

/-- Every successful byte store preserves every range-permission query. -/
theorem State.rangePermission_storeBytes
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {cells : List MemValue}
    (storedEquation :
      memory.storeBytes block offset cells = some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  obtain rfl := State.eq_of_storeBytes storedEquation
  rfl

/-- Every successful Clight assignment preserves all permission queries. -/
theorem rangePermission_assignLocation
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assignedMemory : State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (assignment :
      assignLocation composites type memory block offset
          bitfield value =
        some assignedMemory)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    assignedMemory.rangePermission
        kind trackedBlock low high requested =
      memory.rangePermission
        kind trackedBlock low high requested := by
  rcases assignLocation_store_or_storeBytes assignment with
    ⟨chunk, storedOffset, storedValue, storedEquation⟩ |
      ⟨storedOffset, cells, storedEquation⟩
  · exact
      State.rangePermission_store storedEquation
        kind trackedBlock low high requested
  · exact
      State.rangePermission_storeBytes storedEquation
        kind trackedBlock low high requested

/-- Every successful Clight assignment preserves typed-access decisions. -/
theorem validAccess_assignLocation
    {composites : CompositeEnvironment}
    {type : Clight.CType}
    {memory assignedMemory : State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {value : Value}
    (assignment :
      assignLocation composites type memory block offset
          bitfield value =
        some assignedMemory)
    (chunk : Clight.MemoryChunk)
    (trackedBlock : Block)
    (trackedOffset : Int)
    (requested : Permission) :
    assignedMemory.validAccess
        chunk trackedBlock trackedOffset requested =
      memory.validAccess
        chunk trackedBlock trackedOffset requested := by
  simp only [State.validAccess]
  rw [rangePermission_assignLocation assignment]

/--
Any typed store that was possible before another successful typed store
remains possible afterward.
-/
theorem State.store_available_preserved
    {memory assignedMemory : State}
    {assignedChunk : Clight.MemoryChunk}
    {assignedBlock : Block}
    {assignedOffset : Int}
    {assignedValue : Value}
    (assignment :
      memory.store assignedChunk assignedBlock assignedOffset
          assignedValue =
        some assignedMemory)
    {trackedChunk : Clight.MemoryChunk}
    {trackedBlock : Block}
    {trackedOffset : Int}
    {trackedValue : Value}
    (available :
      ∃ stored,
        memory.store trackedChunk trackedBlock trackedOffset
            trackedValue =
          some stored) :
    ∃ stored,
      assignedMemory.store trackedChunk trackedBlock trackedOffset
          trackedValue =
        some stored := by
  obtain ⟨probeMemory, probe⟩ := available
  have validBefore :
      memory.validAccess trackedChunk trackedBlock trackedOffset
          .writable =
        true :=
    State.validAccess_of_store probe
  have validAfter :
      assignedMemory.validAccess trackedChunk trackedBlock trackedOffset
          .writable =
        true := by
    rw [State.validAccess_store assignment]
    exact validBefore
  exact
    assignedMemory.store_exists_of_validAccess
      trackedChunk trackedBlock trackedOffset trackedValue validAfter

/--
A successful full-field by-value assignment preserves availability of every
other full-field by-value assignment, including assignments in the same block.
-/
theorem assign_available_preserved
    {composites : CompositeEnvironment}
    {assignedType trackedType : Clight.CType}
    {assignedChunk trackedChunk : Clight.MemoryChunk}
    {memory assignedMemory : State}
    {assignedBlock trackedBlock : Block}
    {assignedOffset trackedOffset : Offset}
    {assignedValue trackedValue : Value}
    (assignedAccess :
      accessMode assignedType = .byValue assignedChunk)
    (trackedAccess :
      accessMode trackedType = .byValue trackedChunk)
    (assignment :
      assign composites assignedType memory assignedBlock assignedOffset
          .full assignedValue assignedMemory)
    (available :
      ∃ stored,
        assign composites trackedType memory trackedBlock trackedOffset
          .full trackedValue stored) :
    ∃ stored,
      assign composites trackedType assignedMemory trackedBlock trackedOffset
        .full trackedValue stored := by
  change
    assignLocation composites assignedType memory assignedBlock
        assignedOffset .full assignedValue =
      some assignedMemory at assignment
  simp only [assignLocation, State.storePointer_eq, assignedAccess] at assignment
  obtain ⟨stored, storedEquation⟩ := available
  change
    assignLocation composites trackedType memory trackedBlock
        trackedOffset .full trackedValue =
      some stored at storedEquation
  simp only [assignLocation, State.storePointer_eq, trackedAccess] at storedEquation
  obtain ⟨preserved, preservedEquation⟩ :=
    State.store_available_preserved assignment
      ⟨stored, storedEquation⟩
  refine ⟨preserved, ?_⟩
  change
    assignLocation composites trackedType assignedMemory trackedBlock
        trackedOffset .full trackedValue =
      some preserved
  simpa only [assignLocation, State.storePointer_eq, trackedAccess] using preservedEquation

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## `malloc` and `free`

The facts about `State.malloc` (CompCert 3.18 `extcall_malloc_sem`) that the
runtime allocation images use: it succeeds for every nonnegative size, creates
exactly one block, preserves the existing blocks, has the permissions of the
bare allocation on `[-8, size)` and holds the size word at offset `-8`. The
facts about `State.mallocFree` (`extcall_free_sem`): a successful one is a
`free` of offsets `-8` to the size word, so it keeps the frontier and every
other block, and on a size word `size` it is the `free` of offsets `-8` to `size`.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A successful typed store leaves every current permission unchanged. -/
theorem State.currentPermission_store
    {memory stored : State}
    {chunk : Clight.MemoryChunk}
    {block : Block}
    {offset : Int}
    {value : Value}
    (storedEquation : memory.store chunk block offset value = some stored) :
    stored.currentPermission = memory.currentPermission := by
  obtain rfl := State.eq_of_store storedEquation
  rfl

/-- `State.malloc` succeeds for every nonnegative size. -/
theorem State.malloc_exists
    (memory : State) (size : Int) (nonnegative : 0 ≤ size) :
    ∃ allocated, memory.malloc size = some allocated :=
  (memory.allocate (-8) size).1.store_exists_of_validAccess .int64
    memory.nextBlock (-8) _
    (memory.allocate_validAccess (-8) size .int64 (-8) .writable
      (Int.le_refl _) (by simp [chunkSize]; omega) (by decide))

/-- `State.malloc` advances the allocation frontier exactly once. -/
theorem State.nextBlock_malloc
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated) :
    allocated.nextBlock = FrontendHelpers.positiveSucc memory.nextBlock := by
  rw [State.nextBlock_store mallocEquation]
  rfl

/-- `State.malloc` preserves every block that existed before. -/
theorem State.malloc_preservesExistingBlocks
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated) :
    memory.PreservesExistingBlocks allocated :=
  ((State.PreservesExistingBlocks.refl memory).allocate (-8) size).store
    (by simp [State.validBlock]) mallocEquation

/-- `State.malloc` has the access permissions of the bare allocation on `[-8, size)`. -/
theorem State.validAccess_malloc
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated)
    (chunk : Clight.MemoryChunk) (block : Block) (offset : Int)
    (permission : Permission) :
    allocated.validAccess chunk block offset permission =
      (memory.allocate (-8) size).1.validAccess chunk block offset
        permission :=
  State.validAccess_store mallocEquation chunk block offset permission

/-- `State.malloc` has the current permissions of the bare allocation on `[-8, size)`. -/
theorem State.currentPermission_malloc
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated) :
    allocated.currentPermission =
      (memory.allocate (-8) size).1.currentPermission :=
  State.currentPermission_store mallocEquation

/-- The block of a successful `State.malloc memory size` holds the size word `size` at offset
`-8`. -/
theorem State.load_malloc
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated) :
    allocated.load .int64 memory.nextBlock (-8) =
      some (.long (Offset.ofInt size)) := by
  rw [State.load_store_same mallocEquation,
    decode_encode_of_canonical (type := .long .unsigned Clight.noAttr)
      (value := .long (Offset.ofInt size)) (by rfl) trivial]

/-- A successful `State.mallocFree` loaded a size word `size` at offset `-8` and freed offsets
`-8` to `size`. -/
theorem State.mallocFree_eq_some
    {memory freed : State} {block : Block}
    (freeing : memory.mallocFree block = some freed) :
    ∃ size : UInt64,
      memory.load .int64 block (-8) = some (.long size) ∧
        memory.free block (-8) (Int.ofNat size.toNat) = some freed := by
  unfold State.mallocFree at freeing
  split at freeing
  · rename_i size word
    exact ⟨size, word, freeing⟩
  · contradiction

/-- On a size word `size` at offset `-8`, `State.mallocFree` is the `free` of offsets `-8` to
`size`. -/
theorem State.mallocFree_eq_free
    {memory : State} {block : Block} {size : UInt64}
    (word : memory.load .int64 block (-8) = some (.long size)) :
    memory.mallocFree block = memory.free block (-8) (Int.ofNat size.toNat) := by
  unfold State.mallocFree
  rw [word]

/-- On the size word `Offset.ofInt size` at offset `-8`, for `0 ≤ size < 2 ^ 64`,
`State.mallocFree` is the `free` of offsets `-8` to `size`. -/
theorem State.mallocFree_of_load
    {memory : State} {block : Block} {size : Int}
    (word : memory.load .int64 block (-8) = some (.long (Offset.ofInt size)))
    (nonnegative : 0 ≤ size) (fits : size < 2 ^ 64) :
    memory.mallocFree block = memory.free block (-8) size := by
  rw [State.mallocFree_eq_free word, Offset.intOfNat_toNat_ofInt nonnegative fits]

/--
Release after allocation, for every release path of the runtime model: CompCert's `free`
(`State.mallocFree`, `extcall_free_sem`) of a block that holds the size word `Offset.ofInt size`
at offset `-8`, which `State.malloc _ size` stores there (`State.load_malloc`), for
`0 ≤ size < 2 ^ 64`, and whose bytes `[-8, size)` are freeable, as `State.malloc` leaves them,
succeeds and gives back the same memory, with the same contents and frontier, except that the
current and maximal permissions of the block are removed on `[-8, size)`. `State.mallocFree_malloc`
is the instance right after `State.malloc`.
-/
theorem State.mallocFree_eq_clearRange
    {memory : State} {block : Block} {size : Int}
    (word : memory.load .int64 block (-8) = some (.long (Offset.ofInt size)))
    (nonnegative : 0 ≤ size) (fits : size < 2 ^ 64)
    (freeable : memory.rangePermission .current block (-8) size .freeable = true) :
    memory.mallocFree block =
      some { memory with
        currentPermission := clearRange memory.currentPermission block (-8) size
        maximumPermission := clearRange memory.maximumPermission block (-8) size } := by
  rw [State.mallocFree_of_load word nonnegative fits]
  unfold State.free
  rw [ite_eq_left freeable]

/-- `State.mallocFree` right after `State.malloc memory size`, for `0 ≤ size < 2 ^ 64`, gives back
the allocated memory with the permissions of the new block removed on `[-8, size)`. -/
theorem State.mallocFree_malloc
    {memory allocated : State} {size : Int}
    (mallocEquation : memory.malloc size = some allocated)
    (nonnegative : 0 ≤ size) (fits : size < 2 ^ 64) :
    allocated.mallocFree memory.nextBlock =
      some { allocated with
        currentPermission := clearRange allocated.currentPermission memory.nextBlock (-8) size
        maximumPermission :=
          clearRange allocated.maximumPermission memory.nextBlock (-8) size } :=
  State.mallocFree_eq_clearRange (State.load_malloc mallocEquation) nonnegative fits
    (by
      rw [State.rangePermission_store mallocEquation]
      exact memory.allocate_rangePermission (-8) size .freeable)

/-- A successful `State.mallocFree` keeps the allocation frontier. -/
theorem State.nextBlock_mallocFree
    {memory freed : State} {block : Block}
    (freeing : memory.mallocFree block = some freed) :
    freed.nextBlock = memory.nextBlock := by
  obtain ⟨_, _, freeEquation⟩ := State.mallocFree_eq_some freeing
  exact State.nextBlock_free freeEquation

/-- A successful `State.mallocFree` of `freedBlock` leaves every other block unchanged. -/
theorem State.mallocFree_agreesAt_of_ne
    {memory freed : State} {freedBlock observedBlock : Block}
    (different : observedBlock ≠ freedBlock)
    (freeing : memory.mallocFree freedBlock = some freed) :
    memory.AgreesAt freed observedBlock := by
  obtain ⟨_, _, freeEquation⟩ := State.mallocFree_eq_some freeing
  exact State.free_agreesAt_of_ne different freeEquation

end CertiLean.CompCert.V318.Concrete.Memory
