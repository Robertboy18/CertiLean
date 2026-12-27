/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas
public import CertiLean.CompCert.V318.Concrete.Model

/-!
# Properties of concrete global initialization

Facts about `init_mem` on the concrete model: each global definition allocates one
fresh block and leaves the allocation frontier otherwise unchanged, earlier blocks
are preserved through zero filling, initializer stores and permission restriction,
and correctly aligned initializer lists always initialize (CompCert's
`init_mem_exists`).
-/

@[expose] public section

/-!
## Preservation through concrete global initialization

Global initialization allocates one fresh block and performs all zeroing,
initializer stores, and permission restriction inside that block. This module
packages the resulting preservation fact for individual globals and complete
definition lists.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- Restricting permissions leaves every different block unchanged. -/
theorem State.dropPermission_agreesAt_of_ne
    {memory dropped : State}
    {restrictedBlock observedBlock : Block}
    {low high : Int}
    {permission : Permission}
    (different : observedBlock ≠ restrictedBlock)
    (droppedEquation :
      memory.dropPermission restrictedBlock low high permission =
        some dropped) :
    memory.AgreesAt dropped observedBlock := by
  simp only [State.dropPermission] at droppedEquation
  split at droppedEquation
  · simp only [Option.some.injEq] at droppedEquation
    subst dropped
    exact {
      contents := rfl
      currentPermission := by
        funext offset
        simp [different]
      maximumPermission := by
        funext offset
        simp [different]
    }
  · contradiction

section

variable {memory dropped : State} {block : Block} {low high : Int} {permission : Permission}

/-- A successful permission restriction keeps the memory contents and the allocation frontier. -/
theorem State.contents_nextBlock_dropPermission
    (droppedEquation :
      memory.dropPermission block low high permission = some dropped) :
    dropped.contents = memory.contents ∧ dropped.nextBlock = memory.nextBlock := by
  simp only [State.dropPermission] at droppedEquation
  split at droppedEquation
  · simp only [Option.some.injEq] at droppedEquation
    subst dropped
    exact ⟨rfl, rfl⟩
  · contradiction

/-- Restricting permissions does not change the allocation frontier. -/
theorem State.nextBlock_dropPermission
    (droppedEquation :
      memory.dropPermission block low high permission = some dropped) :
    dropped.nextBlock = memory.nextBlock :=
  (State.contents_nextBlock_dropPermission droppedEquation).2

/-- Permission restriction leaves the complete memory contents unchanged. -/
theorem dropPermission_contents
    (droppedEquation :
      memory.dropPermission block low high permission = some dropped) :
    dropped.contents = memory.contents :=
  (State.contents_nextBlock_dropPermission droppedEquation).1

end

/--
The exact interval restricted by `dropPermission` carries every permission
implied by the selected final permission.
-/
theorem dropPermission_rangePermission
    {memory dropped : State}
    {block : Block}
    {low high : Int}
    {permission requested : Permission}
    (droppedEquation :
      memory.dropPermission block low high permission = some dropped)
    (ordered : low ≤ high)
    (implies :
      permission.implies requested = true) :
    dropped.rangePermission .current block low high requested = true := by
  simp only [State.dropPermission] at droppedEquation
  split at droppedEquation
  · simp only [Option.some.injEq] at droppedEquation
    subst dropped
    apply
      (State.rangePermission_eq_true_iff
        _ .current block low high requested ordered).2
    intro offset lower upper
    simp [State.hasPermission, State.permissionAt, lower, upper, implies]
  · contradiction

/--
Permission restriction on a block that was not valid in an earlier memory
preserves every block from that earlier memory.
-/
theorem preservesExistingBlocks_dropPermission
    {earlier memory dropped : State}
    {block : Block}
    {low high : Int}
    {permission : Permission}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (fresh :
      ¬ earlier.validBlock block)
    (droppedEquation :
      memory.dropPermission block low high permission = some dropped) :
    earlier.PreservesExistingBlocks dropped where
  frontierMonotone := by
    rw [State.nextBlock_dropPermission droppedEquation]
    exact preservation.frontierMonotone
  agrees := by
    intro observed valid
    have different :
        observed ≠ block := by
      intro equal
      subst observed
      exact fresh valid
    exact
      (preservation.agrees observed valid).trans
        (State.dropPermission_agreesAt_of_ne
          different droppedEquation)

/-- A successful byte-at-a-time zero fill preserves all earlier blocks. -/
theorem storeZeroBytes_preservesExistingBlocks
    {earlier memory stored : State}
    {block : Block}
    {offset : Int}
    {count : Nat}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (fresh :
      ¬ earlier.validBlock block)
    (storedEquation :
      storeZeroBytes memory block offset count = some stored) :
    earlier.PreservesExistingBlocks stored := by
  induction count generalizing memory offset with
  | zero =>
      simp only [storeZeroBytes, Option.some.injEq] at storedEquation
      subst stored
      exact preservation
  | succ count inductionHypothesis =>
      simp only [storeZeroBytes] at storedEquation
      cases firstEquation :
          memory.store .int8Unsigned block offset (.int 0) with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          exact
            inductionHypothesis
              (preservation.store fresh firstEquation)
              storedEquation

/-- A successful integer-sized zero fill preserves all earlier blocks. -/
theorem storeZeros_preservesExistingBlocks
    {earlier memory stored : State}
    {block : Block}
    {offset count : Int}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (fresh :
      ¬ earlier.validBlock block)
    (storedEquation :
      storeZeros memory block offset count = some stored) :
    earlier.PreservesExistingBlocks stored :=
  storeZeroBytes_preservesExistingBlocks
    preservation fresh (by
      simpa only [storeZeros] using storedEquation)

/-- One successful initializer store preserves all earlier blocks. -/
theorem storeInitData_preservesExistingBlocks
    {environment : Environment}
    {earlier memory stored : State}
    {block : Block}
    {offset : Int}
    {initializer : Clight.InitData}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (fresh :
      ¬ earlier.validBlock block)
    (storedEquation :
      storeInitData environment memory block offset initializer =
        some stored) :
    earlier.PreservesExistingBlocks stored := by
  cases initializer with
  | int8 bits =>
      exact preservation.store fresh storedEquation
  | int16 bits =>
      exact preservation.store fresh storedEquation
  | int32 bits =>
      exact preservation.store fresh storedEquation
  | int64 bits =>
      exact preservation.store fresh storedEquation
  | float32 bits =>
      exact preservation.store fresh storedEquation
  | float64 bits =>
      exact preservation.store fresh storedEquation
  | space bytes =>
      simp only [storeInitData, Option.some.injEq] at storedEquation
      subst stored
      exact preservation
  | addressOf identifier pointerOffset =>
      cases resolution :
          environment.findSymbol identifier with
      | none =>
          simp [storeInitData, resolution] at storedEquation
      | some target =>
          apply preservation.store fresh
          simpa only [storeInitData, resolution] using storedEquation

/-- A successful initializer-list store preserves all earlier blocks. -/
theorem storeInitDataList_preservesExistingBlocks
    {environment : Environment}
    {earlier memory stored : State}
    {block : Block}
    {offset : Int}
    {initializers : List Clight.InitData}
    (preservation :
      earlier.PreservesExistingBlocks memory)
    (fresh :
      ¬ earlier.validBlock block)
    (storedEquation :
      storeInitDataList environment block memory offset initializers =
        some stored) :
    earlier.PreservesExistingBlocks stored := by
  induction initializers generalizing memory offset with
  | nil =>
      simp only [storeInitDataList, Option.some.injEq] at storedEquation
      subst stored
      exact preservation
  | cons initializer rest inductionHypothesis =>
      simp only [storeInitDataList] at storedEquation
      cases firstEquation :
          storeInitData environment memory block offset initializer with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          exact
            inductionHypothesis
              (storeInitData_preservesExistingBlocks
                preservation fresh firstEquation)
              storedEquation

/-- Initializing one global definition preserves every previously valid block. -/
theorem allocateGlobal_preservesExistingBlocks
    {environment : Environment}
    {memory allocated : State}
    {entry : Clight.Ident × Clight.GlobDef}
    (allocatedEquation :
      allocateGlobal environment memory entry = some allocated) :
    memory.PreservesExistingBlocks allocated := by
  rcases entry with ⟨identifier, definition⟩
  cases definition with
  | function function =>
      cases allocationEquation : memory.allocate 0 1 with
      | mk afterAllocation block =>
          simp only [allocateGlobal, allocationEquation]
              at allocatedEquation
          have fresh :
              ¬ memory.validBlock block := by
            have block_eq :
                block = memory.nextBlock := by
              calc
                block = (memory.allocate 0 1).2 := by
                  simp only [allocationEquation]
                _ = memory.nextBlock :=
                  allocate_block memory 0 1
            intro valid
            exact
              (memory.validBlock_ne_nextBlock block valid) block_eq
          have allocationPreservation :
              memory.PreservesExistingBlocks afterAllocation := by
            simpa only [allocationEquation] using
              (State.PreservesExistingBlocks.refl memory).allocate 0 1
          exact
            preservesExistingBlocks_dropPermission
              allocationPreservation fresh allocatedEquation
  | «variable» globalVariable =>
      let size := initDataListSize globalVariable.initializers
      cases allocationEquation : memory.allocate 0 size with
      | mk afterAllocation block =>
          cases zeroedEquation :
              storeZeros afterAllocation block 0 size with
          | none =>
              simp [allocateGlobal, size, allocationEquation,
                zeroedEquation] at allocatedEquation
          | some zeroed =>
              cases initializedEquation :
                  storeInitDataList environment block zeroed 0
                    globalVariable.initializers with
              | none =>
                  simp [allocateGlobal, size, allocationEquation,
                    zeroedEquation, initializedEquation]
                    at allocatedEquation
              | some initialized =>
                  simp only [allocateGlobal, size, allocationEquation,
                    zeroedEquation, initializedEquation]
                      at allocatedEquation
                  have fresh :
                      ¬ memory.validBlock block := by
                    have block_eq :
                        block = memory.nextBlock := by
                      calc
                        block = (memory.allocate 0 size).2 := by
                          simp only [allocationEquation]
                        _ = memory.nextBlock :=
                          allocate_block memory 0 size
                    intro valid
                    exact
                      (memory.validBlock_ne_nextBlock block valid) block_eq
                  have allocationPreservation :
                      memory.PreservesExistingBlocks afterAllocation := by
                    simpa only [allocationEquation] using
                      (State.PreservesExistingBlocks.refl memory).allocate
                        0 size
                  have zeroedPreservation :
                      memory.PreservesExistingBlocks zeroed :=
                    storeZeros_preservesExistingBlocks
                      allocationPreservation fresh zeroedEquation
                  have initializedPreservation :
                      memory.PreservesExistingBlocks initialized :=
                    storeInitDataList_preservesExistingBlocks
                      zeroedPreservation fresh initializedEquation
                  exact
                    preservesExistingBlocks_dropPermission
                      initializedPreservation fresh allocatedEquation

/-- Initializing a list of globals preserves every block valid at list entry. -/
theorem allocateGlobals_preservesExistingBlocks
    {environment : Environment}
    {memory allocated : State}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (allocatedEquation :
      allocateGlobals environment memory definitions = some allocated) :
    memory.PreservesExistingBlocks allocated := by
  induction definitions generalizing memory with
  | nil =>
      simp only [allocateGlobals, Option.some.injEq] at allocatedEquation
      subst allocated
      exact State.PreservesExistingBlocks.refl memory
  | cons entry rest inductionHypothesis =>
      simp only [allocateGlobals] at allocatedEquation
      cases firstEquation :
          allocateGlobal environment memory entry with
      | none =>
          rw [firstEquation] at allocatedEquation
          contradiction
      | some first =>
          rw [firstEquation] at allocatedEquation
          exact
            (allocateGlobal_preservesExistingBlocks firstEquation).trans
              (inductionHypothesis allocatedEquation)

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Allocation-frontier evolution during global initialization

Every global definition allocates exactly one fresh block. Zero filling,
initializer stores, and final permission restriction leave the allocation
frontier unchanged. This module packages that lockstep fact for one definition
and for a complete definition list.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- Allocating a block with bounds `low` and `high` moves the allocation frontier from `memory.nextBlock` to its
successor (`FrontendHelpers.positiveSucc`). -/
@[simp]
theorem State.nextBlock_allocate
    (memory : State)
    (low high : Int) :
    (memory.allocate low high).1.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock := by
  rfl

/-- Byte-at-a-time zero filling leaves the allocation frontier unchanged. -/
theorem nextBlock_storeZeroBytes
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {count : Nat}
    (storedEquation :
      storeZeroBytes memory block offset count = some stored) :
    stored.nextBlock = memory.nextBlock := by
  induction count generalizing memory offset with
  | zero =>
      simp only [storeZeroBytes, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | succ count inductionHypothesis =>
      simp only [storeZeroBytes] at storedEquation
      cases firstEquation :
          memory.store .int8Unsigned block offset (.int 0) with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          rw [inductionHypothesis storedEquation,
            State.nextBlock_store firstEquation]

/-- Integer-sized zero filling leaves the allocation frontier unchanged. -/
theorem nextBlock_storeZeros
    {memory stored : State}
    {block : Block}
    {offset count : Int}
    (storedEquation :
      storeZeros memory block offset count = some stored) :
    stored.nextBlock = memory.nextBlock :=
  nextBlock_storeZeroBytes (by
    simpa only [storeZeros] using storedEquation)

/-- Storing one global initializer leaves the allocation frontier unchanged. -/
theorem nextBlock_storeInitData
    {environment : Environment}
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {initializer : Clight.InitData}
    (storedEquation :
      storeInitData environment memory block offset initializer =
        some stored) :
    stored.nextBlock = memory.nextBlock := by
  cases initializer with
  | int8 bits =>
      exact State.nextBlock_store storedEquation
  | int16 bits =>
      exact State.nextBlock_store storedEquation
  | int32 bits =>
      exact State.nextBlock_store storedEquation
  | int64 bits =>
      exact State.nextBlock_store storedEquation
  | float32 bits =>
      exact State.nextBlock_store storedEquation
  | float64 bits =>
      exact State.nextBlock_store storedEquation
  | space bytes =>
      simp only [storeInitData, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | addressOf identifier pointerOffset =>
      cases resolution :
          environment.findSymbol identifier with
      | none =>
          simp [storeInitData, resolution] at storedEquation
      | some target =>
          apply State.nextBlock_store
          simpa only [storeInitData, resolution] using storedEquation

/--
Storing a complete global initializer list leaves the allocation frontier
unchanged.
-/
theorem nextBlock_storeInitDataList
    {environment : Environment}
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {initializers : List Clight.InitData}
    (storedEquation :
      storeInitDataList environment block memory offset initializers =
        some stored) :
    stored.nextBlock = memory.nextBlock := by
  induction initializers generalizing memory offset with
  | nil =>
      simp only [storeInitDataList, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | cons initializer rest inductionHypothesis =>
      simp only [storeInitDataList] at storedEquation
      cases firstEquation :
          storeInitData environment memory block offset initializer with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          rw [inductionHypothesis storedEquation,
            nextBlock_storeInitData firstEquation]

/-- Initializing one global advances the allocation frontier exactly once. -/
theorem nextBlock_allocateGlobal
    {environment : Environment}
    {memory allocated : State}
    {entry : Clight.Ident × Clight.GlobDef}
    (allocatedEquation :
      allocateGlobal environment memory entry = some allocated) :
    allocated.nextBlock =
      FrontendHelpers.positiveSucc memory.nextBlock := by
  rcases entry with ⟨identifier, definition⟩
  cases definition with
  | function function =>
      cases allocationEquation : memory.allocate 0 1 with
      | mk afterAllocation block =>
          simp only [allocateGlobal, allocationEquation]
              at allocatedEquation
          rw [State.nextBlock_dropPermission allocatedEquation]
          simpa only [allocationEquation] using
            State.nextBlock_allocate memory 0 1
  | «variable» globalVariable =>
      let size := initDataListSize globalVariable.initializers
      cases allocationEquation : memory.allocate 0 size with
      | mk afterAllocation block =>
          cases zeroedEquation :
              storeZeros afterAllocation block 0 size with
          | none =>
              simp [allocateGlobal, size, allocationEquation,
                zeroedEquation] at allocatedEquation
          | some zeroed =>
              cases initializedEquation :
                  storeInitDataList environment block zeroed 0
                    globalVariable.initializers with
              | none =>
                  simp [allocateGlobal, size, allocationEquation,
                    zeroedEquation, initializedEquation]
                    at allocatedEquation
              | some initialized =>
                  simp only [allocateGlobal, size, allocationEquation,
                    zeroedEquation, initializedEquation]
                      at allocatedEquation
                  rw [State.nextBlock_dropPermission allocatedEquation,
                    nextBlock_storeInitDataList initializedEquation,
                    nextBlock_storeZeros zeroedEquation]
                  simpa only [allocationEquation] using
                    State.nextBlock_allocate memory 0 size

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Concrete global-initialization totality

This module mirrors CompCert 3.18's `init_mem_exists` argument. Correctly
aligned initializer lists whose address constants resolve in the completed
global environment can always be zero-filled, stored, permission-restricted,
and folded into a complete initial memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

/-- A successful zero-fill loop preserves every permission query. -/
theorem storeZeroBytes_rangePermission
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {count : Nat}
    (storedEquation :
      storeZeroBytes memory block offset count = some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  induction count generalizing memory offset with
  | zero =>
      simp only [storeZeroBytes, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | succ count inductionHypothesis =>
      simp only [storeZeroBytes] at storedEquation
      cases firstEquation :
          memory.store .int8Unsigned block offset (.int 0) with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          calc
            stored.rangePermission kind trackedBlock low high requested =
                first.rangePermission kind trackedBlock low high requested :=
              inductionHypothesis storedEquation
            _ =
                memory.rangePermission kind trackedBlock low high requested :=
              State.rangePermission_store firstEquation
                kind trackedBlock low high requested

/--
Writable permission throughout a natural-sized interval is sufficient for
CompCert's byte-at-a-time zero-fill loop to succeed.
-/
theorem storeZeroBytes_exists_of_rangePermission
    (memory : State)
    (block : Block)
    (offset : Int)
    (count : Nat)
    (available :
      memory.rangePermission .current block offset
          (offset + Int.ofNat count) .writable =
        true) :
    ∃ stored,
      storeZeroBytes memory block offset count = some stored := by
  induction count generalizing memory offset with
  | zero =>
      exact ⟨memory, rfl⟩
  | succ count inductionHypothesis =>
      have countNonnegative :
          0 ≤ Int.ofNat count :=
        Int.natCast_nonneg count
      have outerOrdered :
          offset ≤ offset + Int.ofNat (count + 1) := by
        have positive :
            0 < Int.ofNat (count + 1) := by
          simp
        omega
      have headPermission :
          memory.rangePermission .current block offset
              (offset + 1) .writable =
            true := by
        exact
          memory.rangePermission_of_subrange
            .current block
            offset (offset + Int.ofNat (count + 1))
            offset (offset + 1) .writable
            available outerOrdered (Int.le_refl offset) (by
              have castSucc :
                  Int.ofNat (count + 1) =
                    Int.ofNat count + 1 := by
                simp
              rw [castSucc]
              omega) (by omega)
      have headValid :
          memory.validAccess .int8Unsigned block offset
              .writable =
            true := by
        change
          (memory.rangePermission .current block offset
              (offset + 1) .writable &&
            aligned .int8Unsigned offset) =
            true
        simp [headPermission, aligned, chunkAlignment]
      obtain ⟨first, firstEquation⟩ :=
        memory.store_exists_of_validAccess
          .int8Unsigned block offset (.int 0) headValid
      have tailPermissionBefore :
          memory.rangePermission .current block (offset + 1)
              ((offset + 1) + Int.ofNat count) .writable =
            true := by
        exact
          memory.rangePermission_of_subrange
            .current block
            offset (offset + Int.ofNat (count + 1))
            (offset + 1) ((offset + 1) + Int.ofNat count)
            .writable available outerOrdered (by omega) (by
                have castSucc :
                    Int.ofNat (count + 1) =
                      Int.ofNat count + 1 := by
                  simp
                rw [castSucc]
                omega) (by omega)
      have tailPermissionAfter :
          first.rangePermission .current block (offset + 1)
              ((offset + 1) + Int.ofNat count) .writable =
            true := by
        rw [State.rangePermission_store firstEquation]
        exact tailPermissionBefore
      obtain ⟨final, finalEquation⟩ :=
        inductionHypothesis first (offset + 1) tailPermissionAfter
      refine ⟨final, ?_⟩
      simp only [storeZeroBytes, firstEquation]
      exact finalEquation

/-- A successful integer-count zero fill preserves every permission query. -/
theorem storeZeros_rangePermission
    {memory stored : State}
    {block : Block}
    {offset count : Int}
    (storedEquation :
      storeZeros memory block offset count = some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  exact
    storeZeroBytes_rangePermission
      (by simpa only [storeZeros] using storedEquation)
      kind trackedBlock low high requested

/-- Writable permission is sufficient for a nonnegative integer-count fill. -/
theorem storeZeros_exists_of_rangePermission
    (memory : State)
    (block : Block)
    (offset count : Int)
    (nonnegative : 0 ≤ count)
    (available :
      memory.rangePermission .current block offset
          (offset + count) .writable =
        true) :
    ∃ stored,
      storeZeros memory block offset count = some stored := by
  have countCast :
      Int.ofNat count.toNat = count :=
    Int.toNat_of_nonneg nonnegative
  obtain ⟨stored, storedEquation⟩ :=
    storeZeroBytes_exists_of_rangePermission
      memory block offset count.toNat (by
        simpa only [countCast] using available)
  exact ⟨stored, by simpa only [storeZeros] using storedEquation⟩

private theorem typedInitializerStore_exists
    (_environment : Environment)
    (memory : State)
    (block : Block)
    (offset : Int)
    (initializer : Clight.InitData)
    (chunk : Clight.MemoryChunk)
    (value : Value)
    (sizeEquation :
      initDataSize initializer = Int.ofNat (chunkSize chunk))
    (alignmentEquation :
      initDataAlignment initializer = chunkAlignment chunk)
    (available :
      memory.rangePermission .current block offset
          (offset + initDataSize initializer) .writable =
        true)
    (alignment :
      offset % initDataAlignment initializer = 0) :
    ∃ stored,
      memory.store chunk block offset value = some stored := by
  apply memory.store_exists_of_validAccess
  simp only [State.validAccess, Bool.and_eq_true]
  constructor
  · simpa only [sizeEquation] using available
  · simp [aligned, ← alignmentEquation, alignment]

/--
The static range, alignment, and address-resolution conditions are sufficient
for one typed initializer store.
-/
theorem storeInitData_exists
    (environment : Environment)
    (memory : State)
    (block : Block)
    (offset : Int)
    (initializer : Clight.InitData)
    (available :
      memory.rangePermission .current block offset
          (offset + initDataSize initializer) .writable =
        true)
    (alignment :
      offset % initDataAlignment initializer = 0)
    (addressResolved :
      ∀ identifier pointerOffset,
        initializer = .addressOf identifier pointerOffset →
          ∃ target,
            environment.findSymbol identifier = some target) :
    ∃ stored,
      storeInitData environment memory block offset initializer =
        some stored := by
  cases initializer with
  | int8 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.int8 bits)
          .int8Unsigned (.int bits) rfl rfl available alignment
  | int16 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.int16 bits)
          .int16Unsigned (.int bits) rfl rfl available alignment
  | int32 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.int32 bits)
          .int32 (.int bits) rfl rfl available alignment
  | int64 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.int64 bits)
          .int64 (.long bits) rfl rfl available alignment
  | float32 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.float32 bits)
          .float32 (.single bits) rfl rfl available alignment
  | float64 bits =>
      exact
        typedInitializerStore_exists
          environment memory block offset (.float64 bits)
          .float64 (.float bits) rfl rfl available alignment
  | space bytes =>
      exact ⟨memory, rfl⟩
  | addressOf identifier pointerOffset =>
      obtain ⟨target, resolution⟩ :=
        addressResolved identifier pointerOffset rfl
      simp only [storeInitData, resolution]
      exact
        typedInitializerStore_exists
          environment memory block offset
          (.addressOf identifier pointerOffset)
          .int64 (.pointer target (Offset.ofInt pointerOffset))
          rfl rfl available alignment

/-- A successful initializer store preserves every permission query. -/
theorem storeInitData_rangePermission
    {environment : Environment}
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {initializer : Clight.InitData}
    (storedEquation :
      storeInitData environment memory block offset initializer =
        some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  cases initializer with
  | int8 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | int16 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | int32 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | int64 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | float32 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | float64 bits =>
      exact
        State.rangePermission_store storedEquation
          kind trackedBlock low high requested
  | space bytes =>
      simp only [storeInitData, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | addressOf identifier pointerOffset =>
      cases resolution :
          environment.findSymbol identifier with
      | none =>
          simp [storeInitData, resolution] at storedEquation
      | some target =>
          apply
            State.rangePermission_store
              (chunk := .int64)
              (block := block)
              (offset := offset)
              (value :=
                .pointer target (Offset.ofInt pointerOffset))
              (kind := kind)
              (trackedBlock := trackedBlock)
              (low := low)
              (high := high)
              (requested := requested)
          simpa only [storeInitData, resolution] using storedEquation

/-- A successful initializer-list store preserves every permission query. -/
theorem storeInitDataList_rangePermission
    {environment : Environment}
    {memory stored : State}
    {block : Block}
    {offset : Int}
    {initializers : List Clight.InitData}
    (storedEquation :
      storeInitDataList environment block memory offset initializers =
        some stored)
    (kind : PermissionKind)
    (trackedBlock : Block)
    (low high : Int)
    (requested : Permission) :
    stored.rangePermission kind trackedBlock low high requested =
      memory.rangePermission kind trackedBlock low high requested := by
  induction initializers generalizing memory offset with
  | nil =>
      simp only [storeInitDataList, Option.some.injEq] at storedEquation
      subst stored
      rfl
  | cons initializer rest inductionHypothesis =>
      simp only [storeInitDataList] at storedEquation
      cases firstEquation :
          storeInitData environment memory block offset initializer with
      | none =>
          rw [firstEquation] at storedEquation
          contradiction
      | some first =>
          rw [firstEquation] at storedEquation
          calc
            stored.rangePermission kind trackedBlock low high requested =
                first.rangePermission kind trackedBlock low high requested :=
              inductionHypothesis storedEquation
            _ =
                memory.rangePermission kind trackedBlock low high requested :=
              storeInitData_rangePermission firstEquation
                kind trackedBlock low high requested

/--
The recursive alignment and address-resolution conditions are sufficient for
the entire typed initializer list to be stored.
-/
theorem storeInitDataList_exists
    (environment : Environment)
    (memory : State)
    (block : Block)
    (offset : Int)
    (initializers : List Clight.InitData)
    (available :
      memory.rangePermission .current block offset
          (offset + initDataListSize initializers) .writable =
        true)
    (alignment :
      InitDataListAligned offset initializers)
    (addressesResolved :
      InitDataAddressesResolved environment initializers) :
    ∃ stored,
      storeInitDataList environment block memory offset initializers =
        some stored := by
  induction initializers generalizing memory offset with
  | nil =>
      exact ⟨memory, rfl⟩
  | cons initializer rest inductionHypothesis =>
      simp only [InitDataListAligned] at alignment
      have initializerNonnegative :
          0 ≤ initDataSize initializer :=
        initDataSize_nonnegative initializer
      have restNonnegative :
          0 ≤ initDataListSize rest :=
        initDataListSize_nonnegative rest
      have totalNonnegative :
          0 ≤ initDataListSize (initializer :: rest) := by
        simp only [initDataListSize]
        omega
      have outerOrdered :
          offset ≤
            offset + initDataListSize (initializer :: rest) := by
        omega
      have headPermission :
          memory.rangePermission .current block offset
              (offset + initDataSize initializer) .writable =
            true := by
        exact
          memory.rangePermission_of_subrange
            .current block offset
            (offset + initDataListSize (initializer :: rest))
            offset (offset + initDataSize initializer)
            .writable available outerOrdered (Int.le_refl offset)
            (by
              simp only [initDataListSize]
              omega)
            (by omega)
      have headAddressResolved :
          ∀ identifier pointerOffset,
            initializer = .addressOf identifier pointerOffset →
              ∃ target,
                environment.findSymbol identifier = some target := by
        intro identifier pointerOffset equal
        apply addressesResolved identifier pointerOffset
        simp [equal]
      obtain ⟨first, firstEquation⟩ :=
        storeInitData_exists environment memory block offset initializer
          headPermission alignment.1 headAddressResolved
      have tailPermissionBefore :
          memory.rangePermission .current block
              (offset + initDataSize initializer)
              ((offset + initDataSize initializer) +
                initDataListSize rest)
              .writable =
            true := by
        exact
          memory.rangePermission_of_subrange
            .current block offset
            (offset + initDataListSize (initializer :: rest))
            (offset + initDataSize initializer)
            ((offset + initDataSize initializer) +
              initDataListSize rest)
            .writable available outerOrdered (by omega) (by
              simp only [initDataListSize]
              omega) (by omega)
      have tailPermissionAfter :
          first.rangePermission .current block
              (offset + initDataSize initializer)
              ((offset + initDataSize initializer) +
                initDataListSize rest)
              .writable =
            true := by
        rw [storeInitData_rangePermission firstEquation]
        exact tailPermissionBefore
      have tailAddressesResolved :
          InitDataAddressesResolved environment rest := by
        intro identifier pointerOffset member
        exact
          addressesResolved identifier pointerOffset
            (List.mem_cons_of_mem initializer member)
      obtain ⟨final, finalEquation⟩ :=
        inductionHypothesis first
          (offset + initDataSize initializer)
          tailPermissionAfter alignment.2 tailAddressesResolved
      refine ⟨final, ?_⟩
      simp only [storeInitDataList, firstEquation]
      exact finalEquation

/-- Any successful drop-permission precondition produces a dropped memory. -/
theorem dropPermission_exists_of_rangePermission
    (memory : State)
    (block : Block)
    (low high : Int)
    (permission : Permission)
    (available :
      memory.rangePermission .current block low high .freeable =
        true) :
    ∃ dropped,
      memory.dropPermission block low high permission = some dropped := by
  unfold State.dropPermission
  rw [available]
  exact ⟨_, rfl⟩

/-- Allocation of a function global always succeeds. -/
theorem allocateFunctionGlobal_exists
    (environment : Environment)
    (memory : State)
    (identifier : Clight.Ident)
    (function : Clight.Fundef) :
    ∃ allocated,
      allocateGlobal environment memory
          (identifier, .function function) =
        some allocated := by
  cases allocationEquation : memory.allocate 0 1 with
  | mk allocated block =>
      have freeable :
          allocated.rangePermission .current block 0 1 .freeable =
            true := by
        have range :=
          memory.allocate_rangePermission 0 1 .freeable
        simpa only [allocationEquation] using range
      obtain ⟨dropped, droppedEquation⟩ :=
        dropPermission_exists_of_rangePermission
          allocated block 0 1 .nonempty freeable
      refine ⟨dropped, ?_⟩
      simp only [allocateGlobal, allocationEquation]
      exact droppedEquation

/--
Allocation of a variable global succeeds from CompCert's exact static
initializer conditions.
-/
theorem allocateVariableGlobal_exists
    (environment : Environment)
    (memory : State)
    (identifier : Clight.Ident)
    (globalVariable : Clight.GlobVar Clight.CType)
    (alignment :
      InitDataListAligned 0 globalVariable.initializers)
    (addressesResolved :
      InitDataAddressesResolved
        environment globalVariable.initializers) :
    ∃ allocated,
      allocateGlobal environment memory
          (identifier, .variable globalVariable) =
        some allocated := by
  let size := initDataListSize globalVariable.initializers
  have sizeNonnegative :
      0 ≤ size :=
    initDataListSize_nonnegative globalVariable.initializers
  cases allocationEquation : memory.allocate 0 size with
  | mk allocated block =>
      have writable :
          allocated.rangePermission .current block 0 size .writable =
            true := by
        have range :=
          memory.allocate_rangePermission 0 size .writable
        simpa only [allocationEquation] using range
      have freeable :
          allocated.rangePermission .current block 0 size .freeable =
            true := by
        have range :=
          memory.allocate_rangePermission 0 size .freeable
        simpa only [allocationEquation] using range
      obtain ⟨zeroed, zeroedEquation⟩ :=
        storeZeros_exists_of_rangePermission
          allocated block 0 size sizeNonnegative (by
            simpa only [Int.zero_add] using writable)
      have zeroedWritable :
          zeroed.rangePermission .current block 0 size .writable =
            true := by
        rw [storeZeros_rangePermission zeroedEquation]
        exact writable
      have zeroedFreeable :
          zeroed.rangePermission .current block 0 size .freeable =
            true := by
        rw [storeZeros_rangePermission zeroedEquation]
        exact freeable
      obtain ⟨initialized, initializedEquation⟩ :=
        storeInitDataList_exists environment zeroed block 0
          globalVariable.initializers (by
            simpa only [Int.zero_add] using zeroedWritable)
          alignment addressesResolved
      have initializedFreeable :
          initialized.rangePermission .current block 0 size .freeable =
            true := by
        rw [storeInitDataList_rangePermission initializedEquation]
        exact zeroedFreeable
      obtain ⟨dropped, droppedEquation⟩ :=
        dropPermission_exists_of_rangePermission
          initialized block 0 size (globalPermission globalVariable)
          initializedFreeable
      refine ⟨dropped, ?_⟩
      simp only [allocateGlobal, size, allocationEquation,
        zeroedEquation, initializedEquation]
      exact droppedEquation

/-- One statically ready global definition can always be allocated. -/
theorem allocateGlobal_exists
    (environment : Environment)
    (memory : State)
    (entry : Clight.Ident × Clight.GlobDef)
    (ready :
      match entry.2 with
      | .function _ => True
      | .variable globalVariable =>
          InitDataListAligned 0 globalVariable.initializers ∧
            InitDataAddressesResolved
              environment globalVariable.initializers) :
    ∃ allocated,
      allocateGlobal environment memory entry = some allocated := by
  rcases entry with ⟨identifier, definition⟩
  cases definition with
  | function function =>
      exact
        allocateFunctionGlobal_exists
          environment memory identifier function
  | «variable» globalVariable =>
      exact
        allocateVariableGlobal_exists
          environment memory identifier globalVariable ready.1 ready.2

/-- A list of statically ready globals can always be allocated left to right. -/
theorem allocateGlobals_exists
    (environment : Environment)
    (memory : State)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (ready :
      ∀ entry,
        entry ∈ definitions →
          match entry.2 with
          | .function _ => True
          | .variable globalVariable =>
              InitDataListAligned 0 globalVariable.initializers ∧
                InitDataAddressesResolved
                  environment globalVariable.initializers) :
    ∃ allocated,
      allocateGlobals environment memory definitions = some allocated := by
  induction definitions generalizing memory with
  | nil =>
      exact ⟨memory, rfl⟩
  | cons entry rest inductionHypothesis =>
      obtain ⟨first, firstEquation⟩ :=
        allocateGlobal_exists environment memory entry
          (ready entry (List.mem_cons_self))
      have restReady :
          ∀ restEntry,
            restEntry ∈ rest →
              match restEntry.2 with
              | .function _ => True
              | .variable globalVariable =>
                  InitDataListAligned 0 globalVariable.initializers ∧
                    InitDataAddressesResolved
                      environment globalVariable.initializers := by
        intro restEntry member
        exact ready restEntry (List.mem_cons_of_mem entry member)
      obtain ⟨final, finalEquation⟩ :=
        inductionHypothesis first restReady
      refine ⟨final, ?_⟩
      simp only [allocateGlobals, firstEquation]
      exact finalEquation

/-- CompCert's concrete initial memory exists for every statically ready input. -/
theorem initialMemory_exists
    (program : Clight.ProgramInput)
    (ready : InitialMemoryReady program) :
    ∃ memory,
      initialMemory program = some memory :=
  allocateGlobals_exists
    (ofProgram program) Memory.empty program.definitions ready

end CertiLean.CompCert.V318.Concrete.Global
