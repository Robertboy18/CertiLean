/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.DecRefClight1
import CertiLean.Simulation.Concrete.Data.RefCount
import CertiLean.Simulation.Concrete.Main.Inline

/-!
# The Clight1 count helpers on the concrete model

`exists_getRcExecution` builds one complete call of the Clight1 body
`DataRuntimeHeaderClight.getRcFunction` on the concrete CompCert 3.18 model under
`function_entry1`, for an object at offset zero of an existing block whose `m_rc`
field holds `rc`. The call returns `rc`, and its final memory preserves every block
of the memory it was entered from.

`exists_subRcExecution` builds one complete call `lean_internal_sub_rc(o, 1)` of the
Clight1 body `DataRuntimeHeaderClight.subRcFunction` for a count `rc` at such an
object. The body stores `rc - 1` at byte 0 of the object's block, and the final
memory preserves every block of the caller memory with that store applied
(`Memory.State.PreservesExistingBlocks.storeExisting`).

`exists_decRefDecrementExecution` composes the two into one complete `count > 1` call
`lean_dec_ref(o)` of the Clight1 body `DataRuntimeHeaderClight.decRefFunction`, with the
same final-memory statement.

`exists_decRefZeroExecution` builds the complete call `lean_dec_ref(o)` on an object whose
count is 0, a persistent object: both calls of `lean_internal_get_rc` return 0, so the
`count > 1` and the `count != 0` tests fail and the call returns; its final memory preserves
every block of the memory it was entered from.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.DecRef

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.CtorReleaseHeaderClight

/-- The `m_rc` member sits at offset zero of the checked `lean_object` layout. -/
theorem referenceCountFieldOffset {program : CheckedProgram}
    {runtime : Runtime.Interface} {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection)) :
    (clightModel program runtime).structFieldOffset ids.projection.objectComposite
      ids.projection.referenceCountField = some ((Offset.zero : Offset), .full) := by
  show FieldLayout.structFieldOffset program.composites _ _ = _
  simp [FieldLayout.structFieldOffset, objectLayout,
    ConcreteTypeLayout.Projection.objectLayout, Concrete.fieldOffset, fieldOffsetFrom,
    ProjectionHeaderClight.objectComposite, memberName, layoutField,
    ProjectionHeaderClight.signedIntType, bitAlignmentOf, Concrete.alignOf, alignAttribute,
    Clight.noAttr, align]
  rfl

/--
One complete call of the Clight1 `lean_internal_get_rc` on the concrete model, entered
from `memory` with the object at offset zero of `block`, returns the count `rc` of the
object; its final memory preserves every block of `memory`.
-/
theorem exists_getRcExecution (program : CheckedProgram) (runtime : Runtime.Interface)
    {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    {memory : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc) :
    ∃ finalMemory,
      Nonempty
          (Σ bodyMemory,
            GeneratedMain.Clight1Execution.RefCount.GetRcExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int rc.toUInt32) (.int rc.toUInt32)
              memory bodyMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids)
      ids.projection.objectParameter (objectPointerType ids) (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have bodyCount : CountAt bodyMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocals program runtime entry
  refine ⟨finalMemory, ⟨⟨bodyMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      countRead :=
        { parameter := parameter
          objectBlock := block
          objectOffset := Offset.zero
          fieldDelta := Offset.zero
          fieldBitfield := .full
          objectValue_eq := rfl
          objectByReference := rfl
          fieldOffset := referenceCountFieldOffset objectLayout
          fieldLoad := by
            show bodyMemory.load .int32 block
              (Int.ofNat (Offset.add Offset.zero Offset.zero).toNat) = _
            rw [Offset.add_zero]
            exact bodyCount }
      returnCast := rfl
      freeLocals := freeLocals }

/--
The same store at a block that was valid in an earlier memory succeeds in every later
memory that preserves the earlier memory's blocks, and the later store preserves the
blocks of the earlier store.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.PreservesExistingBlocks.storeExisting
    {earlier memory earlierStored : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (preservation : earlier.PreservesExistingBlocks memory)
    (valid : earlier.validBlock block)
    (earlierStore : earlier.store chunk block offset value = some earlierStored) :
    ∃ stored,
      memory.store chunk block offset value = some stored ∧
        earlierStored.PreservesExistingBlocks stored := by
  have agreement := preservation.agrees block valid
  have access := agreement.validAccess chunk offset .writable
  have earlierAccess : earlier.validAccess chunk block offset .writable = true := by
    unfold Memory.State.store at earlierStore
    split at earlierStore
    · assumption
    · contradiction
  have laterAccess : memory.validAccess chunk block offset .writable = true := by
    rw [← access]
    exact earlierAccess
  refine
    ⟨{ memory with
        contents :=
          Memory.updateBlock memory.contents block
            (Memory.setCells (Memory.encode chunk value) offset (memory.contents block)) },
      by simp only [Memory.State.store, laterAccess, ↓reduceIte], ?_⟩
  have earlierEquation := earlierStore
  simp only [Memory.State.store, earlierAccess, ↓reduceIte, Option.some.injEq]
    at earlierEquation
  subst earlierEquation
  exact {
    frontierMonotone := preservation.frontierMonotone
    agrees := by
      intro observed observedValid
      by_cases same : observed = block
      · subst observed
        exact {
          contents := by
            simp only [Memory.updateBlock, ↓reduceIte]
            rw [agreement.contents]
          currentPermission := agreement.currentPermission
          maximumPermission := agreement.maximumPermission }
      · have below : earlier.validBlock observed := observedValid
        have outer := preservation.agrees observed below
        exact {
          contents := by
            simp only [Memory.updateBlock, same, ↓reduceIte]
            exact outer.contents
          currentPermission := outer.currentPermission
          maximumPermission := outer.maximumPermission } }

/-- A concrete signed 32-bit word reads back from an `int` local. -/
theorem signedIntReadback (program : CheckedProgram) (runtime : Runtime.Interface)
    (value : UInt32) :
    ClightSemantics.AssignmentReadback (clightModel program runtime) signedIntType
      (.int value) := by
  apply (Laws.byValueAssignment program runtime).byValueReadback (.int _ _ _)
  intro memory
  rfl

/--
One complete call `lean_internal_sub_rc(o, 1)` of the Clight1 body on the concrete
model, entered from `memory` with the object at offset zero of an existing `block`
whose count is `rc`. The body stores `rc - 1` at byte 0 of `block`; when the same
store takes `memory` to `stored`, the final memory preserves every block of `stored`.
-/
theorem exists_subRcExecution (program : CheckedProgram) (runtime : Runtime.Interface)
    {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (distinct : ids.projection.objectParameter ≠ ids.subParameter)
    {memory stored : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc)
    (storedEquation :
      memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some stored) :
    ∃ finalMemory,
      Nonempty
          (Σ bodyMemory, Σ bodyStored,
            GeneratedMain.Clight1Execution.RefCount.SubRcExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int (UInt32.ofNat 1)) (.int rc.toUInt32)
              (.int (rc - 1).toUInt32) (.int (rc - 1).toUInt32)
              memory bodyMemory bodyStored finalMemory) ∧
        stored.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.binary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.subRcFunction ids)
      ids.projection.objectParameter ids.subParameter (objectPointerType ids)
      signedIntType (.pointer block Offset.zero) (.int (UInt32.ofNat 1))
      memory rfl rfl distinct (.pointer _ _) (.int _ _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let objectParameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry (.head _ _)
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  let subtrahend :=
    Laws.GeneratedMain.Clight1Execution.Parameters.selected entry
      (.tail _ _ _ (.head _ _)) (signedIntReadback program runtime (UInt32.ofNat 1))
  have bodyCount : CountAt bodyMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨bodyStored, bodyStore, storedPreservation⟩ :=
    entryPreservation.storeExisting valid storedEquation
  have storedInvariant :=
    localAllocationInvariant_of_store
      (Memory.functionEntry_localAllocationInvariant program runtime entry) bodyStore
  obtain ⟨finalMemory, freed⟩ :=
    storedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : stored.PreservesExistingBlocks finalMemory := by
    apply storedPreservation.freeList _ freed
    intro range member storedValid
    apply fresh range member
    unfold Memory.State.validBlock at storedValid ⊢
    rw [Memory.State.nextBlock_store storedEquation] at storedValid
    exact storedValid
  refine ⟨finalMemory, ⟨⟨bodyMemory, bodyStored, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      subtrahend := subtrahend
      countRead :=
        { parameter := objectParameter
          objectBlock := block
          objectOffset := Offset.zero
          fieldDelta := Offset.zero
          fieldBitfield := .full
          objectValue_eq := rfl
          objectByReference := rfl
          fieldOffset := referenceCountFieldOffset objectLayout
          fieldLoad := by
            show bodyMemory.load .int32 block
              (Int.ofNat (Offset.add Offset.zero Offset.zero).toNat) = _
            rw [Offset.add_zero]
            exact bodyCount }
      subtraction := by
        have difference : (rc - 1).toUInt32 = rc.toUInt32 - UInt32.ofNat 1 := by
          rw [Int32.toUInt32_sub]
          rfl
        rw [difference]
        rfl
      cast := rfl
      assign := by
        show bodyMemory.store .int32 block
          (Int.ofNat (Offset.add Offset.zero Offset.zero).toNat) _ = some bodyStored
        rw [Offset.add_zero]
        exact bodyStore
      freeLocals := freed }

/--
One complete Clight1 `count > 1` call `lean_dec_ref(o)` on the concrete model, entered
from `memory` with the object at offset zero of an existing `block` whose count is
`rc > 1`. The program defines `lean_internal_get_rc` and `lean_internal_sub_rc` as the
Clight1 bodies, and neither name nor either call temporary is the parameter `o`. When
the store of `rc - 1` at byte 0 of `block` takes `memory` to `stored`, the final memory
preserves every block of `stored`.
-/
theorem exists_decRefDecrementExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (subRcMember :
      (ids.subRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.subRcFunction ids))) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (subDistinct : ids.projection.objectParameter ≠ ids.subParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    (subRcDistinct : ids.subRc ≠ ids.projection.objectParameter)
    {memory stored : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero rc)
    (above : 1 < rc)
    (storedEquation :
      memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some stored) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ countMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefDecrementExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (.pointer block Offset.zero) (.int rc.toUInt32)
              (Scalar.valueOfBool (decide (1 < rc))) (.int (UInt32.ofNat 1))
              memory entryMemory countMemory decrementedMemory finalMemory) ∧
        stored.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids)
      ids.projection.objectParameter (objectPointerType ids) (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.projection.objectParameter]
    simpa using distinct
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : CountAt entryMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨countMemory, ⟨⟨_, getRc⟩⟩, countPreservation⟩ :=
    exists_getRcExecution program runtime objectLayout entryValid entryCount
  have countValid : countMemory.validBlock block := countPreservation.validBlock entryValid
  have countCount : CountAt countMemory block Offset.zero rc :=
    entryCount.of_preservesExistingBlocks entryValid countPreservation
  obtain ⟨countStored, countStore, countStoredPreservation⟩ :=
    (entryPreservation.trans countPreservation).storeExisting valid storedEquation
  obtain ⟨decrementedMemory, ⟨⟨_, _, subRc⟩⟩, subPreservation⟩ :=
    exists_subRcExecution program runtime objectLayout subDistinct countValid countCount
      countStore
  have decrementedInvariant :=
    (localAllocationInvariant_of_store
        ((Memory.functionEntry_localAllocationInvariant program runtime
            entry).ofPreservesExistingBlocks countPreservation)
        countStore).ofPreservesExistingBlocks subPreservation
  obtain ⟨finalMemory, freed⟩ :=
    decrementedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : stored.PreservesExistingBlocks finalMemory := by
    apply (countStoredPreservation.trans subPreservation).freeList _ freed
    intro range member storedValid
    apply fresh range member
    unfold Memory.State.validBlock at storedValid ⊢
    rw [Memory.State.nextBlock_store storedEquation] at storedValid
    exact storedValid
  refine ⟨finalMemory, ⟨⟨entryMemory, countMemory, decrementedMemory, ?_⟩⟩, preservation⟩
  exact
    { common :=
        { locals := locals
          temps := temps
          entry := entry
          parameter := parameter
          secondCallTemporary_ne_objectParameter := secondDistinct
          callTemporary_ne_objectParameter := callDistinct
          argumentCast := rfl
          classifyGetRc := rfl
          getRcResolution :=
            InternalFunctionProgram.resolveInternal
              ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
                namesNodup)
              rfl getRcMember locals (absent _ getRcDistinct)
          getRcCallee := getRc.callee ids.secondCallTemporary locals temps
          comparison := rfl
          condition := by
            rw [decide_eq_true above]
            rfl }
      parameter :=
        Laws.LocalRead.afterEntryPreservation entry parameter countPreservation
      argumentCast := rfl
      oneCast := rfl
      classifySubRc := rfl
      subRcResolution :=
        InternalFunctionProgram.resolveInternal
          ((Laws.globalEnvironment program runtime countMemory).toProgramGlobalEnvironment
            namesNodup)
          rfl subRcMember locals (absent _ subRcDistinct)
      subRcCallee :=
        subRc.callee subDistinct locals (temps.set ids.secondCallTemporary (.int rc.toUInt32))
      freeLocals := freed }

/--
One complete Clight1 call `lean_dec_ref(o)` on the concrete model on a persistent object:
entered from `memory` with the object at offset zero of an existing `block` whose count is
`0`, both reads of the count by `lean_internal_get_rc` return `0`, so the `count > 1` and the
`count != 0` tests fail and the call returns. The program defines `lean_internal_get_rc` as
the Clight1 body, and neither its name nor either call temporary is the parameter `o`. The
final memory preserves every block of `memory`.
-/
theorem exists_decRefZeroExecution (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.getRc,
          .function (.internal (GeneratedMain.DataRuntimeHeaderClight.getRcFunction ids))) ∈
        program.input.definitions)
    (secondDistinct : ids.secondCallTemporary ≠ ids.projection.objectParameter)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (getRcDistinct : ids.getRc ≠ ids.projection.objectParameter)
    {memory : Memory.State} {block : Block}
    (valid : memory.validBlock block)
    (count : CountAt memory block Offset.zero 0) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ countMemory, Σ innerCountMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefZeroExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime) ids
              (.pointer block Offset.zero) (.int (0 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (0 : Int32).toUInt32)
              (Scalar.valueOfBool false) memory entryMemory countMemory innerCountMemory
              finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decRefFunction ids)
      ids.projection.objectParameter (objectPointerType ids) (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have entryInvariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.projection.objectParameter]
    simpa using distinct
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : CountAt entryMemory block Offset.zero 0 :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨countMemory, ⟨⟨_, getRc⟩⟩, countPreservation⟩ :=
    exists_getRcExecution program runtime objectLayout entryValid entryCount
  have countValid : countMemory.validBlock block := countPreservation.validBlock entryValid
  have countCount : CountAt countMemory block Offset.zero 0 :=
    entryCount.of_preservesExistingBlocks entryValid countPreservation
  obtain ⟨innerCountMemory, ⟨⟨_, innerGetRc⟩⟩, innerPreservation⟩ :=
    exists_getRcExecution program runtime objectLayout countValid countCount
  have toInner : memory.PreservesExistingBlocks innerCountMemory :=
    (entryPreservation.trans countPreservation).trans innerPreservation
  obtain ⟨finalMemory, freeLocals⟩ :=
    (entryInvariant.ofPreservesExistingBlocks
        (countPreservation.trans innerPreservation)).freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    toInner.freeList (fun range member memoryValid => fresh range member memoryValid)
      freeLocals
  refine ⟨finalMemory, ⟨⟨entryMemory, countMemory, innerCountMemory, ?_⟩⟩, preservation⟩
  exact
    { inner :=
        { common :=
            { locals := locals
              temps := temps
              entry := entry
              parameter := parameter
              secondCallTemporary_ne_objectParameter := secondDistinct
              callTemporary_ne_objectParameter := callDistinct
              argumentCast := rfl
              classifyGetRc := rfl
              getRcResolution :=
                InternalFunctionProgram.resolveInternal
                  ((Laws.globalEnvironment program runtime
                      entryMemory).toProgramGlobalEnvironment namesNodup)
                  rfl getRcMember locals (absent _ getRcDistinct)
              getRcCallee := getRc.callee ids.secondCallTemporary locals temps
              comparison := rfl
              condition := rfl }
          parameter :=
            Laws.LocalRead.afterEntryPreservation entry parameter countPreservation
          argumentCast := rfl
          getRcResolution :=
            InternalFunctionProgram.resolveInternal
              ((Laws.globalEnvironment program runtime
                  countMemory).toProgramGlobalEnvironment namesNodup)
              rfl getRcMember locals (absent _ getRcDistinct)
          getRcCallee :=
            innerGetRc.callee ids.projection.callTemporary locals
              (temps.set ids.secondCallTemporary (.int (0 : Int32).toUInt32))
          comparison := rfl
          condition := rfl }
      freeLocals := freeLocals }

end CertiLean.CompCert.V318.Concrete.Runtime.DecRef
