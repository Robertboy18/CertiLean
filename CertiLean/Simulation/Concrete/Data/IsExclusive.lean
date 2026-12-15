/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.IsSharedClight1
import CertiLean.Simulation.Concrete.Data.GetRc

/-!
# The Clight1 exclusivity helpers on the concrete model

`exists_isStExecution` builds one complete call of the Clight1 body
`DataRuntimeHeaderClight.isStFunction` on the concrete CompCert 3.18 model under
`function_entry1`, for an object at offset zero of an existing block whose `m_rc` field
holds `rc`. The call returns the `_Bool` `RcModel.isSt rc`.

`exists_isExclusiveExecution` composes it with `lean_internal_get_rc` into one complete
call of the Clight1 body `DataRuntimeHeaderClight.isExclusiveFunction`, which returns the
`_Bool` `RcModel.isExclusive rc`; `exists_isExclusiveExecution_refCount` restates the
result as `RefCount.isExclusive` when the field encodes a logical count. Each final memory
preserves every block of the memory the call was entered from.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsExclusive

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

section Clight1

variable (program : CheckedProgram) (runtime : Runtime.Interface)
variable {ids : DataRuntimeHeaderClight.Identifiers}

/--
One complete call of the Clight1 `lean_is_st` on the concrete model, entered from
`memory` with the object at offset zero of `block` whose count is `rc`, returns
`RcModel.isSt rc`; its final memory preserves every block of `memory`.
-/
theorem exists_isStExecution
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.release.getRc,
          .function (.internal (DataRuntimeHeaderClight.getRcFunction ids.release))) ∈
        program.input.definitions)
    (getRcDistinct : ids.release.getRc ≠ ids.release.projection.objectParameter)
    {memory : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : DecRef.CountAt memory block Offset.zero rc) :
    ∃ finalMemory,
      Nonempty
          (Σ bodyMemory, Σ countMemory,
            Clight1Execution.IsShared.IsStExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              (DataRuntimeHeaderClight.exclusiveIdentifiers ids)
              (.pointer block Offset.zero) (.int rc.toUInt32)
              (Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc))
              memory bodyMemory countMemory finalMemory) ∧
        memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (DataRuntimeHeaderClight.isStFunction (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      ids.release.projection.objectParameter
      (IsSharedHeaderClight.objectPointerType (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      (.pointer block Offset.zero) memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.release.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.release.projection.objectParameter]
    simpa using distinct
  have bodyValid : bodyMemory.validBlock block := entryPreservation.validBlock valid
  have bodyCount : DecRef.CountAt bodyMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨countMemory, ⟨⟨_, getRc⟩⟩, countPreservation⟩ :=
    DecRef.exists_getRcExecution program runtime objectLayout bodyValid bodyCount
  obtain ⟨finalMemory, freed⟩ :=
    ((Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
        countPreservation).freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have preservation : memory.PreservesExistingBlocks finalMemory := by
    apply (entryPreservation.trans countPreservation).freeList _ freed
    intro range member memoryValid
    exact fresh range member memoryValid
  let resolution :
      InternalFunctionExecution.Resolution (clightModel program runtime) locals bodyMemory
        ids.release.getRc
        (IsSharedHeaderClight.getRcFunctionType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
        (DataRuntimeHeaderClight.exclusiveGetRcFunction
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)) :=
    InternalFunctionProgram.resolveInternal
      ((Laws.globalEnvironment program runtime bodyMemory).toProgramGlobalEnvironment
        namesNodup)
      rfl getRcMember locals (absent _ getRcDistinct)
  let callee := getRc.callee ids.release.projection.callTemporary locals temps
  refine ⟨finalMemory, ⟨⟨bodyMemory, countMemory, ?_⟩⟩, preservation⟩
  exact
    { locals := locals
      temps := temps
      entry := entry
      classify := rfl
      functionValue := resolution.value
      evaluateFunction := resolution.evaluation temps
      evaluateArguments := parameter.singletonArgument rfl
      findFunction := resolution.findFunction
      functionType := rfl
      calleeTraces := callee.traces
      executeCallee := fun continuation =>
        callee.execute
          (DataRuntimeHeaderClight.isStFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
          continuation
      returnExpressionValue := Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc)
      returnEvaluation :=
        .binary (.temp (value := Value.int rc.toUInt32)
            (by simp [ClightSemantics.TempEnvironment.set])) .constInt rfl
      returnCast := castBool_valueOfBool _ _
      freeLocals := freed }

/--
One complete call of the Clight1 `lean_is_exclusive` on the concrete model, entered from
`memory` with the object at offset zero of `block` whose count is `rc`, returns
`RcModel.isExclusive rc` to every caller; its final memory preserves every block of `memory`.
-/
theorem exists_isExclusiveExecution
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.release.getRc,
          .function (.internal (DataRuntimeHeaderClight.getRcFunction ids.release))) ∈
        program.input.definitions)
    (isStMember :
      (ids.isSt,
          .function (.internal (DataRuntimeHeaderClight.isStFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions)
    (secondDistinct :
      ids.release.secondCallTemporary ≠ ids.release.projection.objectParameter)
    (callDistinct :
      ids.release.projection.callTemporary ≠ ids.release.projection.objectParameter)
    (getRcDistinct : ids.release.getRc ≠ ids.release.projection.objectParameter)
    (isStDistinct : ids.isSt ≠ ids.release.projection.objectParameter)
    {memory : Memory.State} {block : Block} {rc : Int32}
    (valid : memory.validBlock block)
    (count : DecRef.CountAt memory block Offset.zero rc) :
    ∃ finalMemory,
      memory.PreservesExistingBlocks finalMemory ∧
        ∀ (result : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)),
          Nonempty
            (RuntimeRefinement.InternalCalleeExecution (clightModel program runtime)
              (Laws.Clight1FunctionEntry program runtime)
              (DataRuntimeHeaderClight.isExclusiveFunction
                (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
              (.pointer block Offset.zero)
              (Scalar.valueOfBool (CertiLean.Runtime.RcModel.isExclusive rc))
              result callerLocals callerTemps memory finalMemory) := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (DataRuntimeHeaderClight.isExclusiveFunction
        (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      ids.release.projection.objectParameter
      (IsSharedHeaderClight.objectPointerType (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
      (.pointer block Offset.zero) memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.release.projection.objectParameter →
        locals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.release.projection.objectParameter]
    simpa using distinct
  have entryValid : entryMemory.validBlock block := entryPreservation.validBlock valid
  have entryCount : DecRef.CountAt entryMemory block Offset.zero rc :=
    count.of_preservesExistingBlocks valid entryPreservation
  obtain ⟨isStMemory, ⟨⟨_, _, isSt⟩⟩, isStPreservation⟩ :=
    exists_isStExecution program runtime objectLayout namesNodup getRcMember getRcDistinct
      entryValid entryCount
  have invariant :=
    Memory.functionEntry_localAllocationInvariant program runtime entry
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have isStResolution :
      InternalFunctionExecution.Resolution (clightModel program runtime) locals entryMemory
        ids.isSt
        (IsSharedHeaderClight.helperFunctionType
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
        (DataRuntimeHeaderClight.isStFunction
          (DataRuntimeHeaderClight.exclusiveIdentifiers ids)) :=
    InternalFunctionProgram.resolveInternal
      ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
        namesNodup)
      rfl isStMember locals (absent _ isStDistinct)
  cases decision : CertiLean.Runtime.RcModel.isSt rc
  · have resultEquation : CertiLean.Runtime.RcModel.isExclusive rc = false := by
      simp only [CertiLean.Runtime.RcModel.isExclusive, decision, Bool.false_eq_true,
        ↓reduceIte]
    rw [resultEquation]
    obtain ⟨finalMemory, freed⟩ :=
      (invariant.ofPreservesExistingBlocks isStPreservation).freeLocalsExists
        (Memory.functionEntry_localBlocksInjective program runtime entry)
    refine ⟨finalMemory, ?_, fun result callerLocals callerTemps => ⟨?_⟩⟩
    · apply (entryPreservation.trans isStPreservation).freeList _ freed
      intro range member memoryValid
      exact fresh range member memoryValid
    · exact
        Clight1Execution.IsShared.IsExclusiveNonpositiveExecution.callee
          (isStValue := Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc))
          (entryMemory := entryMemory) (isStMemory := isStMemory)
          { common :=
              { locals := locals
                temps := temps
                entry := entry
                parameter := parameter
                secondCallTemporary_ne_objectParameter := secondDistinct
                callTemporary_ne_objectParameter := callDistinct
                argumentCast := rfl
                classifyIsSt := rfl
                isStResolution := isStResolution
                isStCallee :=
                  Clight1Execution.IsShared.IsStExecution.callee isSt callDistinct
                    ids.release.secondCallTemporary locals temps
                condition := by rw [decision]; rfl }
            returnCast := rfl
            freeLocals := freed }
          result callerLocals callerTemps
  · have resultEquation : CertiLean.Runtime.RcModel.isExclusive rc = (rc == 1) := by
      simp only [CertiLean.Runtime.RcModel.isExclusive, decision, ↓reduceIte]
    rw [resultEquation]
    have isStValid : isStMemory.validBlock block := isStPreservation.validBlock entryValid
    have isStCount : DecRef.CountAt isStMemory block Offset.zero rc :=
      entryCount.of_preservesExistingBlocks entryValid isStPreservation
    obtain ⟨countMemory, ⟨⟨_, getRc⟩⟩, countPreservation⟩ :=
      DecRef.exists_getRcExecution program runtime objectLayout isStValid isStCount
    obtain ⟨finalMemory, freed⟩ :=
      ((invariant.ofPreservesExistingBlocks isStPreservation).ofPreservesExistingBlocks
        countPreservation).freeLocalsExists
        (Memory.functionEntry_localBlocksInjective program runtime entry)
    refine ⟨finalMemory, ?_, fun result callerLocals callerTemps => ⟨?_⟩⟩
    · apply ((entryPreservation.trans isStPreservation).trans countPreservation).freeList _
        freed
      intro range member memoryValid
      exact fresh range member memoryValid
    · let getRcCallee :
          RuntimeRefinement.InternalCalleeExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (DataRuntimeHeaderClight.exclusiveGetRcFunction
              (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
            (.pointer block Offset.zero) (Value.int rc.toUInt32)
            ids.release.projection.callTemporary locals
            (temps.set ids.release.secondCallTemporary
              (Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc)))
            isStMemory countMemory :=
        getRc.callee ids.release.projection.callTemporary locals
          (temps.set ids.release.secondCallTemporary
            (Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc)))
      let positive :
          Clight1Execution.IsShared.IsExclusivePositiveExecution (clightModel program runtime)
            (Laws.Clight1FunctionEntry program runtime)
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids) (.pointer block Offset.zero)
            (Scalar.valueOfBool (CertiLean.Runtime.RcModel.isSt rc))
            (Value.int rc.toUInt32) (Scalar.valueOfBool (rc == 1))
            (Scalar.valueOfBool (rc == 1))
            memory entryMemory isStMemory countMemory finalMemory :=
          { common :=
              { locals := locals
                temps := temps
                entry := entry
                parameter := parameter
                secondCallTemporary_ne_objectParameter := secondDistinct
                callTemporary_ne_objectParameter := callDistinct
                argumentCast := rfl
                classifyIsSt := rfl
                isStResolution := isStResolution
                isStCallee :=
                  Clight1Execution.IsShared.IsStExecution.callee isSt callDistinct
                    ids.release.secondCallTemporary locals temps
                condition := by rw [decision]; rfl }
            parameter := Laws.LocalRead.afterEntryPreservation entry parameter isStPreservation
            argumentCast := rfl
            classifyGetRc := rfl
            getRcResolution :=
              InternalFunctionProgram.resolveInternal
                ((Laws.globalEnvironment program runtime isStMemory).toProgramGlobalEnvironment
                  namesNodup)
                rfl getRcMember locals (absent _ getRcDistinct)
            getRcCallee := getRcCallee
            returnEvaluation :=
              .binary (.temp (value := Value.int rc.toUInt32)
                  (by simp [ClightSemantics.TempEnvironment.set])) .constInt
                (by rw [← equal_one]; rfl)
            returnCast := castBool_valueOfBool _ _
            freeLocals := freed }
      exact positive.callee result callerLocals callerTemps

/--
On an object whose field encodes the logical count `references`, one complete call of the
Clight1 `lean_is_exclusive` returns `RefCount.isExclusive references`.
-/
theorem exists_isExclusiveExecution_refCount
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (getRcMember :
      (ids.release.getRc,
          .function (.internal (DataRuntimeHeaderClight.getRcFunction ids.release))) ∈
        program.input.definitions)
    (isStMember :
      (ids.isSt,
          .function (.internal (DataRuntimeHeaderClight.isStFunction
            (DataRuntimeHeaderClight.exclusiveIdentifiers ids)))) ∈
        program.input.definitions)
    (secondDistinct :
      ids.release.secondCallTemporary ≠ ids.release.projection.objectParameter)
    (callDistinct :
      ids.release.projection.callTemporary ≠ ids.release.projection.objectParameter)
    (getRcDistinct : ids.release.getRc ≠ ids.release.projection.objectParameter)
    (isStDistinct : ids.isSt ≠ ids.release.projection.objectParameter)
    {memory : Memory.State} {block : Block} {rc : Int32}
    {references : CertiLean.Runtime.RefCount} (encodes : references.Encodes rc)
    (valid : memory.validBlock block)
    (count : DecRef.CountAt memory block Offset.zero rc) :
    ∃ finalMemory,
      memory.PreservesExistingBlocks finalMemory ∧
        ∀ (result : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)),
          Nonempty
            (RuntimeRefinement.InternalCalleeExecution (clightModel program runtime)
              (Laws.Clight1FunctionEntry program runtime)
              (DataRuntimeHeaderClight.isExclusiveFunction
                (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
              (.pointer block Offset.zero) (Scalar.valueOfBool references.isExclusive)
              result callerLocals callerTemps memory finalMemory) := by
  rw [encodes.isExclusive]
  exact exists_isExclusiveExecution program runtime objectLayout namesNodup getRcMember
    isStMember secondDistinct callDistinct getRcDistinct isStDistinct valid count

end Clight1

end CertiLean.CompCert.V318.Concrete.Runtime.IsExclusive
