/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Decrement
public import CertiLean.Simulation.Concrete.Main.DecRef

/-! # Internal `lean_dec` with an external `lean_dec_ref`

The checked decrement calls the scalar test and branches on its result.
The scalar branch is already covered by `DecScalarExecution`. The heap
branch runs an external drop inside the frame of the internal call.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution

/-- The external declaration `void lean_dec_ref(lean_object *)` at the identifiers `ids`, with
the external function `external`. -/
def decRefExternalFundef (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction) : Clight.Fundef :=
  .external external [ids.projection.objectPointerType] .void
    Clight.defaultCallingConvention

/--
The Clight1 heap path through `lean_dec` with an external `lean_dec_ref`: its entry
(`DecEntryExecution`: enter the function and call the external `lean_is_scalar` on `o`), the
branch `!t` taken, and the call of the external
`lean_dec_ref` (`decRefExternalFundef ids external`) on `o`, whose transition goes from
`entryMemory` to `decrementedMemory` with the trace `decRefTrace`.
-/
structure DecHeapExternalExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : CtorReleaseHeaderClight.Identifiers)
    (external : Clight.ExternalFunction)
    (objectValue isScalarValue notScalarValue decRefResult : model.Value)
    (decRefTrace : model.Trace)
    (initialMemory entryMemory decrementedMemory finalMemory : model.Memory) :
    Type
    extends DecEntryExecution model functionEntry ids objectValue isScalarValue
      notScalarValue initialMemory entryMemory where
  condition :
    model.boolValue notScalarValue CtorReleaseHeaderClight.signedIntType
        entryMemory =
      some true
  classifyDecRef :
    model.classifyFunction
        (CtorReleaseHeaderClight.decRefFunctionExpression ids).typeOf =
      some
        ([ids.projection.objectPointerType], .void,
          Clight.defaultCallingConvention)
  decRefResolution :
    LeanObjectTagClight.GlobalFundefResolution model locals entryMemory ids.decRef
      (decRefExternalFundef ids external)
  decRefExternal :
    model.externalCall external [objectValue] entryMemory decRefTrace decRefResult
      decrementedMemory
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) decrementedMemory finalMemory

/--
A Clight1 heap-path call of `lean_dec` with an external `lean_dec_ref` runs from the call state
to the caller's `skip` with the traces `decHeapTraces` of the external call's trace, the caller's
locals and temporaries and the call's final memory `finalMemory`.
-/
theorem DecHeapExternalExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {objectValue isScalarValue notScalarValue decRefResult : model.Value}
    {decRefTrace : model.Trace}
    {initialMemory entryMemory decrementedMemory finalMemory : model.Memory}
    (execution :
      DecHeapExternalExecution model functionEntry ids external objectValue isScalarValue
        notScalarValue decRefResult decRefTrace initialMemory entryMemory decrementedMemory
        finalMemory)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (DataRuntimeHeaderClight.decFunction ids)) [objectValue]
        (.call none caller callerLocals callerTemps continuation)
        initialMemory)
      (decHeapTraces model (AdaptedHeader.isScalarTraces model)
        [decRefTrace, model.emptyTrace])
      (.executing caller .skip continuation callerLocals callerTemps
        finalMemory) := by
  have isScalarSteps :=
    isScalarCall_steps (functionEntry := functionEntry) (temps := execution.temps)
      execution.parameter execution.argumentCast execution.classifyIsScalar
      execution.isScalarResolution execution.scalarTest
  have conditionEvaluation :=
    notScalarCondition_eval (locals := execution.locals) (temps := execution.temps)
      (ids := ids) execution.logicalNot
  have decRefSteps :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.executing (DataRuntimeHeaderClight.decFunction ids) (decRefCall ids)
            continuation execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            entryMemory)
          (model.emptyTrace :: [decRefTrace, model.emptyTrace])
          (.executing (DataRuntimeHeaderClight.decFunction ids) .skip continuation
            execution.locals
            (execution.temps.set ids.projection.callTemporary isScalarValue)
            decrementedMemory) := by
    intro continuation
    clight_steps [execution.classifyDecRef,
      execution.decRefResolution.evaluation
        (execution.temps.set ids.projection.callTemporary isScalarValue),
      objectArgumentList
        (temps := execution.temps.set ids.projection.callTemporary isScalarValue)
        execution.parameter execution.argumentCast,
      execution.decRefResolution.findFunction, execution.decRefExternal]
  clight_steps [execution.entry,
    decFunction_body ids execution.callTemporary_ne_objectParameter,
    isScalarSteps, conditionEvaluation, execution.condition, decRefSteps,
    execution.freeLocals]

/-- Package the mixed decrement path as the unary internal call used by
the ordinary checked-decrement simulation. -/
def DecHeapExternalExecution.callee
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {objectValue isScalarValue notScalarValue decRefResult : model.Value}
    {decRefTrace : model.Trace}
    {initialMemory entryMemory decrementedMemory finalMemory : model.Memory}
    (execution :
      DecHeapExternalExecution model functionEntry ids external objectValue isScalarValue
        notScalarValue decRefResult decRefTrace initialMemory entryMemory decrementedMemory
        finalMemory)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    CtorReleaseExecution.UnaryVoidInternalCalleeExecution model functionEntry
      (DataRuntimeHeaderClight.decFunction ids) objectValue callerLocals callerTemps
      initialMemory finalMemory where
  traces := decHeapTraces model (AdaptedHeader.isScalarTraces model)
    [decRefTrace, model.emptyTrace]
  execute := fun caller continuation =>
    execution.steps caller callerLocals callerTemps continuation

end CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

namespace DecRef

open CertiLean.EmitC.CtorReleaseHeaderClight in
/-- Enter the Clight `lean_dec` and run its external `lean_dec_ref` on a
pointer. The supplied transition keeps the fresh local slots and proves
the caller's postcondition after those slots are freed. This separates
the Clight control flow from the choice of reference-count invariant. -/
theorem exists_decHeapExternalExecutionWith (program : CheckedProgram)
    (runtime : Runtime.Interface) {ids : Identifiers}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions)
    (decRefMember :
      (ids.decRef,
          .function
            (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef ids
              (DecRefRuntimeLayer.external LP64ClightContext.context))) ∈
        program.input.definitions)
    (callDistinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (isScalarDistinct : ids.isScalar ≠ ids.projection.objectParameter)
    (decRefDistinct : ids.decRef ≠ ids.projection.objectParameter)
    {memory : Memory.State} {block : Block}
    (isScalarHeap :
      ∀ memory : Memory.State,
        runtime.externalCall AdaptedHeader.isScalar [.pointer block Offset.zero] memory
          runtime.emptyTrace (.int (UInt32.ofNat 0)) memory)
    {post : Memory.State → Prop}
    (drop : ∀ inner, memory.PreservesExistingBlocks inner →
      ∃ dropped, runtime.externalCall (DecRefRuntimeLayer.external LP64ClightContext.context)
          [.pointer block Offset.zero] inner runtime.emptyTrace .undefined dropped ∧
        inner.PreservesReservedBlocks (fun b => ¬ memory.validBlock b) dropped ∧
        ∀ (ranges : List (Block × Int × Int)) final, (∀ range ∈ ranges, ¬ memory.validBlock range.1) →
          dropped.freeList ranges = some final → post final) :
    ∃ finalMemory,
      Nonempty
          (Σ entryMemory, Σ decrementedMemory,
            GeneratedMain.Clight1Execution.RefCount.DecHeapExternalExecution
              (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
              ids (DecRefRuntimeLayer.external LP64ClightContext.context)
              (.pointer block Offset.zero) (.int (UInt32.ofNat 0))
              (.int (UInt32.ofNat 1)) .undefined (clightModel program runtime).emptyTrace
              memory entryMemory decrementedMemory finalMemory) ∧
      post finalMemory := by
  obtain ⟨entryLocals, temps, entryMemory, entry⟩ :=
    Laws.GeneratedMain.Clight1Execution.Entry.unary_nonempty program runtime
      (GeneratedMain.DataRuntimeHeaderClight.decFunction ids)
      ids.projection.objectParameter ids.projection.objectPointerType (.pointer block Offset.zero)
      memory rfl rfl (.pointer _ _)
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  let parameter :=
    Laws.GeneratedMain.Clight1Execution.Parameters.singleton entry rfl
      ((Laws.pointerMemory program runtime).pointerAssignmentReadback _ _ block Offset.zero)
  have absent :
      ∀ identifier, identifier ≠ ids.projection.objectParameter →
        entryLocals identifier = none := by
    intro identifier distinct
    apply entry.localAbsent
    show identifier ∉ [ids.projection.objectParameter]
    simpa using distinct
  obtain ⟨decrementedMemory, decRefExternal, frame, finish⟩ :=
    drop entryMemory entryPreservation
  have fresh := Memory.functionEntry_blocksOfLocalsFresh program runtime entry
  have localsOutside :
      ∀ {identifier localBlock type}, entryLocals identifier = some (localBlock, type) →
        ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact fresh _ (List.mem_map.mpr ⟨(identifier, localBlock, type),
      (entryLocals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  have decrementedInvariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesReservedBlocks
      frame localsOutside
  obtain ⟨finalMemory, freed⟩ :=
    decrementedInvariant.freeLocalsExists
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  refine ⟨finalMemory, ⟨⟨entryMemory, decrementedMemory, ?_⟩⟩, finish _ _ fresh freed⟩
  exact
    { locals := entryLocals
      temps := temps
      entry := entry
      parameter := parameter
      callTemporary_ne_objectParameter := callDistinct
      argumentCast := rfl
      classifyIsScalar := rfl
      isScalarResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          entryLocals ids.isScalar (isScalarFundef ids) (absent _ isScalarDistinct)
          isScalarMember
      scalarTest := isScalarHeap entryMemory
      logicalNot := rfl
      condition := rfl
      classifyDecRef := rfl
      decRefResolution :=
        ((Laws.globalEnvironment program runtime entryMemory).toProgramGlobalEnvironment
            namesNodup).resolveFunction
          entryLocals ids.decRef _ (absent _ decRefDistinct) decRefMember
      decRefExternal := decRefExternal
      freeLocals := freed }

end DecRef

end CertiLean.CompCert.V318.Concrete.Runtime
