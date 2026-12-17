/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Main.Calls
import CertiLean.Simulation.Concrete.Main.Decrement
import CertiLean.Simulation.Main.Tail

/-!
# Concrete generated-main returns

The error, exit-code and no-exit return paths of generated `main` and its
successful tail.
-/

/-!
## Generated-main error caller

This module constructs the complete generated-C error branch. The transparent
result-condition helper is executed through its exact internal Clight1 body.
Diagnostic reporting and the final ownership decrement remain explicit
runtime transitions because they can carry observable traces and runtime-owned
state changes.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Error

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Construct the exact final error branch from a represented error result and
the concrete runtime behavior of diagnostic reporting and ownership
decrement.
-/
theorem ofRepresentation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (errorEq :
      GeneratedMainSimulation.ReturnResultErrorLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (value error : Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        initialTemps initialMemory value)
    (initialInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals initialMemory)
    (representation :
      Result ids.projection value initialMemory (.error error))
    (showErrorBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header .resultShowError)
    (showError :
      ∀ {memory},
        Result ids.projection value memory (.error error) →
          GeneratedMainRuntimeContract.PreservingExecution
            (clightModel program runtime) LP64ClightContext.context
            .resultShowError [value] memory)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals value
        initialMemory) :
    Nonempty
      (GeneratedMainSimulation.ReturnResultErrorExecutionResources
        data conditionEq errorEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory) := by
  let conditionContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.ifThenElse
        (.tempVariable conditionEq.resultTemporary
          EmitC.ScalarClight.boolType)
        data.returnResult.thenStatement
        (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
            errorEq.showErrorFunctionIdentifier errorEq.resultIdentifier)
          (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
              errorEq.decrementFunctionIdentifier errorEq.resultIdentifier)
            errorEq.returnStatement)))
      continuation
  obtain ⟨condition⟩ :=
    Condition.ofRepresentation adapter conditionEq.resultIdentifier_eq
      conditionEq.functionIdentifier_eq conditionEq.resultTemporary
      program runtime
      programCertificate composites_eq functionEntryResources
      conditionContinuation initialTemps initialMemory value (.error error)
      readiness initialInvariant representation
  have conditionFalse :
      (clightModel program runtime).boolValue condition.call.resultValue
          EmitC.ScalarClight.boolType condition.finalMemory =
        some false := by
    rw [condition.resultValue_eq]
    exact Scalar.boolValueOfBool program runtime condition.finalMemory false
  let showErrorCall := showError condition.representation
  let showErrorExecution := showErrorCall.execution
  have decrementReadiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue)
        showErrorExecution.finalMemory value :=
    condition.readiness.preserve functionEntryResources
      showErrorCall.preserves
  have afterShowErrorInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals
        showErrorExecution.finalMemory := by
    rw [showErrorCall.finalMemory_eq]
    exact condition.invariant
  have owned :
      initialMemory.PreservesReservedBlocks decrement.footprint
        showErrorExecution.finalMemory := by
    rw [showErrorCall.finalMemory_eq]
    exact decrement.owned_of_preservesExistingBlocks condition.preservation
  obtain ⟨decrementExecution, localFrame⟩ :=
    decrement.exists_execution (program := program) owned
  have afterDecrementInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals
        decrementExecution.finalMemory :=
    afterShowErrorInvariant.ofPreservesReservedBlocks localFrame
      (fun lookup => ⟨_, _, lookup⟩)
  have blocksInjective :
      functionEntryResources.allocationResources.locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective
      program runtime functionEntryResources.entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    afterDecrementInvariant.freeLocalsExists blocksInjective
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program runtime) adapter.program := by
    simpa only [← programInput_eq] using
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program runtime
  have returnCast :
      (clightModel program runtime).cast
          (.int (UInt32.ofNat 1))
          ScalarClight.one.typeOf
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some (.int (UInt32.ofNat 1)) := by
    rw [generatedCertificate.returnType]
    rfl
  exact ⟨
    GeneratedMainReturnErrorResources.ofReadiness
      adapter conditionEq errorEq functionEntryResources globalLaws
      (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
        program runtime)
      continuation initialTemps initialMemory value condition.finalMemory
      condition.call conditionFalse condition.readiness showErrorBoundary
      showErrorExecution decrementReadiness decrementHeader decrementExecution
      (.int (UInt32.ofNat 1)) finalMemory returnCast freeLocals⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Error

/-!
## Generated-main exit-code caller

This module constructs the complete generated-C success branch for an entry
point that returns an explicit process exit code. It executes the exact
internal `lean_io_result_get_value` and `lean_unbox_uint32` Clight1 bodies,
stores the converted word in the generated `ret` local, follows the final
ownership decrement, and returns the stored value after local-frame cleanup.

The final `lean_dec_ref(res)` is the owned-object decrement of the result
(`DecRefRuntimeLayer.OwnedDecrement`): it runs from every memory that keeps
the blocks the result owns, and keeps every caller local. The transparent
source-stage helpers are discharged here from their concrete object
representations and exact internal bodies.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.ExitCode

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Construct the complete exact explicit-exit-code branch from a represented
successful `IO.Result`, its represented boxed `UInt32` payload, and the
narrow runtime behavior of the final ownership decrement. The branch returns
the C `int` of the exit code.
-/
theorem ofRepresentation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (exitEq :
      GeneratedMainSimulation.ReturnResultExitCodeLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (value boxed : Value)
    (exitCode : UInt32)
    (readiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        initialTemps initialMemory value)
    (initialInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals initialMemory)
    (representation :
      Result ids.projection value initialMemory (.ok boxed))
    (boxedRepresentation :
      BoxedUInt32 boxed initialMemory exitCode)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals value
        initialMemory) :
    ∃ resources :
      GeneratedMainSimulation.ReturnResultExitCodeExecutionResources
        data conditionEq exitEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory,
      resources.returnedValue = Value.int exitCode := by
  let conditionContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.ifThenElse
        (.tempVariable conditionEq.resultTemporary
          EmitC.ScalarClight.boolType)
        (.sequence exitEq.declarationStatement
          (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
              exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
            (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier)))
        data.returnResult.elseStatement)
      continuation
  obtain ⟨condition⟩ :=
    Condition.ofRepresentation adapter conditionEq.resultIdentifier_eq
      conditionEq.functionIdentifier_eq conditionEq.resultTemporary
      program runtime
      programCertificate composites_eq functionEntryResources
      conditionContinuation initialTemps initialMemory value (.ok boxed)
      readiness initialInvariant representation
  have conditionTrue :
      (clightModel program runtime).boolValue condition.call.resultValue
          EmitC.ScalarClight.boolType condition.finalMemory =
        some true := by
    rw [condition.resultValue_eq]
    exact Scalar.boolValueOfBool program runtime condition.finalMemory true

  let declarationContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
          exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
        (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier))
      continuation
  let unboxContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.call (some exitEq.unboxTemporary)
        (GeneratedMainSimulation.unboxUInt32Function
          LP64ClightContext.context exitEq.unboxFunctionIdentifier)
        [.tempVariable exitEq.getValueTemporary
          (GeneratedMain.objectPointerType LP64ClightContext.context)])
      (.sequence
        (.assign
          (.variable exitEq.returnIdentifier
            EntryAdapter.signedIntType)
          (.tempVariable exitEq.unboxTemporary
            ScalarClight.uint32Type))
        declarationContinuation)

  obtain ⟨getValueBodyMemory, getValueCallMemory, getValueMemory,
      ⟨getValueExecution⟩, getValuePreservation⟩ :=
    Represented.Inline.resultGetValue
      program runtime programCertificate composites_eq
      condition.representation
  have getValueLocalAbsent :
      functionEntryResources.allocationResources.locals
          ids.resultGetValue =
        none :=
    functionEntryResources.allocationResources.localAbsentOfSourceName
      (name := "lean_io_result_get_value")
      (identifier := ids.resultGetValue)
      (by rfl) (by decide) (by decide) (by decide) (by decide)
  have getValueArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue)
        condition.finalMemory
        [GeneratedMain.resultExpression
          LP64ClightContext.context exitEq.resultIdentifier]
        [InlineHeaderClight.objectPointerType ids] [value] := by
    have objectPointerType_eq :
        GeneratedMain.objectPointerType LP64ClightContext.context =
          InlineHeaderClight.objectPointerType ids := by
      rfl
    simpa only [objectPointerType_eq] using
      condition.readiness.objectArgument exitEq.resultIdentifier_eq
  let internalGetValue :=
    Caller.Inline.resultGetValue
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := unboxContinuation)
      program runtime programCertificate exitEq.getValueTemporary
      (GeneratedMain.resultExpression
        LP64ClightContext.context exitEq.resultIdentifier)
      getValueLocalAbsent getValueArguments getValueExecution
  have getValueFunctionIdentifier_eq :
      exitEq.getValueFunctionIdentifier = ids.resultGetValue :=
    Option.some.inj
      (exitEq.getValueFunctionIdentifier_eq.symm.trans (by rfl))
  let getValue :
      GeneratedMainSimulation.ResolvedCallResultResources
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function unboxContinuation
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue)
        condition.finalMemory getValueMemory exitEq.getValueTemporary
        (GeneratedMainSimulation.ioResultGetValueFunction
          LP64ClightContext.context exitEq.getValueFunctionIdentifier)
        [GeneratedMain.resultExpression
          LP64ClightContext.context exitEq.resultIdentifier]
        [GeneratedMain.objectPointerType LP64ClightContext.context]
        (GeneratedMain.objectPointerType LP64ClightContext.context)
        Clight.defaultCallingConvention := {
    calledFunction := internalGetValue.calledFunction
    functionValue := internalGetValue.functionValue
    resultValue := boxed
    argumentValues := internalGetValue.argumentValues
    calleeTraces := internalGetValue.calleeTraces
    classify := by
      simpa [ids, getValueFunctionIdentifier_eq,
        GeneratedMainSimulation.ioResultGetValueFunction,
        GeneratedMainSimulation.objectUnaryFunctionType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.functionExpression,
        ObjectHeaderIdentifiers.unaryFunctionType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalGetValue.classify
    evaluateFunction := by
      simpa [ids, getValueFunctionIdentifier_eq,
        GeneratedMainSimulation.ioResultGetValueFunction,
        GeneratedMainSimulation.objectUnaryFunctionType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.functionExpression,
        ObjectHeaderIdentifiers.unaryFunctionType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalGetValue.evaluateFunction
    evaluateArguments := by
      simpa [GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalGetValue.evaluateArguments
    findFunction := internalGetValue.findFunction
    functionType := by
      simpa [ids,
        GeneratedMainSimulation.objectUnaryFunctionType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        ObjectHeaderIdentifiers.unaryFunctionType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalGetValue.functionType
    executeCallee := internalGetValue.executeCallee
  }
  have getValueReadiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        ((initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue).set exitEq.getValueTemporary
            getValue.resultValue)
        getValueMemory value := by
    simpa using
      condition.readiness.preserveExistingBlocks
        functionEntryResources condition.invariant
        getValuePreservation
  have getValueInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals getValueMemory :=
    GeneratedMainResultPreservation.invariant_preserved
      condition.invariant getValuePreservation
  have boxedAfterGetValue :
      BoxedUInt32 boxed getValueMemory exitCode := by
    simpa [BoxedUInt32] using boxedRepresentation
  have boxedCanonical :
      CertiLean.CompCert.V318.Concrete.Scalar.CanonicalFor
        (InlineHeaderClight.objectPointerType ids) boxed := by
    rcases representation with
      ⟨_block, _offset, _result_eq, _valid, _tagRead, _payloadRead,
        payloadCanonical⟩
    simpa [ids, InlineHeaderClight.objectPointerType,
      InlineHeaderClight.objectType,
      ObjectHeaderIdentifiers.objectPointerType,
      GeneratedMainRuntimeContract.IOResultView.payload] using payloadCanonical

  obtain ⟨unboxBodyMemory, unboxBodyCallMemory, unboxCallMemory,
      ⟨unboxExecution⟩, unboxPreservation⟩ :=
    Represented.Inline.unboxUInt32
      program runtime programCertificate boxedAfterGetValue
  have unboxLocalAbsent :
      functionEntryResources.allocationResources.locals
          ids.unboxUInt32 =
        none :=
    functionEntryResources.allocationResources.localAbsentOfSourceName
      (name := "lean_unbox_uint32")
      (identifier := ids.unboxUInt32)
      (by rfl) (by decide) (by decide) (by decide) (by decide)
  have unboxArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        ((initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue).set exitEq.getValueTemporary
            getValue.resultValue)
        getValueMemory
        [.tempVariable exitEq.getValueTemporary
          (GeneratedMain.objectPointerType LP64ClightContext.context)]
        [InlineHeaderClight.objectPointerType ids] [boxed] := by
    have evaluateTemp :
        ClightSemantics.EvalExpr (clightModel program runtime)
          functionEntryResources.allocationResources.locals
          ((initialTemps.set conditionEq.resultTemporary
            condition.call.resultValue).set exitEq.getValueTemporary
              getValue.resultValue)
          getValueMemory
          (.tempVariable exitEq.getValueTemporary
            (GeneratedMain.objectPointerType LP64ClightContext.context))
          boxed :=
      .temp (by
        simp [ClightSemantics.TempEnvironment.set, getValue])
    have castTemp :
        (clightModel program runtime).cast boxed
            (GeneratedMain.objectPointerType LP64ClightContext.context)
            (InlineHeaderClight.objectPointerType ids)
            getValueMemory =
          some boxed := by
      simpa [ids, Clight.Expr.typeOf,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        Scalar.canonicalObjectPointerIdentityCast
          program runtime getValueMemory boxed
          boxedCanonical
    exact .cons evaluateTemp castTemp .nil
  let internalUnbox :=
    Caller.Inline.unboxUInt32
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation :=
        ClightSemantics.Continuation.sequence
          (.assign
            (.variable exitEq.returnIdentifier
              EntryAdapter.signedIntType)
            (.tempVariable exitEq.unboxTemporary
              ScalarClight.uint32Type))
          declarationContinuation)
      program runtime programCertificate exitEq.unboxTemporary
      (.tempVariable exitEq.getValueTemporary
        (GeneratedMain.objectPointerType LP64ClightContext.context))
      unboxLocalAbsent unboxArguments unboxExecution
  have unboxFunctionIdentifier_eq :
      exitEq.unboxFunctionIdentifier = ids.unboxUInt32 :=
    Option.some.inj
      (exitEq.unboxFunctionIdentifier_eq.symm.trans (by rfl))
  let unboxCall :
      GeneratedMainSimulation.ResolvedCallResultResources
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.assign
            (.variable exitEq.returnIdentifier
              EntryAdapter.signedIntType)
            (.tempVariable exitEq.unboxTemporary
              ScalarClight.uint32Type))
          declarationContinuation)
        functionEntryResources.allocationResources.locals
        ((initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue).set exitEq.getValueTemporary
            getValue.resultValue)
        getValueMemory unboxCallMemory exitEq.unboxTemporary
        (GeneratedMainSimulation.unboxUInt32Function
          LP64ClightContext.context exitEq.unboxFunctionIdentifier)
        [.tempVariable exitEq.getValueTemporary
          (GeneratedMain.objectPointerType LP64ClightContext.context)]
        [GeneratedMain.objectPointerType LP64ClightContext.context]
        ScalarClight.uint32Type
        Clight.defaultCallingConvention := {
    calledFunction := internalUnbox.calledFunction
    functionValue := internalUnbox.functionValue
    resultValue := .int exitCode
    argumentValues := internalUnbox.argumentValues
    calleeTraces := internalUnbox.calleeTraces
    classify := by
      simpa [ids, unboxFunctionIdentifier_eq,
        GeneratedMainSimulation.unboxUInt32Function,
        GeneratedMainSimulation.objectUnaryFunctionType,
        ScalarClight.uint32Type,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.functionExpression,
        ObjectHeaderIdentifiers.unaryFunctionType,
        LeanObjectTagClight.uint32Type,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalUnbox.classify
    evaluateFunction := by
      simpa [ids, unboxFunctionIdentifier_eq,
        GeneratedMainSimulation.unboxUInt32Function,
        GeneratedMainSimulation.objectUnaryFunctionType,
        ScalarClight.uint32Type,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.functionExpression,
        ObjectHeaderIdentifiers.unaryFunctionType,
        LeanObjectTagClight.uint32Type,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalUnbox.evaluateFunction
    evaluateArguments := by
      simpa [GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalUnbox.evaluateArguments
    findFunction := internalUnbox.findFunction
    functionType := by
      simpa [ids,
        GeneratedMainSimulation.objectUnaryFunctionType,
        ScalarClight.uint32Type,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        ObjectHeaderIdentifiers.unaryFunctionType,
        LeanObjectTagClight.uint32Type,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ObjectHeaderIdentifiers.objectPointerType] using
        internalUnbox.functionType
    executeCallee := internalUnbox.executeCallee
  }
  have unboxReadiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        (((initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue).set exitEq.getValueTemporary
            getValue.resultValue).set exitEq.unboxTemporary
              unboxCall.resultValue)
        unboxCallMemory value := by
    simpa using
      getValueReadiness.preserveExistingBlocks
        functionEntryResources getValueInvariant unboxPreservation
  have unboxInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals unboxCallMemory :=
    GeneratedMainResultPreservation.invariant_preserved
      getValueInvariant unboxPreservation
  have returnIdentifier_eq :
      exitEq.returnIdentifier =
        data.variableLowering.returnIdentifier :=
    Option.some.inj
      (exitEq.returnIdentifier_eq.symm.trans
        data.variableLowering.returnIdentifier_eq)
  have returnLookup :
      functionEntryResources.allocationResources.locals
          exitEq.returnIdentifier =
        some
          (functionEntryResources.allocationResources.returnBlock,
            EntryAdapter.signedIntType) := by
    rw [returnIdentifier_eq]
    exact functionEntryResources.allocationResources.returnLookup
  obtain ⟨assignmentMemory, assignResult⟩ :=
    unboxInvariant.toStoresAvailable.scalar
      (value := (.int exitCode : Value))
      (by exact .int .i32 .signed Clight.noAttr)
      returnLookup
  have evaluateLeft :
      ClightSemantics.EvalLValue (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        ((((initialTemps.set conditionEq.resultTemporary
          condition.call.resultValue).set exitEq.getValueTemporary
            getValue.resultValue).set exitEq.unboxTemporary
              unboxCall.resultValue))
        unboxCallMemory
        (.variable exitEq.returnIdentifier EntryAdapter.signedIntType)
        functionEntryResources.allocationResources.returnBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield :=
    .local returnLookup
  have assignmentCast :
      (clightModel program runtime).cast unboxCall.resultValue
          ScalarClight.uint32Type
          EntryAdapter.signedIntType unboxCallMemory =
        some (.int exitCode) := by
    change
      (clightModel program runtime).cast (.int exitCode)
          ScalarClight.uint32Type
          EntryAdapter.signedIntType unboxCallMemory =
        some (.int exitCode)
    simpa [ScalarClight.uint32Type,
      LeanObjectTagClight.uint32Type] using
      Scalar.uint32ToSignedIntCast
        program runtime unboxCallMemory exitCode
  let unbox :=
    Caller.Inline.withAssignment unboxCall (.int exitCode)
      functionEntryResources.allocationResources.returnBlock
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield evaluateLeft
      assignmentCast assignResult
  have assignmentInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals assignmentMemory :=
    unboxInvariant.assign assignResult
  have owned :
      initialMemory.PreservesReservedBlocks decrement.footprint
        assignmentMemory :=
    (decrement.owned_of_preservesExistingBlocks
        (condition.preservation.trans
          (getValuePreservation.trans unboxPreservation))).assignLocation
      (fun member =>
        decrement.footprint_notLocal _ member ⟨_, _, returnLookup⟩)
      assignResult
  obtain ⟨decrementExecution, localFrame⟩ :=
    decrement.exists_execution (program := program) owned
  have afterDecrementInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals
        decrementExecution.finalMemory :=
    assignmentInvariant.ofPreservesReservedBlocks localFrame
      (fun lookup => ⟨_, _, lookup⟩)
  have blocksInjective :
      functionEntryResources.allocationResources.locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective
      program runtime functionEntryResources.entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    afterDecrementInvariant.freeLocalsExists blocksInjective
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program runtime) adapter.program := by
    simpa only [← programInput_eq] using
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program runtime
  have convertedCasted :
      ClightSemantics.CastedValue (clightModel program runtime)
        EntryAdapter.signedIntType (.int exitCode) :=
    (CertiLean.CompCert.V318.Concrete.Laws.byValueAssignment
      program runtime).castedAfterCast assignmentCast
  have returnCast :
      (clightModel program runtime).cast
          (.int exitCode) EntryAdapter.signedIntType
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some (.int exitCode) := by
    rw [generatedCertificate.returnType]
    exact convertedCasted decrementExecution.finalMemory
  exact ⟨
    GeneratedMainReturnExitCodeResources.ofReadiness
      adapter conditionEq exitEq functionEntryResources
      (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
        program runtime)
      (CertiLean.CompCert.V318.Concrete.Laws.byValueAssignment
        program runtime)
      globalLaws
      (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
        program runtime)
      continuation initialTemps initialMemory value condition.finalMemory
      condition.call conditionTrue getValueMemory getValue unboxCallMemory
      assignmentMemory unbox rfl rfl rfl unboxReadiness decrementHeader
      decrementExecution
      ((localFrame.agrees _ ⟨_, _, returnLookup⟩).dereferencePreservation
        EntryAdapter.signedIntType _ _)
      (.int exitCode) finalMemory returnCast freeLocals, rfl⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.ExitCode

/-!
## Generated-main no-exit caller

This module constructs the complete generated-C success branch for an entry
point that does not return an explicit process exit code. The transparent
result-condition helper is executed through its exact internal Clight1 body,
and the generated `ret = 0` assignment is constructed from the concrete local
allocation invariant.

The final `lean_dec_ref(res)` is the owned-object decrement of the result
(`DecRefRuntimeLayer.OwnedDecrement`); the frame it keeps, the caller's
locals, gives the read of `ret` at the final return.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.NoExit

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Construct the complete exact no-exit branch from a represented successful
`IO.Result` and the narrow runtime behavior of the final ownership decrement.
-/
theorem ofRepresentation
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (noExitEq :
      GeneratedMainSimulation.ReturnResultNoExitLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (value payload : Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        initialTemps initialMemory value)
    (initialInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals initialMemory)
    (representation :
      Result ids.projection value initialMemory (.ok payload))
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals value
        initialMemory) :
    Nonempty
      (GeneratedMainSimulation.ReturnResultNoExitExecutionResources
        data conditionEq noExitEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory) := by
  let conditionContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.ifThenElse
        (.tempVariable conditionEq.resultTemporary
          EmitC.ScalarClight.boolType)
        (.sequence noExitEq.assignmentStatement
          (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
              noExitEq.decrementFunctionIdentifier noExitEq.resultIdentifier)
            (GeneratedMainSimulation.returnVariableStatement noExitEq.returnIdentifier)))
        data.returnResult.elseStatement)
      continuation
  obtain ⟨condition⟩ :=
    Condition.ofRepresentation adapter conditionEq.resultIdentifier_eq
      conditionEq.functionIdentifier_eq conditionEq.resultTemporary
      program runtime
      programCertificate composites_eq functionEntryResources
      conditionContinuation initialTemps initialMemory value (.ok payload)
      readiness initialInvariant representation
  have conditionTrue :
      (clightModel program runtime).boolValue condition.call.resultValue
          EmitC.ScalarClight.boolType condition.finalMemory =
        some true := by
    rw [condition.resultValue_eq]
    exact Scalar.boolValueOfBool program runtime condition.finalMemory true
  have returnIdentifier_eq :
      noExitEq.returnIdentifier =
        data.variableLowering.returnIdentifier :=
    Option.some.inj
      (noExitEq.returnIdentifier_eq.symm.trans
        data.variableLowering.returnIdentifier_eq)
  have returnLookup :
      functionEntryResources.allocationResources.locals
          noExitEq.returnIdentifier =
        some
          (functionEntryResources.allocationResources.returnBlock,
            EntryAdapter.signedIntType) := by
    rw [returnIdentifier_eq]
    exact functionEntryResources.allocationResources.returnLookup
  obtain ⟨assignmentMemory, assignZero⟩ :=
    condition.invariant.toStoresAvailable.scalar
      (value := (.int (UInt32.ofNat 0) : Value))
      (by exact .int .i32 .signed Clight.noAttr)
      returnLookup
  have assignmentInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals assignmentMemory :=
    condition.invariant.assign assignZero
  have owned :
      initialMemory.PreservesReservedBlocks decrement.footprint
        assignmentMemory :=
    (decrement.owned_of_preservesExistingBlocks
        condition.preservation).assignLocation
      (fun member =>
        decrement.footprint_notLocal _ member ⟨_, _, returnLookup⟩)
      assignZero
  obtain ⟨decrementExecution, localFrame⟩ :=
    decrement.exists_execution (program := program) owned
  have afterDecrementInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals
        decrementExecution.finalMemory :=
    assignmentInvariant.ofPreservesReservedBlocks localFrame
      (fun lookup => ⟨_, _, lookup⟩)
  have blocksInjective :
      functionEntryResources.allocationResources.locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective
      program runtime functionEntryResources.entry
  obtain ⟨finalMemory, freeLocals⟩ :=
    afterDecrementInvariant.freeLocalsExists blocksInjective
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program runtime) adapter.program := by
    simpa only [← programInput_eq] using
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program runtime
  have zeroCast :
      (clightModel program runtime).cast
          ((clightModel program runtime).intValue (UInt32.ofNat 0))
          EntryAdapter.zeroArgument.typeOf
          EntryAdapter.signedIntType condition.finalMemory =
        some (.int (UInt32.ofNat 0)) := by
    exact
      (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
        program runtime).signedZeroCasted condition.finalMemory
  have returnCast :
      (clightModel program runtime).cast
          (.int (UInt32.ofNat 0)) EntryAdapter.signedIntType
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some (.int (UInt32.ofNat 0)) := by
    rw [generatedCertificate.returnType]
    exact
      (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
        program runtime).signedZeroCasted decrementExecution.finalMemory
  exact ⟨
    GeneratedMainReturnNoExitResources.ofReadiness
      adapter conditionEq noExitEq functionEntryResources
      (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
        program runtime)
      (CertiLean.CompCert.V318.Concrete.Laws.byValueAssignment program runtime)
      globalLaws
      (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
        program runtime)
      continuation initialTemps initialMemory value condition.finalMemory
      condition.call conditionTrue condition.readiness assignmentMemory
      (.int (UInt32.ofNat 0)) zeroCast assignZero decrementHeader
      decrementExecution
      ((localFrame.agrees _ ⟨_, _, returnLookup⟩).dereferencePreservation
        EntryAdapter.signedIntType _ _)
      (.int (UInt32.ofNat 0)) finalMemory returnCast freeLocals⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.NoExit

/-!
## Successful generated-main tail

This module composes task-manager finalization with the three exact
generated-C result paths. The callback supplies one concrete `IO.Result`
representation at the memory reached after `lean_run_main` stores `res`.
Finalization transports that representation unchanged, after which the
transparent result helpers execute through their internal Clight1 bodies.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Common state after the concrete task-manager finalizer. The generated `res`
local remains readable, caller locals retain their allocation invariant, and
the callback result retains its exact object representation.
-/
structure Finalized
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory)
    (view : GeneratedMainRuntimeContract.IOResultView Value) : Type where
  resources :
    GeneratedMainSuccessfulTailResources.Finalized data conditionEq
      successEq (clightModel program runtime)
      (Clight1FunctionEntry program runtime) continuation
      functionEntryResources.allocationResources.locals initialTemps
      initialMemory success
  invariant :
    Memory.LocalAllocationInvariant program.composites
      functionEntryResources.allocationResources.locals
      resources.finalize.finalMemory
  representation :
    Result ids.projection success.runMain.convertedValue
      resources.finalize.finalMemory view
  /-- `lean_finalize_task_manager()` leaves the memory unchanged. -/
  finalMemory_eq :
    resources.finalize.finalMemory = success.finalMemory

/--
Execute task-manager finalization through one generated-main runtime contract
and retain all concrete caller and object facts at the final result test.
-/
noncomputable def finalize
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programInput_eq : program.input = adapter.program)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory)
    (successInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals success.finalMemory)
    (view : GeneratedMainRuntimeContract.IOResultView Value)
    (successRepresentation :
      Result ids.projection success.runMain.convertedValue
        success.finalMemory view)
    (finalizeLowering :
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
    (finalizeBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header .finalizeTaskManager)
    (runtimeContract :
      GeneratedMainRuntimeContract.Contract
        (clightModel program runtime) LP64ClightContext.context) :
    Finalized adapter conditionEq successEq program runtime
      functionEntryResources continuation initialTemps initialMemory success
      view := by
  let finalizeCall := runtimeContract.finalizeTaskManager success.finalMemory
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program runtime) adapter.program := by
    simpa only [← programInput_eq] using
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program runtime
  let resources :=
    GeneratedMainSuccessfulTailResources.finalize
      (functionEntry := Clight1FunctionEntry program runtime)
      adapter conditionEq successEq functionEntryResources
      (CertiLean.CompCert.V318.Concrete.Laws.byValueAssignment program runtime)
      globalLaws
      (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
        program runtime)
      continuation success finalizeLowering finalizeBoundary
      finalizeCall.execution finalizeCall.preserves
  have finalMemory_eq :
      resources.finalize.finalMemory = success.finalMemory := by
    exact finalizeCall.finalMemory_eq
  exact {
    resources
    invariant := by
      rw [finalMemory_eq]
      exact successInvariant
    representation := by
      rw [finalMemory_eq]
      exact successRepresentation
    finalMemory_eq
  }

/-- Complete the represented success-without-exit-code path. -/
theorem noExit
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (returnCondition :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (noExitEq :
      GeneratedMainSimulation.ReturnResultNoExitLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      EmittedProgram.Certificate program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    {success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory}
    {payload : Value}
    (finalized :
      Finalized adapter conditionEq successEq program runtime
        functionEntryResources continuation initialTemps initialMemory success
        (.ok payload))
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals success.runMain.convertedValue
        finalized.resources.finalize.finalMemory) :
    Nonempty
      (GeneratedMainBodyExecution.SuccessfulSuffixTailExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime) continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory success) := by
  obtain ⟨returnResult⟩ :=
    NoExit.ofRepresentation adapter returnCondition noExitEq
      program runtime programCertificate programInput_eq composites_eq
      functionEntryResources continuation success.finalTemps
      finalized.resources.finalize.finalMemory
      success.runMain.convertedValue payload finalized.resources.readiness
      finalized.invariant finalized.representation decrementHeader
      decrement
  exact ⟨{
    finalizeLowering := finalized.resources.finalizeLowering
    finalize := finalized.resources.finalize
    returnResult := .noExit returnResult
  }⟩

/--
Complete the represented success-with-explicit-exit-code path; the tail
returns the C `int` of the exit code.
-/
theorem exitCode
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (returnCondition :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (exitEq :
      GeneratedMainSimulation.ReturnResultExitCodeLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      EmittedProgram.Certificate program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    {success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory}
    {boxed : Value}
    (exitValue : UInt32)
    (finalized :
      Finalized adapter conditionEq successEq program runtime
        functionEntryResources continuation initialTemps initialMemory success
        (.ok boxed))
    (boxedRepresentation :
      BoxedUInt32 boxed finalized.resources.finalize.finalMemory exitValue)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals success.runMain.convertedValue
        finalized.resources.finalize.finalMemory) :
    ∃ tail :
      GeneratedMainBodyExecution.SuccessfulSuffixTailExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime) continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory success,
      tail.returnResult.returnedValue = Value.int exitValue := by
  obtain ⟨returnResult, returned⟩ :=
    ExitCode.ofRepresentation adapter returnCondition exitEq
      program runtime programCertificate programInput_eq composites_eq
      functionEntryResources continuation success.finalTemps
      finalized.resources.finalize.finalMemory
      success.runMain.convertedValue boxed exitValue
      finalized.resources.readiness finalized.invariant
      finalized.representation boxedRepresentation decrementHeader
      decrement
  exact ⟨{
    finalizeLowering := finalized.resources.finalizeLowering
    finalize := finalized.resources.finalize
    returnResult := .exitCode returnResult
  }, returned⟩

/-- Complete the represented error-reporting path. -/
theorem error
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary LP64ClightContext.context header main}
    (adapter : EntryAdapter.Certificate executable)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (returnCondition :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (errorEq :
      GeneratedMainSimulation.ReturnResultErrorLoweringData data)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      EmittedProgram.Certificate program)
    (programInput_eq : program.input = adapter.program)
    (composites_eq :
      program.composites =
        Program.GeneratedMainInlineHeader.compositeEnvironment)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    {success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory}
    {errorValue : Value}
    (finalized :
      Finalized adapter conditionEq successEq program runtime
        functionEntryResources continuation initialTemps initialMemory success
        (.error errorValue))
    (showErrorBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header .resultShowError)
    (showError :
      ∀ {memory},
        Result ids.projection success.runMain.convertedValue memory
            (.error errorValue) →
          GeneratedMainRuntimeContract.PreservingExecution
            (clightModel program runtime) LP64ClightContext.context
            .resultShowError [success.runMain.convertedValue] memory)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      Runtime.DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals success.runMain.convertedValue
        finalized.resources.finalize.finalMemory) :
    Nonempty
      (GeneratedMainBodyExecution.SuccessfulSuffixTailExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime) continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory success) := by
  obtain ⟨returnResult⟩ :=
    Error.ofRepresentation adapter returnCondition errorEq
      program runtime programCertificate programInput_eq composites_eq
      functionEntryResources continuation success.finalTemps
      finalized.resources.finalize.finalMemory
      success.runMain.convertedValue errorValue
      finalized.resources.readiness finalized.invariant
      finalized.representation showErrorBoundary showError decrementHeader
      decrement
  exact ⟨{
    finalizeLowering := finalized.resources.finalizeLowering
    finalize := finalized.resources.finalize
    returnResult := .error returnResult
  }⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail
