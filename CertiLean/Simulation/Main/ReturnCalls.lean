/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Main.Ops

/-!
# Generated-main return calls

Resources for the calls on generated `main`'s return paths: the error return,
the exit-code return, the zero return and unboxing of the `uint32` result.
-/

@[expose] public section

/-!
## Generated-main error-return resources

This module composes the final generated-C error path:

* `lean_io_result_is_ok(res)` returns false,
* `lean_io_result_show_error(res)` reports the payload,
* `lean_dec_ref(res)` releases the result object, and
* generated `main` returns integer one and frees its local frame.

Runtime executions and caller-frame preservation remain explicit inputs.
Declaration resolution, argument evaluation, call transitions, temporary
threading, and exact continuation nesting are derived here.
-/

namespace CertiLean.EmitC.GeneratedMainReturnErrorResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Build the complete exact generated-main error-return path from an already
resolved result-condition call and the exact readiness states needed by the
two following runtime calls.
-/
noncomputable def ofReadiness
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (adapter : EntryAdapter.Certificate executable)
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (errorEq :
      GeneratedMainSimulation.ReturnResultErrorLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (value : model.Value)
    (conditionMemory : model.Memory)
    (condition :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.ifThenElse
            (.tempVariable conditionEq.resultTemporary
              ScalarClight.boolType)
            data.returnResult.thenStatement
            (.sequence (GeneratedMainSimulation.resultCallStatement context
                errorEq.showErrorFunctionIdentifier errorEq.resultIdentifier)
              (.sequence (GeneratedMainSimulation.resultCallStatement context
                  errorEq.decrementFunctionIdentifier errorEq.resultIdentifier)
                errorEq.returnStatement)))
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory conditionMemory conditionEq.resultTemporary
        (GeneratedMainSimulation.resultIsOkFunction context
          conditionEq.functionIdentifier)
        [GeneratedMain.resultExpression context
          conditionEq.resultIdentifier]
        [InitializationHeaderClight.objectPointerType context]
        ScalarClight.boolType
        Clight.defaultCallingConvention)
    (conditionFalse :
      model.boolValue condition.resultValue
          ScalarClight.boolType
          conditionMemory =
        some false)
    (conditionReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.resultValue)
        conditionMemory value)
    (showErrorBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .resultShowError)
    (showErrorExecution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .resultShowError [value] conditionMemory)
    (decrementReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.resultValue)
        showErrorExecution.finalMemory value)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context header)
    (decrementExecution :
      OwnershipDecrementExecution.ExternalExecution model context false none
        [value] showErrorExecution.finalMemory)
    (returnedValue : model.Value)
    (finalMemory : model.Memory)
    (returnCast :
      model.cast
          (model.intValue (UInt32.ofNat 1))
          ScalarClight.one.typeOf
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some returnedValue)
    (freeLocals :
      model.freeLocals
          (model.blocksOfLocals
            functionEntryResources.allocationResources.locals)
          decrementExecution.finalMemory finalMemory) :
    GeneratedMainSimulation.ReturnResultErrorExecutionResources
      data conditionEq errorEq model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals initialTemps
      initialMemory := by
  let branchTemps :=
    initialTemps.set conditionEq.resultTemporary condition.resultValue
  let showErrorContinuation :=
    ClightSemantics.Continuation.sequence
      (.sequence (GeneratedMainSimulation.resultCallStatement context
          errorEq.decrementFunctionIdentifier errorEq.resultIdentifier) errorEq.returnStatement)
      continuation
  let showError :=
    GeneratedMainRuntimeResources.resultShowError
      (functionEntry := functionEntry)
      adapter errorEq functionEntryResources globalLaws classification
      showErrorContinuation branchTemps conditionMemory
      value conditionReadiness showErrorBoundary showErrorExecution
  let decrementContinuation :=
    ClightSemantics.Continuation.sequence errorEq.returnStatement
      continuation
  let decrement :=
    GeneratedMainOwnershipDecrementResources.decRef
      (functionEntry := functionEntry)
      adapter functionEntryResources globalLaws classification
      decrementContinuation branchTemps showErrorExecution.finalMemory
      errorEq.resultIdentifier errorEq.decrementFunctionIdentifier
      errorEq.resultIdentifier_eq
      errorEq.decrementFunctionIdentifier_eq value decrementReadiness
      decrementHeader decrementExecution
  exact {
    conditionMemory
    showErrorMemory := showErrorExecution.finalMemory
    decrementMemory := decrementExecution.finalMemory
    finalMemory
    returnedValue
    condition
    conditionFalse
    showError
    decrement
    returnCast
    freeLocals
  }

end CertiLean.EmitC.GeneratedMainReturnErrorResources

/-!
## Generated-main zero-return resources

This module composes the final generated-C success path used when the Lean
entry point does not provide a process exit code:

* `lean_io_result_is_ok(res)` returns true,
* the generated `ret` local is assigned integer zero,
* `lean_dec_ref(res)` releases the result object, and
* generated `main` reads `ret`, frees its local frame, and returns.

The assignment proof uses the concrete function-entry block separation to
retain the distinct `res` local across the store to `ret`.
-/

namespace CertiLean.EmitC.GeneratedMainReturnNoExitResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Build the complete exact generated-main zero-return path from an already
resolved result-condition call and the exact post-call readiness needed by
the branch.
-/
noncomputable def ofReadiness
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (adapter : EntryAdapter.Certificate executable)
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (noExitEq :
      GeneratedMainSimulation.ReturnResultNoExitLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (value : model.Value)
    (conditionMemory : model.Memory)
    (condition :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.ifThenElse
            (.tempVariable conditionEq.resultTemporary
              ScalarClight.boolType)
            (.sequence noExitEq.assignmentStatement
              (.sequence (GeneratedMainSimulation.resultCallStatement context
                  noExitEq.decrementFunctionIdentifier noExitEq.resultIdentifier)
                (GeneratedMainSimulation.returnVariableStatement noExitEq.returnIdentifier)))
            data.returnResult.elseStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory conditionMemory conditionEq.resultTemporary
        (GeneratedMainSimulation.resultIsOkFunction context
          conditionEq.functionIdentifier)
        [GeneratedMain.resultExpression context
          conditionEq.resultIdentifier]
        [InitializationHeaderClight.objectPointerType context]
        ScalarClight.boolType
        Clight.defaultCallingConvention)
    (conditionTrue :
      model.boolValue condition.resultValue
          ScalarClight.boolType
          conditionMemory =
        some true)
    (conditionReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.resultValue)
        conditionMemory value)
    (assignmentMemory : model.Memory)
    (zeroConverted : model.Value)
    (zeroCast :
      model.cast
          (model.intValue (UInt32.ofNat 0))
          EntryAdapter.zeroArgument.typeOf
          EntryAdapter.signedIntType conditionMemory =
        some zeroConverted)
    (assignZero :
      model.assign EntryAdapter.signedIntType
        conditionMemory
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield zeroConverted
        assignmentMemory)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context header)
    (decrementExecution :
      OwnershipDecrementExecution.ExternalExecution model context false none
        [value] assignmentMemory)
    (returnPreservation :
      ClightSemantics.DereferencePreservation model EntryAdapter.signedIntType
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield assignmentMemory
        decrementExecution.finalMemory)
    (returnedValue : model.Value)
    (finalMemory : model.Memory)
    (returnCast :
      model.cast zeroConverted EntryAdapter.signedIntType
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some returnedValue)
    (freeLocals :
      model.freeLocals
          (model.blocksOfLocals
            functionEntryResources.allocationResources.locals)
          decrementExecution.finalMemory finalMemory) :
    GeneratedMainSimulation.ReturnResultNoExitExecutionResources
      data conditionEq noExitEq model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals initialTemps
      initialMemory := by
  let branchTemps :=
    initialTemps.set conditionEq.resultTemporary condition.resultValue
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
  have returnIdentifier_ne_resultIdentifier :
      noExitEq.returnIdentifier ≠ data.resultIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      functionEntryResources.allocationResources.sourceIdentifiersInjective
      (by decide)
      noExitEq.returnIdentifier_eq data.resultIdentifier_eq
  have localBlocksInjective :
      functionEntryResources.allocationResources.locals.BlocksInjective :=
    parameterLaws.entryLocalBlocksInjective functionEntryResources.entry
  have resultEvaluationAfterAssignment :
      ClightSemantics.EvalExpr model
        functionEntryResources.allocationResources.locals branchTemps
        assignmentMemory
        (GeneratedMain.resultExpression context data.resultIdentifier)
        value := by
    apply ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
      parameterLaws.assignmentSeparation localBlocksInjective
      returnLookup
      functionEntryResources.allocationResources.resultLookup
      returnIdentifier_ne_resultIdentifier assignZero
    exact conditionReadiness.evaluation
  let assignmentReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals branchTemps
        assignmentMemory value := {
    evaluation := resultEvaluationAfterAssignment
    casted := conditionReadiness.casted
  }
  let decrementContinuation :=
    ClightSemantics.Continuation.sequence
      (GeneratedMainSimulation.returnVariableStatement noExitEq.returnIdentifier)
      continuation
  let decrement :=
    GeneratedMainOwnershipDecrementResources.decRef
      (functionEntry := functionEntry)
      adapter functionEntryResources globalLaws classification
      decrementContinuation branchTemps assignmentMemory
      noExitEq.resultIdentifier
      noExitEq.decrementFunctionIdentifier
      noExitEq.resultIdentifier_eq
      noExitEq.decrementFunctionIdentifier_eq value
      assignmentReadiness decrementHeader decrementExecution
  have zeroCasted :
      ClightSemantics.CastedValue model EntryAdapter.signedIntType
        zeroConverted :=
    assignmentLaws.castedAfterCast zeroCast
  have assignedDereference :
      model.dereference EntryAdapter.signedIntType assignmentMemory
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield zeroConverted :=
    assignmentLaws.byValueReadback
      (.int .i32 .signed Clight.noAttr) zeroCasted assignZero
  have returnEvaluation :
      ClightSemantics.EvalExpr model
        functionEntryResources.allocationResources.locals branchTemps
        decrementExecution.finalMemory
        (.variable noExitEq.returnIdentifier
          EntryAdapter.signedIntType)
        zeroConverted :=
    .lvalue (.local returnLookup)
      (returnPreservation assignedDereference)
  exact {
    conditionMemory
    assignmentMemory
    decrementMemory := decrementExecution.finalMemory
    finalMemory
    returnBlock :=
      functionEntryResources.allocationResources.returnBlock
    zeroConverted
    returnExpressionValue := zeroConverted
    returnedValue
    condition
    conditionTrue
    returnLookup
    zeroCast
    assignZero
    decrement
    returnEvaluation
    returnCast
    freeLocals
  }

end CertiLean.EmitC.GeneratedMainReturnNoExitResources

/-!
## Generated-main uint32 unboxing resources

This module specializes the indexed runtime-operation layer to the nested
`lean_unbox_uint32` call in generated `main`. The returned unsigned value is
cast to the generated signed `ret` local and stored through its exact
function-entry allocation.
-/

namespace CertiLean.EmitC.GeneratedMainUnboxUInt32Resources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Build the exact `lean_unbox_uint32(getValueTemporary)` call and following
assignment to generated `ret`.
-/
noncomputable def assignment
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (adapter : EntryAdapter.Certificate executable)
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (exact :
      GeneratedMainSimulation.ReturnResultExitCodeLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (baseTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (argumentValue : model.Value)
    (argumentCasted :
      ClightSemantics.CastedValue model
        (InitializationHeaderClight.objectPointerType context) argumentValue)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .unboxUInt32)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .unboxUInt32 [argumentValue] memory)
    (convertedValue : model.Value)
    (finalMemory : model.Memory)
    (castResult :
      model.cast execution.resultValue
          ScalarClight.uint32Type
          EntryAdapter.signedIntType execution.finalMemory =
        some convertedValue)
    (assignResult :
      model.assign EntryAdapter.signedIntType execution.finalMemory
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield convertedValue finalMemory) :
    GeneratedMainSimulation.ResolvedCallAssignmentResources model
      functionEntry adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals
      (baseTemps.set exact.getValueTemporary argumentValue)
      memory execution.finalMemory finalMemory exact.unboxTemporary
      (GeneratedMainSimulation.unboxUInt32Function context
        exact.unboxFunctionIdentifier)
      [.tempVariable exact.getValueTemporary
        (InitializationHeaderClight.objectPointerType context)]
      [InitializationHeaderClight.objectPointerType context]
      ScalarClight.uint32Type Clight.defaultCallingConvention
      (.variable exact.returnIdentifier EntryAdapter.signedIntType) := by
  let temps := baseTemps.set exact.getValueTemporary argumentValue
  let target :=
    GeneratedMainRuntimeResources.targetInAdapter
      adapter functionEntryResources .unboxUInt32 boundary globalLaws
      classification temps memory
  have functionIdentifier_eq :
      exact.unboxFunctionIdentifier = boundary.identifier :=
    GeneratedMainRuntimeResources.identifier_eq .unboxUInt32 boundary <| by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.name] using
        exact.unboxFunctionIdentifier_eq
  have returnIdentifier_eq :
      exact.returnIdentifier = data.variableLowering.returnIdentifier :=
    Option.some.inj
      (exact.returnIdentifier_eq.symm.trans
        data.variableLowering.returnIdentifier_eq)
  have returnLookup :
      functionEntryResources.allocationResources.locals
          exact.returnIdentifier =
        some
          (functionEntryResources.allocationResources.returnBlock,
            EntryAdapter.signedIntType) := by
    rw [returnIdentifier_eq]
    exact functionEntryResources.allocationResources.returnLookup
  have evaluateArguments :
      ClightSemantics.EvalExprList model
        functionEntryResources.allocationResources.locals temps memory
        [.tempVariable exact.getValueTemporary
          (InitializationHeaderClight.objectPointerType context)]
        [InitializationHeaderClight.objectPointerType context] [argumentValue] := by
    exact .cons
      (.temp (by
        simp [temps, ClightSemantics.TempEnvironment.set]))
      (argumentCasted.cast memory) .nil
  exact {
    calledFunction := target.target.calledFunction
    functionValue := target.target.functionValue
    resultValue := execution.resultValue
    convertedValue
    argumentValues := [argumentValue]
    calleeTraces := [execution.trace, model.emptyTrace]
    block := functionEntryResources.allocationResources.returnBlock
    offset := model.zeroOffset
    bitfield := model.fullBitfield
    classify := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.objectPointerType,
        GeneratedMainSimulation.unboxUInt32Function,
        GeneratedMainSimulation.objectUnaryFunctionType,
        ScalarClight.uint32Type,
        Clight.Expr.typeOf,
        functionIdentifier_eq] using target.target.classify
    evaluateFunction := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.objectPointerType,
        GeneratedMainSimulation.unboxUInt32Function,
        GeneratedMainSimulation.objectUnaryFunctionType,
        ScalarClight.uint32Type,
        functionIdentifier_eq, temps] using target.target.evaluateFunction
    evaluateArguments
    findFunction := target.target.findFunction
    functionType := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.objectPointerType,
        ScalarClight.uint32Type] using target.target.functionType
    executeCallee := by
      rw [target.calledFunction_eq]
      simpa [GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.uint32Type,
        ScalarClight.uint32Type] using
        (execution.resultSteps functionEntry exact.unboxTemporary
          adapter.occurrence.loweredFunction.function
          functionEntryResources.allocationResources.locals temps
          (.sequence
            (.assign
              (.variable exact.returnIdentifier
                EntryAdapter.signedIntType)
              (.tempVariable exact.unboxTemporary
                ScalarClight.uint32Type))
            continuation)
          (GeneratedMainRuntimeHeaderClight.Operation.fundef_eq_external context
            .unboxUInt32))
    evaluateLeft := .local returnLookup
    castResult
    assignResult
  }

end CertiLean.EmitC.GeneratedMainUnboxUInt32Resources

/-!
## Generated-main exit-code return resources

This module composes the final generated-C success path used when the Lean
entry point provides an explicit process exit code:

* `lean_io_result_is_ok(res)` returns true,
* `lean_io_result_get_value(res)` extracts the boxed exit code,
* `lean_unbox_uint32` produces the unsigned exit code,
* the generated assignment stores its signed conversion in `ret`,
* `lean_dec_ref(res)` releases the result object, and
* generated `main` reads `ret`, frees its local frame, and returns.

The proof follows the exact nested call and assignment syntax emitted by the
lowering. Function-entry block separation retains the distinct `res` local
across the store to `ret`.
-/

namespace CertiLean.EmitC.GeneratedMainReturnExitCodeResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
Build the complete exact generated-main explicit-exit-code path from resolved
condition, projection, and unboxing calls together with the exact readiness
state after each internal call.
-/
noncomputable def ofReadiness
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    (adapter : EntryAdapter.Certificate executable)
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (conditionEq :
      GeneratedMainSimulation.ReturnResultConditionLoweringData data)
    (exitEq :
      GeneratedMainSimulation.ReturnResultExitCodeLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (value : model.Value)
    (conditionMemory : model.Memory)
    (condition :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.ifThenElse
            (.tempVariable conditionEq.resultTemporary
              ScalarClight.boolType)
            (.sequence exitEq.declarationStatement
              (.sequence (GeneratedMainSimulation.resultCallStatement context
                  exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
                (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier)))
            data.returnResult.elseStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory conditionMemory conditionEq.resultTemporary
        (GeneratedMainSimulation.resultIsOkFunction context
          conditionEq.functionIdentifier)
        [GeneratedMain.resultExpression context
          conditionEq.resultIdentifier]
        [InitializationHeaderClight.objectPointerType context]
        ScalarClight.boolType
        Clight.defaultCallingConvention)
    (conditionTrue :
      model.boolValue condition.resultValue
          ScalarClight.boolType
          conditionMemory =
        some true)
    (getValueMemory : model.Memory)
    (getValue :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.call (some exitEq.unboxTemporary)
            (GeneratedMainSimulation.unboxUInt32Function context
              exitEq.unboxFunctionIdentifier)
            [.tempVariable exitEq.getValueTemporary
              (InitializationHeaderClight.objectPointerType context)])
          (.sequence
            (.assign
              (.variable exitEq.returnIdentifier
                EntryAdapter.signedIntType)
              (.tempVariable exitEq.unboxTemporary
                ScalarClight.uint32Type))
            (ClightSemantics.Continuation.sequence
              (.sequence (GeneratedMainSimulation.resultCallStatement context
                  exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
                (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier))
              continuation)))
        functionEntryResources.allocationResources.locals
        (initialTemps.set conditionEq.resultTemporary
          condition.resultValue)
        conditionMemory getValueMemory exitEq.getValueTemporary
        (GeneratedMainSimulation.ioResultGetValueFunction context
          exitEq.getValueFunctionIdentifier)
        [GeneratedMain.resultExpression context exitEq.resultIdentifier]
        [InitializationHeaderClight.objectPointerType context]
        (InitializationHeaderClight.objectPointerType context)
        Clight.defaultCallingConvention)
    (unboxCallMemory assignmentMemory : model.Memory)
    (unbox :
      GeneratedMainSimulation.ResolvedCallAssignmentResources model
        functionEntry adapter.occurrence.loweredFunction.function
        (ClightSemantics.Continuation.sequence
          (.sequence (GeneratedMainSimulation.resultCallStatement context
              exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
            (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier))
          continuation)
        functionEntryResources.allocationResources.locals
        ((initialTemps.set conditionEq.resultTemporary
          condition.resultValue).set exitEq.getValueTemporary
            getValue.resultValue)
        getValueMemory unboxCallMemory assignmentMemory
        exitEq.unboxTemporary
        (GeneratedMainSimulation.unboxUInt32Function context
          exitEq.unboxFunctionIdentifier)
        [.tempVariable exitEq.getValueTemporary
          (InitializationHeaderClight.objectPointerType context)]
        [InitializationHeaderClight.objectPointerType context]
        ScalarClight.uint32Type
        Clight.defaultCallingConvention
        (.variable exitEq.returnIdentifier
          EntryAdapter.signedIntType))
    (unboxBlock_eq :
      unbox.block =
        functionEntryResources.allocationResources.returnBlock)
    (unboxOffset_eq :
      unbox.offset = model.zeroOffset)
    (unboxBitfield_eq :
      unbox.bitfield = model.fullBitfield)
    (unboxReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals
        (((initialTemps.set conditionEq.resultTemporary
          condition.resultValue).set exitEq.getValueTemporary
            getValue.resultValue).set exitEq.unboxTemporary
              unbox.resultValue)
        unboxCallMemory value)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context header)
    (decrementExecution :
      OwnershipDecrementExecution.ExternalExecution model context false none
        [value] assignmentMemory)
    (returnPreservation :
      ClightSemantics.DereferencePreservation model EntryAdapter.signedIntType
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield assignmentMemory
        decrementExecution.finalMemory)
    (returnedValue : model.Value)
    (finalMemory : model.Memory)
    (returnCast :
      model.cast unbox.convertedValue EntryAdapter.signedIntType
          adapter.occurrence.loweredFunction.function.returnType
          decrementExecution.finalMemory =
        some returnedValue)
    (freeLocals :
      model.freeLocals
          (model.blocksOfLocals
            functionEntryResources.allocationResources.locals)
          decrementExecution.finalMemory finalMemory) :
    GeneratedMainSimulation.ReturnResultExitCodeExecutionResources
      data conditionEq exitEq model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals initialTemps
      initialMemory := by
  let branchTemps :=
    initialTemps.set conditionEq.resultTemporary condition.resultValue
  let declarationContinuation :=
    ClightSemantics.Continuation.sequence
      (.sequence (GeneratedMainSimulation.resultCallStatement context
          exitEq.decrementFunctionIdentifier exitEq.resultIdentifier)
        (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier))
      continuation
  let declaration :
      GeneratedMainSimulation.ResolvedSequentialCallAssignmentResources
        model functionEntry adapter.occurrence.loweredFunction.function
        declarationContinuation
        functionEntryResources.allocationResources.locals branchTemps
        conditionMemory getValueMemory unboxCallMemory assignmentMemory
        exitEq.getValueTemporary
        (GeneratedMainSimulation.ioResultGetValueFunction context
          exitEq.getValueFunctionIdentifier)
        [GeneratedMain.resultExpression context exitEq.resultIdentifier]
        [InitializationHeaderClight.objectPointerType context]
        (InitializationHeaderClight.objectPointerType context)
        Clight.defaultCallingConvention exitEq.unboxTemporary
        (GeneratedMainSimulation.unboxUInt32Function context
          exitEq.unboxFunctionIdentifier)
        [.tempVariable exitEq.getValueTemporary
          (InitializationHeaderClight.objectPointerType context)]
        [InitializationHeaderClight.objectPointerType context]
        ScalarClight.uint32Type Clight.defaultCallingConvention
        (.variable exitEq.returnIdentifier
          EntryAdapter.signedIntType) := {
    first := getValue
    second := unbox
  }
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
  have returnIdentifier_ne_resultIdentifier :
      exitEq.returnIdentifier ≠ data.resultIdentifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      functionEntryResources.allocationResources.sourceIdentifiersInjective
      (by decide)
      exitEq.returnIdentifier_eq data.resultIdentifier_eq
  have localBlocksInjective :
      functionEntryResources.allocationResources.locals.BlocksInjective :=
    parameterLaws.entryLocalBlocksInjective functionEntryResources.entry
  have unboxAssignResult :
      model.assign EntryAdapter.signedIntType unboxCallMemory
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield unbox.convertedValue
        assignmentMemory := by
    simpa [Clight.Expr.typeOf, unboxBlock_eq, unboxOffset_eq,
      unboxBitfield_eq] using unbox.assignResult
  let exitTemps :=
    (branchTemps.set exitEq.getValueTemporary
      getValue.resultValue).set exitEq.unboxTemporary
        unbox.resultValue
  have resultEvaluationAfterAssignment :
      ClightSemantics.EvalExpr model
        functionEntryResources.allocationResources.locals exitTemps
        assignmentMemory
        (GeneratedMain.resultExpression context data.resultIdentifier)
        value := by
    apply ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
      parameterLaws.assignmentSeparation localBlocksInjective returnLookup
      functionEntryResources.allocationResources.resultLookup
      returnIdentifier_ne_resultIdentifier unboxAssignResult
    exact unboxReadiness.evaluation
  let assignmentReadiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals exitTemps
        assignmentMemory value := {
    evaluation := resultEvaluationAfterAssignment
    casted := unboxReadiness.casted
  }
  let decrementContinuation :=
    ClightSemantics.Continuation.sequence
      (GeneratedMainSimulation.returnVariableStatement exitEq.returnIdentifier)
      continuation
  let decrement :=
    GeneratedMainOwnershipDecrementResources.decRef
      (functionEntry := functionEntry)
      adapter functionEntryResources globalLaws classification
      decrementContinuation exitTemps assignmentMemory
      exitEq.resultIdentifier exitEq.decrementFunctionIdentifier
      exitEq.resultIdentifier_eq
      exitEq.decrementFunctionIdentifier_eq value assignmentReadiness
      decrementHeader decrementExecution
  have convertedCasted :
      ClightSemantics.CastedValue model EntryAdapter.signedIntType
        unbox.convertedValue :=
    assignmentLaws.castedAfterCast unbox.castResult
  have assignedDereference :
      model.dereference EntryAdapter.signedIntType assignmentMemory
        functionEntryResources.allocationResources.returnBlock
        model.zeroOffset model.fullBitfield unbox.convertedValue :=
    assignmentLaws.byValueReadback
      (.int .i32 .signed Clight.noAttr) convertedCasted
      unboxAssignResult
  have returnEvaluation :
      ClightSemantics.EvalExpr model
        functionEntryResources.allocationResources.locals exitTemps
        decrementExecution.finalMemory
        (.variable exitEq.returnIdentifier
          EntryAdapter.signedIntType)
        unbox.convertedValue :=
    .lvalue (.local returnLookup)
      (returnPreservation assignedDereference)
  exact {
    conditionMemory
    getValueMemory
    unboxCallMemory
    assignmentMemory
    decrementMemory := decrementExecution.finalMemory
    finalMemory
    returnExpressionValue := unbox.convertedValue
    returnedValue
    condition
    conditionTrue
    declaration
    decrement
    returnEvaluation
    returnCast
    freeLocals
  }

end CertiLean.EmitC.GeneratedMainReturnExitCodeResources
