/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Call.Main
import CertiLean.Simulation.Call.RefCount
import CertiLean.Simulation.Main.Frame

/-!
# Generated-main runtime operations

Resources for the runtime calls generated `main` makes besides `lean_run_main`:
task-manager finalization, the ownership decrement of the result and the other
runtime calls.
-/

/-!
## Generated-main runtime call resources

Indexed reconstructed-header declarations, whole-program resolution, and
result-local evaluation are specialized here to the exact statements selected
by generated-main lowering.
-/

namespace CertiLean.EmitC.GeneratedMainRuntimeResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The header certificate exposes the exact identifier selected by a name. -/
theorem identifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    {identifier : Clight.Ident}
    (lookup :
      context.identifier operation.name = some identifier) :
    identifier = boundary.identifier := by
  have boundaryLookup :
      context.identifier operation.name = some boundary.identifier := by
    simpa [GeneratedMainRuntimeHeaderClight.Operation.spec] using
      boundary.identifier_eq
  exact Option.some.inj (lookup.symm.trans boundaryLookup)

/--
Resolve one indexed runtime operation in the adapted program and prove that
its identifier does not shadow any generated-main automatic.
-/
noncomputable def targetInAdapter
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
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    GeneratedMainRuntimeExecution.ResolvedTarget model
      functionEntryResources.allocationResources.locals temps memory
      context operation boundary := by
  apply GeneratedMainRuntimeExecution.resolvedTargetInAdapter
    adapter operation boundary (globalLaws.atMemory memory) classification
  apply
    functionEntryResources.allocationResources.localAbsentOfSourceName
      (name := operation.name)
  · simpa [GeneratedMainRuntimeHeaderClight.Operation.spec] using
      boundary.identifier_eq
  all_goals cases operation <;> decide

/--
Build one exact generated-main `lean_io_result_is_ok(res)` call from the
identifiers selected by lowering. Both the initialization test and the final
return test share this call shape.
-/
noncomputable def resultIsOkOfIdentifiers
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (resultIdentifier functionIdentifier resultTemporary : Clight.Ident)
    (resultIdentifier_eq :
      context.identifier "res" = some resultIdentifier)
    (functionIdentifier_eq :
      context.identifier "lean_io_result_is_ok" =
        some functionIdentifier)
    (value : model.Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals temps memory value)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .resultIsOk)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .resultIsOk [value] memory) :
    GeneratedMainSimulation.ResolvedCallResultResources model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      memory execution.finalMemory resultTemporary
      (GeneratedMainSimulation.resultIsOkFunction context
        functionIdentifier)
      [GeneratedMain.resultExpression context resultIdentifier]
      [GeneratedMain.objectPointerType context]
      ScalarClight.boolType
      Clight.defaultCallingConvention := by
  let target :=
    targetInAdapter adapter functionEntryResources .resultIsOk boundary
      globalLaws classification temps memory
  let generic :=
    GeneratedMainRuntimeExecution.resultResources
      (functionEntry := functionEntry)
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      target resultTemporary
      [GeneratedMain.resultExpression context resultIdentifier]
      [value] (readiness.objectArgument resultIdentifier_eq) execution
  have selectedFunctionIdentifier_eq :
      functionIdentifier = boundary.identifier :=
    identifier_eq .resultIsOk boundary <| by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.name] using
        functionIdentifier_eq
  exact {
    calledFunction := generic.calledFunction
    functionValue := generic.functionValue
    resultValue := execution.resultValue
    argumentValues := generic.argumentValues
    calleeTraces := generic.calleeTraces
    classify := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.boolType,
        GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType,
        GeneratedMainSimulation.resultIsOkFunction,
        GeneratedMainSimulation.resultIsOkFunctionType,
        ScalarClight.boolType,
        selectedFunctionIdentifier_eq] using generic.classify
    evaluateFunction := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.boolType,
        GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType,
        GeneratedMainSimulation.resultIsOkFunction,
        GeneratedMainSimulation.resultIsOkFunctionType,
        ScalarClight.boolType,
        selectedFunctionIdentifier_eq] using generic.evaluateFunction
    evaluateArguments := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.arguments,
        RuntimeHeaderClight.objectPointerType,
        GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType] using
        generic.evaluateArguments
    findFunction := generic.findFunction
    functionType := by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.functionType,
        GeneratedMainRuntimeHeaderClight.Operation.arguments,
        GeneratedMainRuntimeHeaderClight.Operation.result,
        RuntimeHeaderClight.objectPointerType,
        RuntimeHeaderClight.boolType,
        GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType,
        ScalarClight.boolType] using generic.functionType
    executeCallee := generic.executeCallee
  }

/--
Resources for generated `lean_io_result_show_error(res)` in the final
error branch.
-/
noncomputable def resultShowError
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : model.Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals temps memory value)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .resultShowError)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .resultShowError [value] memory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      memory execution.finalMemory
      (GeneratedMainSimulation.voidObjectArgumentFunction context
        exact.showErrorFunctionIdentifier)
      [GeneratedMain.resultExpression context exact.resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention := by
  let target :=
    targetInAdapter adapter functionEntryResources .resultShowError boundary
      globalLaws classification temps memory
  let generic :=
    GeneratedMainRuntimeExecution.voidResources
      (functionEntry := functionEntry)
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      target [GeneratedMain.resultExpression context exact.resultIdentifier]
      [value] (readiness.objectArgument exact.resultIdentifier_eq) execution
  have functionIdentifier_eq :
      exact.showErrorFunctionIdentifier = boundary.identifier :=
    identifier_eq .resultShowError boundary <| by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.name] using
        exact.showErrorFunctionIdentifier_eq
  simpa [generic, GeneratedMainRuntimeHeaderClight.Operation.functionType,
    GeneratedMainRuntimeHeaderClight.Operation.arguments,
    GeneratedMainRuntimeHeaderClight.Operation.result,
    RuntimeHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType,
    GeneratedMainSimulation.voidObjectArgumentFunction,
    GeneratedMainSimulation.voidObjectArgumentFunctionType,
    functionIdentifier_eq] using generic

/-- Resources for generated `lean_init_task_manager()`. -/
noncomputable def initializeTaskManager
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
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .initializeTaskManager)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .initializeTaskManager [] memory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      memory execution.finalMemory
      (GeneratedMain.voidNoArgumentFunction exact.taskFunctionIdentifier)
      [] [] .void Clight.defaultCallingConvention := by
  let target :=
    targetInAdapter adapter functionEntryResources .initializeTaskManager
      boundary globalLaws classification temps memory
  let generic :=
    GeneratedMainRuntimeExecution.voidResources
      (functionEntry := functionEntry)
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      target [] [] .nil execution
  have functionIdentifier_eq :
      exact.taskFunctionIdentifier = boundary.identifier :=
    identifier_eq .initializeTaskManager boundary <| by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.name] using
        exact.taskFunctionIdentifier_eq
  simpa [generic, GeneratedMainRuntimeHeaderClight.Operation.functionType,
    GeneratedMainRuntimeHeaderClight.Operation.arguments,
    GeneratedMainRuntimeHeaderClight.Operation.result,
    GeneratedMain.voidNoArgumentFunction,
    GeneratedMain.voidNoArgumentFunctionType,
    functionIdentifier_eq] using generic

/-- Resources for generated `lean_finalize_task_manager()`. -/
noncomputable def finalizeTaskManager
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
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .finalizeTaskManager)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .finalizeTaskManager [] memory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      memory execution.finalMemory
      (GeneratedMain.voidNoArgumentFunction exact.functionIdentifier)
      [] [] .void Clight.defaultCallingConvention := by
  let target :=
    targetInAdapter adapter functionEntryResources .finalizeTaskManager
      boundary globalLaws classification temps memory
  let generic :=
    GeneratedMainRuntimeExecution.voidResources
      (functionEntry := functionEntry)
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      target [] [] .nil execution
  have functionIdentifier_eq :
      exact.functionIdentifier = boundary.identifier :=
    identifier_eq .finalizeTaskManager boundary <| by
      simpa [GeneratedMainRuntimeHeaderClight.Operation.name] using
        exact.functionIdentifier_eq
  simpa [generic, GeneratedMainRuntimeHeaderClight.Operation.functionType,
    GeneratedMainRuntimeHeaderClight.Operation.arguments,
    GeneratedMainRuntimeHeaderClight.Operation.result,
    GeneratedMain.voidNoArgumentFunction,
    GeneratedMain.voidNoArgumentFunctionType,
    functionIdentifier_eq] using generic

end CertiLean.EmitC.GeneratedMainRuntimeResources

/-!
## Generated-main task-manager finalization resources

This module specializes the indexed runtime-operation layer to the exact
`lean_finalize_task_manager()` statement retained after generated `main`
finishes its post-initialization branch.
-/

namespace CertiLean.EmitC.GeneratedMainFinalizeTaskManagerResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Build the exact generated task-manager finalization call. -/
noncomputable def ofExecution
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
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .finalizeTaskManager)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .finalizeTaskManager [] memory) :
    GeneratedMainSimulation.FinalizeTaskManagerExecutionResources data exact
      model functionEntry adapter.occurrence.loweredFunction.function
      continuation functionEntryResources.allocationResources.locals temps
      memory where
  finalMemory := execution.finalMemory
  call :=
    GeneratedMainRuntimeResources.finalizeTaskManager
      (functionEntry := functionEntry)
      adapter exact functionEntryResources globalLaws classification
      continuation temps memory boundary execution

end CertiLean.EmitC.GeneratedMainFinalizeTaskManagerResources

/-!
## Generated-main ownership decrement resources

Generated `main` always lowers its result-object releases to
`lean_dec_ref(res)`. This module specializes the general ownership-decrement
header and execution certificates to that exact call shape.
-/

namespace CertiLean.EmitC.GeneratedMainOwnershipDecrementResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipDecrement

/--
Resources for any generated-main `lean_dec_ref(res)` statement.
The identifier equalities are supplied by the corresponding checked-lowering
record for the successful, exit-code, no-exit-code, or error branch.
-/
noncomputable def decRef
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
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (resultIdentifier decrementFunctionIdentifier : Clight.Ident)
    (resultIdentifier_eq :
      context.identifier "res" = some resultIdentifier)
    (decrementFunctionIdentifier_eq :
      context.identifier "lean_dec_ref" =
        some decrementFunctionIdentifier)
    (value : model.Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals temps memory value)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context header)
    (execution :
      OwnershipDecrementExecution.ExternalExecution model context false none
        [value] memory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      memory execution.finalMemory
      (GeneratedMainSimulation.voidObjectArgumentFunction context
        decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context resultIdentifier]
      [GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention := by
  have functionIdentifier_eq :
      decrementFunctionIdentifier =
        selectedIdentifier decrementHeader false none := by
    apply Option.some.inj
    exact decrementFunctionIdentifier_eq.symm.trans <| by
      simpa [operation, singleOperation] using
        OwnershipDecrement.selectedIdentifier_eq decrementHeader false none
  let target :=
    OwnershipDecrementExecution.resolvedDecrementTargetInAdapter
      (temps := temps)
      adapter decrementHeader (globalLaws.atMemory memory) classification
      false none <| by
        apply
          functionEntryResources.allocationResources.localAbsentOfSourceName
            (name := "lean_dec_ref")
        · simpa [operation, singleOperation] using
            OwnershipDecrement.selectedIdentifier_eq decrementHeader false none
        · decide
        · decide
        · decide
        · decide
  let generic :=
    OwnershipDecrementExecution.voidResources
      (functionEntry := functionEntry)
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      target
      [GeneratedMain.resultExpression context resultIdentifier]
      [value]
      (readiness.objectArgument resultIdentifier_eq)
      execution
  simpa [generic, functionIdentifier_eq, selectedIdentifier,
    selectedFundef, clightParameters, Delete.clightParameters,
    GeneratedMainSimulation.voidObjectArgumentFunction,
    GeneratedMainSimulation.voidObjectArgumentFunctionType,
    RuntimeHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, InitializationHeaderClight.objectPointerType] using generic

end CertiLean.EmitC.GeneratedMainOwnershipDecrementResources
