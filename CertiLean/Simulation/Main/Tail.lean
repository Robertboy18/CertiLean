/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Main.ReturnCalls

/-!
# The generated-main tail

Execution of generated `main` after initialization: through `lean_run_main`,
result readiness after task finalization, and the successful and skipped tails.
-/

/-!
## Result readiness after generated-main task finalization

The generated process entry always calls `lean_finalize_task_manager()` before
its final result conditional. This module packages that exact call together
with preservation of the current `res` value, independently of which earlier
post-initialization path produced the value.
-/

namespace CertiLean.EmitC.GeneratedMainFinalizedResultResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The task manager has been finalized and the current generated `res` value
remains readable at the final result conditional.
-/
structure Resources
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : model.Value) where
  finalizeLowering :
    GeneratedMainSimulation.FinalizeTaskManagerLoweringData data
  finalize :
    GeneratedMainSimulation.FinalizeTaskManagerExecutionResources data finalizeLowering
      model functionEntry adapter.occurrence.loweredFunction.function
      continuation locals temps memory
  readiness :
    GeneratedMainResultPreservation.Readiness data model locals temps
      finalize.finalMemory value

/--
Execute the exact generated finalizer and transport result-local readiness
through its caller-frame memory relation.
-/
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
    (exact :
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .finalizeTaskManager)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .finalizeTaskManager [] memory)
    (preservation :
      ClightSemantics.MemoryPreservesDereferences model memory
        execution.finalMemory) :
    Resources data model functionEntry continuation
      functionEntryResources.allocationResources.locals temps memory value := by
  let finalize :=
    GeneratedMainFinalizeTaskManagerResources.ofExecution
      (functionEntry := functionEntry)
      adapter exact functionEntryResources globalLaws classification
      continuation temps memory boundary execution
  exact {
    finalizeLowering := exact
    finalize
    readiness := readiness.preserve functionEntryResources preservation
  }

end CertiLean.EmitC.GeneratedMainFinalizedResultResources

/-!
## Resources for the skipped generated-main tail

When module initialization returns an error, generated `main` skips result
release, task-manager initialization, and `lean_run_main`. It then finalizes
the task manager and executes the ordinary final error-reporting branch. This
module constructs that exact checked-Clight path while retaining the module
initialization result through both runtime calls.
-/

namespace CertiLean.EmitC.GeneratedMainSkippedTailResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The first result test selected the skipped branch, and the module
initialization result remains readable before task-manager finalization.
-/
structure BeforeFinalization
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (value : model.Value) where
  runAfter :
    GeneratedMainSimulation.RunAfterInitializationSkippedExecutionResources
      data conditionEq model functionEntry
      adapter.occurrence.loweredFunction.function
      (.sequence
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement)
        continuation)
      locals initialTemps initialMemory
  readiness :
    GeneratedMainResultPreservation.Readiness data model locals
      runAfter.finalTemps runAfter.conditionMemory value

end CertiLean.EmitC.GeneratedMainSkippedTailResources

/-!
## Successful generated-main execution through `lean_run_main`

This module packages the exact successful branch before `lean_run_main` and
then fills its final call-and-assignment resource from the selected callback,
runtime refinement, and generated-main argument preservation theorem.
-/

namespace CertiLean.EmitC.GeneratedMainSuccessExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

open RunMainCallbackExecution

/--
The exact successful generated-main branch through task-manager
initialization, stopping immediately before `lean_run_main`.
-/
structure BeforeRunMainExecutionResources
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) where
  conditionMemory : model.Memory
  decrementMemory : model.Memory
  taskMemory : model.Memory
  condition :
    GeneratedMainSimulation.ResolvedCallResultResources model functionEntry
      adapter.occurrence.loweredFunction.function
      (.sequence
        (.ifThenElse
          (.tempVariable conditionEq.resultTemporary
            ScalarClight.boolType)
          (.sequence (GeneratedMainSimulation.resultCallStatement context
              successEq.decrementFunctionIdentifier successEq.resultIdentifier)
            (.sequence successEq.taskStatement
              successEq.runMainStatement))
          data.runAfterInitialization.elseStatement)
        continuation)
      locals initialTemps initialMemory conditionMemory
      conditionEq.resultTemporary
      (GeneratedMainSimulation.resultIsOkFunction context
        conditionEq.functionIdentifier)
      [GeneratedMain.resultExpression context
        conditionEq.resultIdentifier]
      [InitializationHeaderClight.objectPointerType context]
      ScalarClight.boolType
      Clight.defaultCallingConvention
  conditionTrue :
    model.boolValue condition.resultValue
        ScalarClight.boolType conditionMemory =
      some true
  decrement :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function
      (.sequence
        (.sequence successEq.taskStatement
          successEq.runMainStatement)
        continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      conditionMemory decrementMemory
      (GeneratedMainSimulation.voidObjectArgumentFunction context
        successEq.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        successEq.resultIdentifier]
      [InitializationHeaderClight.objectPointerType context]
      .void Clight.defaultCallingConvention
  initializeTaskManager :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      adapter.occurrence.loweredFunction.function
      (.sequence successEq.runMainStatement continuation)
      locals
      (initialTemps.set conditionEq.resultTemporary
        condition.resultValue)
      decrementMemory taskMemory
      (GeneratedMain.voidNoArgumentFunction
        successEq.taskFunctionIdentifier)
      [] [] .void Clight.defaultCallingConvention

/--
Facts retained when the successful generated-main branch is constructed from
one exact callback execution and its following `res` assignment.
-/
structure CallbackAgreement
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data}
    {successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (resources :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function continuation locals
        initialTemps initialMemory)
    (callbackResult : model.Value)
    (runMainCallMemory finalMemory : model.Memory) : Prop where
  resultValue_eq :
    resources.runMain.resultValue = callbackResult
  convertedValue_eq :
    resources.runMain.convertedValue = callbackResult
  runMainCallMemory_eq :
    resources.runMainCallMemory = runMainCallMemory
  finalMemory_eq :
    resources.finalMemory = finalMemory

/--
Fill the exact `lean_run_main` statement and obtain the complete successful
generated-main branch.
-/
theorem withCallbackResources_nonempty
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {initialMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) initialMemory)
    (parameterLaws :
      GeneratedMainSimulation.CompCertV318GeneratedMainParameterLaws
        model allocator)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (pointerLaws : ClightSemantics.PointerMemoryLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    {initializationContinuation :
      ClightSemantics.Continuation model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        initializationContinuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory)
    (initializationFrames :
      GeneratedMainArgumentPreservation.InitializationCallFrames
        functionEntryResources initialization)
    (continuation : ClightSemantics.Continuation model)
    (before :
      BeforeRunMainExecutionResources data conditionEq successEq
        model functionEntry continuation
        functionEntryResources.allocationResources.locals
        initialization.finalTemps initialization.finalMemory)
    (successFrames :
      GeneratedMainArgumentPreservation.SuccessCallFrames
        functionEntryResources initialization.finalMemory
        before.conditionMemory before.decrementMemory before.taskMemory)
    (callback :
      CallbackExecution adapter functionEntry (model.intValue 0)
        initialization.setup.convertedValue before.taskMemory)
    {postCallback : PostCallbackMemoryRelation model}
    (externalExecution : ExternalExecution postCallback callback)
    (headerCertificate :
      RunMainHeaderClight.HeaderBoundaryCertificate context header)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (resultCasted :
      ClightSemantics.CastedValue model
        (InitializationHeaderClight.objectPointerType context)
        callback.resultValue)
    {finalMemory : model.Memory}
    (assignResult :
      model.assign (InitializationHeaderClight.objectPointerType context)
        externalExecution.finalMemory
        functionEntryResources.allocationResources.resultBlock
        model.zeroOffset model.fullBitfield callback.resultValue
        finalMemory) :
    Nonempty
      { resources :
          GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
            data conditionEq successEq model functionEntry
            adapter.occurrence.loweredFunction.function continuation
            functionEntryResources.allocationResources.locals
            initialization.finalTemps initialization.finalMemory //
        CallbackAgreement resources callback.resultValue
          externalExecution.finalMemory finalMemory } := by
  let preservation :=
    GeneratedMainArgumentPreservation.ofPrefix
      functionEntryResources parameterLaws
      parameterLaws.assignmentSeparation initialization
      initializationFrames successFrames
  obtain ⟨runMain⟩ :=
    GeneratedMainRunMainExecution.assignmentWithResultResources_nonempty
      successEq functionEntryResources parameterLaws assignmentLaws
      pointerLaws initialization continuation preservation callback
      externalExecution headerCertificate classification
      (initialization.finalTemps.set conditionEq.resultTemporary
        before.condition.resultValue)
      resultCasted assignResult
  let resources :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function continuation
        functionEntryResources.allocationResources.locals
        initialization.finalTemps initialization.finalMemory := {
    conditionMemory := before.conditionMemory
    decrementMemory := before.decrementMemory
    taskMemory := before.taskMemory
    runMainCallMemory := externalExecution.finalMemory
    finalMemory
    condition := before.condition
    conditionTrue := before.conditionTrue
    decrement := before.decrement
    initializeTaskManager := before.initializeTaskManager
    runMain := runMain.1
  }
  exact ⟨⟨resources, by
    refine {
      resultValue_eq := ?_
      convertedValue_eq := ?_
      runMainCallMemory_eq := ?_
      finalMemory_eq := ?_
    }
    · simpa [resources] using runMain.2.resultValue_eq
    · simpa [resources] using runMain.2.convertedValue_eq
    · rfl
    · rfl⟩⟩

end CertiLean.EmitC.GeneratedMainSuccessExecution

/-!
## Successful generated-main body execution

This module connects the exact successful `lean_run_main` branch to the
retained task-manager finalization and result-return suffix, then packages the
initialization prefix and suffix as a complete execution of generated `main`.
-/

namespace CertiLean.EmitC.GeneratedMainBodyExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

open RunMainCallbackExecution

/--
Package an exact initialization prefix and its dependent retained suffix as a
complete execution of the generated `main` body.

This constructor is shared by the successful callback path and the skipped
initialization-failure path.
-/
def ofPrefixAndSuffix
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (initialization :
      GeneratedMainSimulation.InitializationPrefixExecutionResources data
        model functionEntry adapter.occurrence.loweredFunction.function
        continuation locals initialTemps initialMemory)
    (suffix :
      GeneratedMainSimulation.GeneratedMainSuffixExecutionResources data model
        functionEntry adapter.occurrence.loweredFunction.function continuation
        locals initialization.finalTemps initialization.finalMemory) :
    GeneratedMainSimulation.GeneratedMainBodyExecutionResources data model
      functionEntry continuation locals initialTemps initialMemory where
  initialization := initialization
  suffix := suffix

/--
The exact generated-main suffix after a completed successful
`lean_run_main` branch.
-/
structure SuccessfulSuffixTailExecutionResources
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        locals initialTemps initialMemory) where
  finalizeLowering :
    GeneratedMainSimulation.FinalizeTaskManagerLoweringData data
  finalize :
    GeneratedMainSimulation.FinalizeTaskManagerExecutionResources
      data finalizeLowering model functionEntry
      adapter.occurrence.loweredFunction.function
      (.sequence data.returnResultStatement continuation)
      locals success.finalTemps success.finalMemory
  returnResult :
    GeneratedMainSimulation.ReturnResultPathResources data model
      functionEntry adapter.occurrence.loweredFunction.function
      continuation locals success.finalTemps finalize.finalMemory

/-- Package the successful path and its tail as the exact retained suffix. -/
def SuccessfulSuffixTailExecutionResources.suffix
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data}
    {successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    {success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        locals initialTemps initialMemory}
    (resources :
      SuccessfulSuffixTailExecutionResources data conditionEq successEq
        model functionEntry continuation locals initialTemps initialMemory
        success) :
    GeneratedMainSimulation.GeneratedMainSuffixExecutionResources data model
      functionEntry adapter.occurrence.loweredFunction.function continuation
      locals initialTemps initialMemory where
  runAfter := .success success
  finalizeLowering := resources.finalizeLowering
  finalize := resources.finalize
  returnResult := resources.returnResult

end CertiLean.EmitC.GeneratedMainBodyExecution

/-!
## Resources for the successful generated-main tail

After `lean_run_main` stores its result in `res`, generated `main` finalizes
the task manager and enters its final result conditional. This module derives
the readable result-local certificate from that store, transports it through
`lean_finalize_task_manager`, and constructs each exact return path.
-/

namespace CertiLean.EmitC.GeneratedMainSuccessfulTailResources

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The task manager has been finalized and the result stored by `lean_run_main`
remains readable through the exact generated `res` expression.
-/
abbrev Finalized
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
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate)
    (conditionEq :
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (initialTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory)
    (success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        locals initialTemps initialMemory) :=
  GeneratedMainFinalizedResultResources.Resources data model functionEntry
    (.sequence data.returnResultStatement continuation) locals
    success.finalTemps success.finalMemory success.runMain.convertedValue

/--
Finalize the task manager and retain the exact result value installed by the
preceding `lean_run_main` assignment.
-/
noncomputable def finalize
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
      GeneratedMainSimulation.ResultIsOkLoweringWitness data)
    (successEq :
      GeneratedMainSimulation.RunAfterInitializationLoweringData data)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {entryMemory : model.Memory}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        model allocator (model.longValue 0) entryMemory)
    (assignmentLaws : ClightSemantics.ByValueAssignmentLaws model)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    {functionEntry : ClightSemantics.FunctionEntry model}
    (continuation : ClightSemantics.Continuation model)
    {initialTemps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (success :
      GeneratedMainSimulation.RunAfterInitializationSuccessExecutionResources
        data conditionEq successEq model functionEntry
        adapter.occurrence.loweredFunction.function
        (.sequence
          (.sequence data.finalizeTaskManagerStatement
            data.returnResultStatement)
          continuation)
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory)
    (exact :
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header .finalizeTaskManager)
    (execution :
      GeneratedMainRuntimeExecution.ExternalExecution model context
        .finalizeTaskManager [] success.finalMemory)
    (preservation :
      ClightSemantics.MemoryPreservesDereferences model success.finalMemory
        execution.finalMemory) :
    Finalized data conditionEq successEq model functionEntry
      continuation functionEntryResources.allocationResources.locals
      initialTemps initialMemory success := by
  have afterRunMain :
      GeneratedMainResultPreservation.Readiness data model
        functionEntryResources.allocationResources.locals success.finalTemps
        success.finalMemory success.runMain.convertedValue :=
    GeneratedMainResultPreservation.ofCallAssignment
      (finalMemory := success.finalMemory)
      functionEntryResources assignmentLaws
      (assignment := success.runMain)
      (Option.some.inj
        (successEq.resultIdentifier_eq.symm.trans
          data.resultIdentifier_eq))
      (finalTemps := success.finalTemps)
  exact
    GeneratedMainFinalizedResultResources.ofExecution
      (functionEntry := functionEntry)
      adapter functionEntryResources globalLaws classification
      (.sequence data.returnResultStatement continuation)
      success.finalTemps success.finalMemory success.runMain.convertedValue
      afterRunMain exact boundary execution preservation

end CertiLean.EmitC.GeneratedMainSuccessfulTailResources
