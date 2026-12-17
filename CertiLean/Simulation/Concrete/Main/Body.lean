/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Main.Result
import CertiLean.Simulation.Concrete.Main.Return

/-!
# Concrete generated-main body

The complete body of generated `main` with a verified callback: the
return dispatch and the result at the successful tail.
-/

/-!
## Generated-main return dispatch

This module chooses the exact generated-C return path from the source
entry-point result shape. The static `hasExitCode` flag selects the successful
code form; the `IO.Result` constructor selects success or error; and the
source-to-target value relation supplies the boxed `UInt32` representation
when the exit-code form is active.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Return

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.IOResult
open CertiLean.CompCert.V318.Concrete.Runtime.MainResult

/--
Complete the exact return suffix selected by one source main-result
certificate and its transported target representation. The suffix returns a
value allowed by the shape (`Shape.Returns`): with an exit code, its C `int`.
-/
theorem exists_execution_returns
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
    {blocks : BlockMap}
    {sourceView : SourceView}
    (shape :
      Shape executable.entryPoint.hasExitCode sourceView)
    {targetView : TargetView}
    (finalized :
      CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.Finalized
        adapter conditionEq successEq program runtime
        functionEntryResources continuation initialTemps initialMemory success
        targetView)
    (viewRelation :
      ViewRelation blocks sourceView targetView)
    (showErrorBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header .resultShowError)
    (showError :
      ∀ {memory errorValue},
        Result Clight1Execution.ids.projection success.runMain.convertedValue memory
            (.error errorValue) →
          GeneratedMainRuntimeContract.PreservingExecution
            (clightModel program runtime) LP64ClightContext.context
            .resultShowError [success.runMain.convertedValue] memory)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header)
    (decrement :
      DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals
        success.runMain.convertedValue
        finalized.resources.finalize.finalMemory) :
    ∃ tail :
      GeneratedMainBodyExecution.SuccessfulSuffixTailExecutionResources
        data conditionEq successEq (clightModel program runtime)
        (Clight1FunctionEntry program runtime) continuation
        functionEntryResources.allocationResources.locals initialTemps
        initialMemory success,
      shape.Returns tail.returnResult.returnedValue := by
  cases shape with
  | noExit noExitCode =>
      cases viewRelation with
      | ok payloadRelation =>
          obtain ⟨tail⟩ :=
            CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.noExit
              adapter conditionEq successEq returnCondition
              (data.returnResultNoExit noExitCode)
              program runtime programCertificate programInput_eq composites_eq
              functionEntryResources continuation initialTemps initialMemory
              finalized decrementHeader decrement
          exact ⟨tail, trivial⟩
  | exitCode hasExitCode_eq value =>
      cases viewRelation with
      | ok payloadRelation =>
          exact
            CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.exitCode
              adapter conditionEq successEq returnCondition
              (data.returnResultExitCode hasExitCode_eq)
              program runtime programCertificate programInput_eq composites_eq
              functionEntryResources continuation initialTemps initialMemory
              value finalized
              (ViewRelation.boxedUInt32
                (memory := finalized.resources.finalize.finalMemory)
                (.ok payloadRelation))
              decrementHeader decrement
  | error =>
      cases viewRelation with
      | error payloadRelation =>
          obtain ⟨tail⟩ :=
            CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.error
              adapter conditionEq successEq returnCondition
              data.returnResultError program runtime programCertificate
              programInput_eq composites_eq functionEntryResources
              continuation initialTemps initialMemory finalized
              showErrorBoundary showError decrementHeader decrement
          exact ⟨tail, trivial⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Return

/-!
## Result at the successful generated-main tail

This module removes the abstract result-representation input from successful
generated-main finalization. The representation is derived from the verified
callback, transported through `lean_run_main`, and preserved by
the exact generated `res` assignment.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RunMainCallbackExecution
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.IOResult

/--
Finalize generated `main` using the source callback's concrete `IO.Result`
rather than a separately supplied target representation.
-/
noncomputable def finalizeOfSourceResult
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
    {argcValue argvValue : Value}
    {callbackInitialMemory : Memory.State}
    (callback :
      CallbackExecution adapter (Clight1FunctionEntry program runtime)
        argcValue argvValue callbackInitialMemory)
    {postCallback :
      PostCallbackMemoryRelation (clightModel program runtime)}
    (externalExecution :
      ExternalExecution postCallback callback)
    {assignedMemory : Memory.State}
    (agreement :
      GeneratedMainSuccessExecution.CallbackAgreement success
        callback.resultValue externalExecution.finalMemory assignedMemory)
    (preserves :
      PostCallbackPreservesExistingBlocks
        (program := program) (runtime := runtime) postCallback)
    (blocks : BlockMap)
    {sourceState : CertiLean.Runtime.State}
    (stateRelation :
      CallerFrameStateRelation Clight1Execution.ids.projection blocks
        program.composites
        functionEntryResources.allocationResources.locals sourceState
        callback.callbackMemory)
    {sourceResult : SourceValue}
    {sourceView : SourceView}
    (sourceRepresentation :
      SourceRepresentation sourceState sourceResult sourceView)
    (resultRelation :
      ValueRelation blocks sourceResult callback.resultValue)
    (assignResult :
      (clightModel program runtime).assign
        (GeneratedMain.objectPointerType LP64ClightContext.context)
        externalExecution.finalMemory
        functionEntryResources.allocationResources.resultBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield callback.resultValue
        assignedMemory)
    (finalizeLowering :
      GeneratedMainSimulation.FinalizeTaskManagerLoweringData data)
    (finalizeBoundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context header .finalizeTaskManager)
    (runtimeContract :
      GeneratedMainRuntimeContract.Contract
        (clightModel program runtime) LP64ClightContext.context) :
    Σ targetView : TargetView,
      { _finalized :
        CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.Finalized
          adapter conditionEq successEq program runtime
          functionEntryResources continuation initialTemps initialMemory
          success targetView //
        ViewRelation blocks sourceView targetView } := by
  have externalStateRelation :
      CallerFrameStateRelation Clight1Execution.ids.projection blocks
        program.composites
        functionEntryResources.allocationResources.locals sourceState
        externalExecution.finalMemory :=
    stateRelation.afterPostCallback preserves
      externalExecution.postCallbackMemory
  have assignedInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals assignedMemory :=
    externalStateRelation.callerLocals.assign assignResult
  have successInvariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals success.finalMemory := by
    simpa only [agreement.finalMemory_eq] using assignedInvariant
  let certificate :=
      CertiLean.CompCert.V318.Concrete.Runtime.IOResult.GeneratedMainSuccessExecution.CallbackAgreement.representsResult
        program runtime composites_eq externalExecution agreement preserves
        blocks functionEntryResources.allocationResources.resultBlock
        (LocalBlock functionEntryResources.allocationResources.locals)
        stateRelation.constructors
        (stateRelation.localBlock
          functionEntryResources.allocationResources.resultLookup)
        sourceRepresentation resultRelation assignResult
  exact
    ⟨certificate.targetView,
      ⟨CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail.finalize
          adapter conditionEq successEq program runtime programInput_eq
          functionEntryResources continuation initialTemps initialMemory
          success successInvariant certificate.targetView
          certificate.representation finalizeLowering finalizeBoundary
          runtimeContract,
        certificate.viewRelation⟩⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.SuccessfulTail

/-!
## The cells of generated `main` across a framed call

A call made by generated `main` must keep its `argc`, `argv` and `res`
cells, not every location: in the concrete model a call that keeps the
blocks of the caller's automatic variables does.
-/

namespace CertiLean.EmitC.GeneratedMainArgumentPreservation

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/--
In the concrete model, a later memory that keeps every block of generated
`main`'s automatic variables keeps its `argc`, `argv` and `res` cells.
-/
theorem CellPreservation.ofLocalFrame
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
    {adapter : EntryAdapter.Certificate executable}
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    {memory later : Memory.State}
    (frame :
      memory.PreservesReservedBlocks
        (LocalBlock functionEntryResources.allocationResources.locals) later) :
    CellPreservation functionEntryResources memory later where
  argc :=
    (frame.agrees _
        ⟨_, _, functionEntryResources.allocationResources.argcLookup⟩).dereferencePreservation
      (program := program) (runtime := runtime) _ _ _
  argv :=
    (frame.agrees _
        ⟨_, _, functionEntryResources.allocationResources.argvLookup⟩).dereferencePreservation
      (program := program) (runtime := runtime) _ _ _
  result :=
    (frame.agrees _
        ⟨_, _, functionEntryResources.allocationResources.resultLookup⟩).dereferencePreservation
      (program := program) (runtime := runtime) _ _ _

/--
In the concrete model, a later memory that keeps every block valid in
`memory`, where generated `main`'s automatic variables satisfy the
local-allocation invariant, keeps its `argc`, `argv` and `res` cells.
-/
theorem CellPreservation.ofPreservesExistingBlocks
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
    {adapter : EntryAdapter.Certificate executable}
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    {memory later : Memory.State}
    (invariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals memory)
    (preservation : memory.PreservesExistingBlocks later) :
    CellPreservation functionEntryResources memory later :=
  .ofLocalFrame functionEntryResources
    (preservation.preservesReservedBlocks fun _ ⟨_, _, lookup⟩ =>
      invariant.blockValid lookup)

end CertiLean.EmitC.GeneratedMainArgumentPreservation

/-!
## Generated-main body

This module composes the verified callback with the exact
generated `lean_run_main` call, transports its source `IO.Result`
representation through the assignment to `res`, finalizes the task manager,
and selects the exact generated return branch.
-/

namespace CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RunMainCallbackExecution
open CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.IOResult
open CertiLean.CompCert.V318.Concrete.Runtime.MainResult

/--
The static facts the body simulation of generated `main` reads about the
checked program `program`, its runtime header and the lowering `data` of the
generated `main` that `adapter` selects:

* the exact lowerings of the generated `lean_io_result_is_ok(res)` test after
  initialization, the success branch, the final result test and the
  `lean_finalize_task_manager()` call;
* `program` keeps every transparent generated-main helper
  (`EmittedProgram.Certificate`), is the adapted program of `adapter`, and has
  the composite environment of the inline header;
* the header declares `lean_init_task_manager`, `lean_run_main`,
  `lean_finalize_task_manager`, `lean_io_result_show_error` and the
  decrement entry points.

`Setting.ofHeaderBuild` builds it for the LP64 program checked against
`InlineRuntimeHeaderClight.build`.
-/
structure Setting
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
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate)
    (program : CheckedProgram) : Type where
  /-- The lowering of the `lean_io_result_is_ok(res)` test after initialization. -/
  condition :
    GeneratedMainSimulation.ResultIsOkLoweringWitness data
  /-- The lowering of the success branch after initialization. -/
  success :
    GeneratedMainSimulation.RunAfterInitializationLoweringData data
  /-- The lowering of the final `lean_io_result_is_ok(res)` test. -/
  returnCondition :
    GeneratedMainSimulation.ReturnResultConditionLoweringData data
  /-- The lowering of the `lean_finalize_task_manager()` call. -/
  finalize :
    GeneratedMainSimulation.FinalizeTaskManagerLoweringData data
  /-- `program` keeps the transparent generated-main helpers. -/
  programCertificate :
    EmittedProgram.Certificate program
  /-- `program` is the adapted program of `adapter`. -/
  programInput_eq : program.input = adapter.program
  /-- `program` has the composite environment of the inline header. -/
  composites_eq :
    program.composites =
      Program.GeneratedMainInlineHeader.compositeEnvironment
  /-- The header declares `lean_init_task_manager`. -/
  initializeTaskManagerBoundary :
    GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
      LP64ClightContext.context header .initializeTaskManager
  /-- The header declares `lean_run_main`. -/
  runMainBoundary :
    RunMainHeaderClight.HeaderBoundaryCertificate
      LP64ClightContext.context header
  /-- The header declares `lean_finalize_task_manager`. -/
  finalizeBoundary :
    GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
      LP64ClightContext.context header .finalizeTaskManager
  /-- The header declares `lean_io_result_show_error`. -/
  showErrorBoundary :
    GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
      LP64ClightContext.context header .resultShowError
  /-- The header declares `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known`. -/
  decrementHeader :
    OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
      LP64ClightContext.context header

/--
A runtime external that `InlineRuntimeHeaderClight` does not define by an
internal body is declared by every header it builds.
-/
theorem headerBoundary_nonempty
    {importedInitializationFunctions : List String}
    {header : Program.HeaderBoundary}
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    {specification : RuntimeHeaderClight.ExternalSpec}
    (member :
      specification ∈
        RuntimeHeaderClight.externalSpecs LP64ClightContext.context)
    (notTransparent :
      InlineRuntimeHeaderClight.isTransparentName specification.name = false) :
    Nonempty
      (RuntimeHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context header specification) :=
  InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build
    LP64ClightContext.context importedInitializationFunctions header
    specification (InlineRuntimeHeaderClight.mem_externalSpecs member notTransparent)
    headerBuilt

/--
The setting of the LP64 program `adapter.lp64_headerCheckedProgram`,
checked against the header that `InlineRuntimeHeaderClight.build` builds: the
lowerings are those `data` selects, and every other fact follows from the
build.
-/
noncomputable def Setting.ofHeaderBuild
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
    (importedInitializationFunctions : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate) :
    Setting adapter data
      (adapter.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt) where
  condition := data.resultIsOk
  success := data.runAfterInitializationLoweringData
  returnCondition := data.returnResultCondition
  finalize := data.finalizeTaskManager
  programCertificate :=
    EmittedProgram.Certificate.ofEntryAdapter adapter
      importedInitializationFunctions headerBuilt
  programInput_eq := rfl
  composites_eq := rfl
  initializeTaskManagerBoundary :=
    Classical.choice <|
      headerBoundary_nonempty headerBuilt
        (GeneratedMainRuntimeHeaderClight.Operation.spec_mem_externalSpecs _
          .initializeTaskManager)
        (by decide)
  runMainBoundary :=
    Classical.choice <|
      headerBoundary_nonempty headerBuilt
        (RunMainHeaderClight.spec_mem_externalSpecs _) (by decide)
  finalizeBoundary :=
    Classical.choice <|
      headerBoundary_nonempty headerBuilt
        (GeneratedMainRuntimeHeaderClight.Operation.spec_mem_externalSpecs _
          .finalizeTaskManager)
        (by decide)
  showErrorBoundary :=
    Classical.choice <|
      headerBoundary_nonempty headerBuilt
        (GeneratedMainRuntimeHeaderClight.Operation.spec_mem_externalSpecs _
          .resultShowError)
        (by decide)
  decrementHeader :=
    { dec :=
        Classical.choice <|
          headerBoundary_nonempty headerBuilt
            (OwnershipDecrementHeaderClight.decSpec_mem_externalSpecs _)
            (by decide)
      decRef :=
        Classical.choice <|
          headerBoundary_nonempty headerBuilt
            (OwnershipDecrementHeaderClight.decRefSpec_mem_externalSpecs _)
            (by decide)
      knownLayout :=
        Classical.choice <|
          headerBoundary_nonempty headerBuilt
            (OwnershipDecrementHeaderClight.knownLayoutSpec_mem_externalSpecs _)
            (by decide) }

/--
The success-branch statements of generated `main` before `lean_run_main`, run
from a memory `initialMemory` in which `res` holds `value`, an
`IO.Result.ok payload` object that the caller owns (`decrement`): the test
`lean_io_result_is_ok(res)` runs its internal body and selects the success
branch, `lean_dec_ref(res)` has the effect of the `lean_dec_ref` model of
`DecRefRuntimeLayer` on `value`, and `lean_init_task_manager()` runs as
`runtimeContract` specifies. The three calls keep the `argc`, `argv` and
`res` cells, the caller's local-allocation invariant holds after them, and
they keep every block of `initialMemory` outside the blocks of `value` that
`lean_dec_ref` reads or changes.
-/
theorem Setting.beforeRunMain_exists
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
    {adapter : EntryAdapter.Certificate executable}
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    {program : CheckedProgram}
    (setting : Setting adapter data program)
    {runtime : Runtime.Interface}
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory : Memory.State}
    {value payload : Value}
    (readiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        initialTemps initialMemory value)
    (invariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals initialMemory)
    (representation :
      Result Clight1Execution.ids.projection value initialMemory (.ok payload))
    (decrement :
      DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals value initialMemory)
    (runtimeContract :
      GeneratedMainRuntimeContract.Contract
        (clightModel program runtime) LP64ClightContext.context) :
    ∃ before :
        GeneratedMainSuccessExecution.BeforeRunMainExecutionResources data
          setting.condition setting.success (clightModel program runtime)
          (Clight1FunctionEntry program runtime) continuation
          functionEntryResources.allocationResources.locals initialTemps
          initialMemory,
      GeneratedMainArgumentPreservation.SuccessCallFrames
          functionEntryResources initialMemory before.conditionMemory
          before.decrementMemory before.taskMemory ∧
        Memory.LocalAllocationInvariant program.composites
          functionEntryResources.allocationResources.locals
          before.taskMemory ∧
        ∀ other, initialMemory.validBlock other → ¬ decrement.footprint other →
          initialMemory.AgreesAt before.taskMemory other ∧
            before.taskMemory.validBlock other := by
  let conditionContinuation :
      ClightSemantics.Continuation (clightModel program runtime) :=
    ClightSemantics.Continuation.sequence
      (.ifThenElse
        (.tempVariable setting.condition.resultTemporary
          EmitC.ScalarClight.boolType)
        (.sequence (GeneratedMainSimulation.resultCallStatement LP64ClightContext.context
            setting.success.decrementFunctionIdentifier setting.success.resultIdentifier)
          (.sequence setting.success.taskStatement
            setting.success.runMainStatement))
        data.runAfterInitialization.elseStatement)
      continuation
  obtain ⟨condition⟩ :=
    Condition.ofRepresentation adapter setting.condition.resultIdentifier_eq
      setting.condition.functionIdentifier_eq
      setting.condition.resultTemporary program runtime
      setting.programCertificate setting.composites_eq functionEntryResources
      conditionContinuation initialTemps initialMemory value (.ok payload)
      readiness invariant representation
  have conditionTrue :
      (clightModel program runtime).boolValue condition.call.resultValue
          EmitC.ScalarClight.boolType condition.finalMemory =
        some true := by
    rw [condition.resultValue_eq]
    exact Scalar.boolValueOfBool program runtime condition.finalMemory true
  obtain ⟨decrementExecution, localFrame, outsideFrame⟩ :=
    decrement.exists_execution_outside (program := program)
      (decrement.owned_of_preservesExistingBlocks condition.preservation)
  have globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        (clightModel program runtime) adapter.program := by
    simpa only [← setting.programInput_eq] using
      CertiLean.CompCert.V318.Concrete.Laws.globalEnvironmentAtEveryMemory
        program runtime
  let taskCall :=
    runtimeContract.initializeTaskManager decrementExecution.finalMemory
  refine ⟨
    { conditionMemory := condition.finalMemory
      decrementMemory := decrementExecution.finalMemory
      taskMemory := taskCall.execution.finalMemory
      condition := condition.call
      conditionTrue := conditionTrue
      decrement :=
        GeneratedMainOwnershipDecrementResources.decRef
          (functionEntry := Clight1FunctionEntry program runtime)
          adapter functionEntryResources globalLaws
          (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
            program runtime)
          (.sequence
            (.sequence setting.success.taskStatement
              setting.success.runMainStatement)
            continuation)
          (initialTemps.set setting.condition.resultTemporary
            condition.call.resultValue)
          condition.finalMemory setting.success.resultIdentifier
          setting.success.decrementFunctionIdentifier
          setting.success.resultIdentifier_eq
          setting.success.decrementFunctionIdentifier_eq value
          condition.readiness setting.decrementHeader decrementExecution
      initializeTaskManager :=
        GeneratedMainRuntimeResources.initializeTaskManager
          (functionEntry := Clight1FunctionEntry program runtime)
          adapter setting.success functionEntryResources globalLaws
          (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
            program runtime)
          (.sequence setting.success.runMainStatement continuation)
          (initialTemps.set setting.condition.resultTemporary
            condition.call.resultValue)
          decrementExecution.finalMemory
          setting.initializeTaskManagerBoundary taskCall.execution },
    { resultIsOk :=
        .ofPreservesExistingBlocks functionEntryResources invariant
          condition.preservation
      decrement := .ofLocalFrame functionEntryResources localFrame
      initializeTaskManager :=
        .ofMemoryPreservesDereferences functionEntryResources
          taskCall.preserves }, ?_, ?_⟩
  · show
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals
        taskCall.execution.finalMemory
    rw [taskCall.finalMemory_eq]
    exact condition.invariant.ofPreservesReservedBlocks localFrame
      (fun lookup => ⟨_, _, lookup⟩)
  · intro other valid outside
    show
      initialMemory.AgreesAt taskCall.execution.finalMemory other ∧
        taskCall.execution.finalMemory.validBlock other
    rw [taskCall.finalMemory_eq]
    exact ⟨(condition.preservation.agrees other valid).trans
        (outsideFrame.agrees other outside),
      outsideFrame.validBlock (condition.preservation.validBlock valid)⟩

/--
The run of generated `main` from its function entry when the module
initializer succeeds, as the executions and relations it consists of, in
program order:

* `initialization`, the calls `lean_setup_args(argc, argv)`, the module
  initializer and `lean_io_mark_end_initialization()`, and
  `initializationFrames`, that they keep the `argc`, `argv` and `res` cells;
* `before`, the success-branch statements before `lean_run_main` (the test
  `lean_io_result_is_ok(res)`, `lean_dec_ref(res)` and
  `lean_init_task_manager()`), and `successFrames`, that they keep the same
  cells;
* `callback`, the Clight execution of the generated `run_main` on
  `argc = 0` and the `argv` returned by `lean_setup_args`, and
  `externalExecution`, the `lean_run_main` external call returning its
  result, related by `postCallback` to the callback's final memory, which
  preserves existing blocks (`postCallbackPreserves`);
* `resultCasted` and `assignResult`, the store of that result into `res`;
* `stateRelation`, `sourceRepresentation`, `resultRelation` and `shape`: the
  source state and `IO.Result` value that the callback's memory and result
  represent, and the return form it selects;
* `runtimeContract` and `showError`: the executions of the generated-main
  runtime calls `lean_finalize_task_manager` and
  `lean_io_result_show_error` (on an error result) after `lean_run_main`;
* `decrement`: the final `lean_dec_ref(res)` as an owned-object decrement
  from the memory after the store into `res`: it runs from every later
  memory that keeps the blocks the result owns, has the effect of the
  `lean_dec_ref` model of `DecRefRuntimeLayer`, and keeps every block
  outside them, in particular the caller's locals.

None of the fields is an execution of the body: `certified` composes them
into one.
-/
structure InitializedRun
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
    {adapter : EntryAdapter.Certificate executable}
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    {program : CheckedProgram}
    (setting : Setting adapter data program)
    (runtime : Runtime.Interface)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)) : Type where
  /-- The three calls of the initialization prefix. -/
  initialization :
    GeneratedMainSimulation.InitializationPrefixExecutionResources data
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals initialTemps
      functionEntryResources.entryMemory
  /-- The initialization calls keep the `argc`, `argv` and `res` cells. -/
  initializationFrames :
    GeneratedMainArgumentPreservation.InitializationCallFrames
      functionEntryResources initialization
  /-- The success-branch statements before `lean_run_main`. -/
  before :
    GeneratedMainSuccessExecution.BeforeRunMainExecutionResources data
      setting.condition setting.success
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (.sequence
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement)
        continuation)
      functionEntryResources.allocationResources.locals
      initialization.finalTemps initialization.finalMemory
  /-- The success-branch calls keep the `argc`, `argv` and `res` cells. -/
  successFrames :
    GeneratedMainArgumentPreservation.SuccessCallFrames
      functionEntryResources initialization.finalMemory
      before.conditionMemory before.decrementMemory before.taskMemory
  /-- The execution of the generated `run_main`. -/
  callback :
    CallbackExecution adapter (Clight1FunctionEntry program runtime)
      ((clightModel program runtime).intValue 0)
      initialization.setup.convertedValue before.taskMemory
  /-- The runtime's memory relation around the callback. -/
  postCallback :
    PostCallbackMemoryRelation (clightModel program runtime)
  /-- The `lean_run_main` external call. -/
  externalExecution :
    ExternalExecution postCallback callback
  /-- The callback result is a casted object pointer. -/
  resultCasted :
    ClightSemantics.CastedValue (clightModel program runtime)
      (GeneratedMain.objectPointerType LP64ClightContext.context)
      callback.resultValue
  /-- The memory after the store of the result into `res`. -/
  assignedMemory : Memory.State
  /-- The store of the result into `res`. -/
  assignResult :
    (clightModel program runtime).assign
      (GeneratedMain.objectPointerType LP64ClightContext.context)
      externalExecution.finalMemory
      functionEntryResources.allocationResources.resultBlock
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield callback.resultValue
      assignedMemory
  /-- The runtime's memory relation keeps every existing block. -/
  postCallbackPreserves :
    PostCallbackPreservesExistingBlocks
      (program := program) (runtime := runtime) postCallback
  /-- The block correspondence of the source and target heaps. -/
  blocks : BlockMap
  /-- The source state after the callback. -/
  sourceState : CertiLean.Runtime.State
  /-- The callback's memory represents `sourceState` in the caller's frame. -/
  stateRelation :
    CallerFrameStateRelation Clight1Execution.ids.projection blocks
      program.composites
      functionEntryResources.allocationResources.locals sourceState
      callback.callbackMemory
  /-- The source `IO.Result` value of the callback. -/
  sourceResult : SourceValue
  /-- The shape of `sourceResult`. -/
  sourceView : SourceView
  /-- `sourceResult` has the shape `sourceView` in `sourceState`. -/
  sourceRepresentation :
    SourceRepresentation sourceState sourceResult sourceView
  /-- The callback result represents `sourceResult`. -/
  resultRelation :
    ValueRelation blocks sourceResult callback.resultValue
  /-- The return form `sourceView` selects. -/
  shape :
    Shape executable.entryPoint.hasExitCode sourceView
  /-- The specifications of the generated-main runtime calls. -/
  runtimeContract :
    GeneratedMainRuntimeContract.Contract
      (clightModel program runtime) LP64ClightContext.context
  /-- The `lean_io_result_show_error(res)` call on an error result. -/
  showError :
    ∀ {memory errorValue},
      Result Clight1Execution.ids.projection callback.resultValue memory
          (.error errorValue) →
        GeneratedMainRuntimeContract.PreservingExecution
          (clightModel program runtime) LP64ClightContext.context
          .resultShowError [callback.resultValue] memory
  /-- The `lean_dec_ref(res)` call on the result, owned by the caller from
  the memory after the store into `res`. -/
  decrement :
    DecRefRuntimeLayer.OwnedDecrement runtime
      functionEntryResources.allocationResources.locals
      callback.resultValue assignedMemory

/--
Execute the body of generated `main` from its function entry: the run `run`
in the setting `setting` composes to an execution of the whole body, which
returns a value allowed by the run's source result shape (`Shape.Returns`):
with an exit code, its C `int`.

The callback's state relation carries the generated caller's automatic-frame
invariant. The runtime wrapper uses its existing-block preservation law, and
the final `res` store is handled by the concrete memory theory.
-/
theorem exists_execution_returns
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
    {adapter : EntryAdapter.Certificate executable}
    {generatedCertificate :
      GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData
        generatedCertificate}
    {program : CheckedProgram}
    (setting : Setting adapter data program)
    (runtime : Runtime.Interface)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    {initialTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    (run :
      InitializedRun setting runtime functionEntryResources continuation
        initialTemps) :
    ∃ body :
      GeneratedMainSimulation.GeneratedMainBodyExecutionResources data
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime) continuation
        functionEntryResources.allocationResources.locals initialTemps
        functionEntryResources.entryMemory,
      run.shape.Returns body.suffix.returnResult.returnedValue := by
  obtain ⟨⟨success, agreement⟩⟩ :=
    GeneratedMainSuccessExecution.withCallbackResources_nonempty
      setting.condition setting.success functionEntryResources
      (CertiLean.CompCert.V318.Concrete.Laws.generatedMainParameters
        program runtime)
      (CertiLean.CompCert.V318.Concrete.Laws.byValueAssignment
        program runtime)
      (CertiLean.CompCert.V318.Concrete.Laws.pointerMemory
        program runtime)
      run.initialization run.initializationFrames
      (.sequence
        (.sequence data.finalizeTaskManagerStatement
          data.returnResultStatement)
        continuation)
      run.before run.successFrames run.callback run.externalExecution
      setting.runMainBoundary
      (CertiLean.CompCert.V318.Concrete.Laws.functionClassification
        program runtime)
      run.resultCasted run.assignResult
  let finalizedPackage :=
    SuccessfulTail.finalizeOfSourceResult adapter setting.condition
      setting.success program runtime setting.programInput_eq
      setting.composites_eq functionEntryResources
      continuation run.initialization.finalTemps
      run.initialization.finalMemory
      success run.callback run.externalExecution agreement
      run.postCallbackPreserves run.blocks run.stateRelation
      run.sourceRepresentation run.resultRelation run.assignResult
      setting.finalize setting.finalizeBoundary run.runtimeContract
  obtain ⟨targetView, ⟨finalized, viewRelation⟩⟩ := finalizedPackage
  have returnedShowError :
      ∀ {memory errorValue},
        Result Clight1Execution.ids.projection success.runMain.convertedValue memory
            (.error errorValue) →
          GeneratedMainRuntimeContract.PreservingExecution
            (clightModel program runtime) LP64ClightContext.context
            .resultShowError [success.runMain.convertedValue] memory := by
    intro memory errorValue representation
    rw [agreement.convertedValue_eq] at representation ⊢
    exact run.showError representation
  have returnedDecrement :
      DecRefRuntimeLayer.OwnedDecrement runtime
        functionEntryResources.allocationResources.locals
        success.runMain.convertedValue
        finalized.resources.finalize.finalMemory := by
    have transport :
        ∀ {value value' : Value} {memory memory' : Memory.State},
          value = value' → memory = memory' →
            DecRefRuntimeLayer.OwnedDecrement runtime
                functionEntryResources.allocationResources.locals value memory →
              DecRefRuntimeLayer.OwnedDecrement runtime
                functionEntryResources.allocationResources.locals value' memory' := by
      intro value value' memory memory' value_eq memory_eq decrement
      subst value_eq
      subst memory_eq
      exact decrement
    exact transport agreement.convertedValue_eq.symm
      (finalized.finalMemory_eq.trans agreement.finalMemory_eq).symm run.decrement
  obtain ⟨tail, returns⟩ :=
    Return.exists_execution_returns adapter setting.condition
      setting.success setting.returnCondition program runtime
      setting.programCertificate setting.programInput_eq
      setting.composites_eq functionEntryResources continuation
      run.initialization.finalTemps run.initialization.finalMemory
      run.shape finalized viewRelation setting.showErrorBoundary
      returnedShowError
      setting.decrementHeader returnedDecrement
  exact
    ⟨GeneratedMainBodyExecution.ofPrefixAndSuffix run.initialization
      tail.suffix, returns⟩

end CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Body

/-!
## The body execution of generated `main` in the LP64 exact-header program

`EntryAdapter.Certificate.lp64_generatedMainBodyExecution_exists` instantiates
`Body.exists_execution_returns` at the concrete LP64 program
`lp64_headerCheckedProgram`, the function entry built from the concrete
memory laws, the wrapper's call continuation and the undefined temporaries of
generated `main`: it produces the body obligation
`LP64GeneratedMainBodyExecution` of `lp64_adaptedExecutionResourcesOfBody`.
-/

namespace CertiLean.EmitC.EntryAdapter

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain

/--
The function-entry resources of generated `main` in the LP64 exact-header
program at `initialMemory`, built from the concrete memory laws: the
`functionEntry` of `LP64GeneratedMainBodyExecution`.
-/
noncomputable abbrev Certificate.lp64_functionEntryResources
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain)
    (initialMemory : Memory.State) :
    GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
      (clightModel
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (allocator
        (certificate.lp64_headerCheckedProgram
          importedInitializationFunctions headerBuilt)
        runtimeInterface)
      (.long 0) initialMemory :=
  GeneratedMainSimulation.GeneratedMainFunctionEntryResources.ofMemoryLaws
    data _ _ _ initialMemory LP64ClightContext.sourceIdentifiersInjective
    (Concrete.Laws.functionEntry
      (certificate.lp64_headerCheckedProgram
        importedInitializationFunctions headerBuilt)
      runtimeInterface)

/--
The run of generated `main` in the LP64 exact-header program from the entry
`lp64_functionEntryResources`, with the wrapper's call continuation and the
undefined temporaries of generated `main`, gives the body obligation
`LP64GeneratedMainBodyExecution`, returning a value allowed by the run's
source result shape (`Shape.Returns`).
-/
theorem Certificate.lp64_generatedMainBodyExecution_exists
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime LP64ClightContext.context header main}
    (certificate : Certificate executable)
    (importedInitializationFunctions : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build
          LP64ClightContext.context importedInitializationFunctions =
        .ok header)
    (runtimeInterface : Runtime.Interface)
    {generatedMain :
      GeneratedMain.Certificate certificate.occurrence}
    (data :
      GeneratedMainSimulation.InitializationPrefixLoweringData generatedMain)
    (initialMemory : Memory.State)
    (run :
      Body.InitializedRun
        (Body.Setting.ofHeaderBuild certificate
          importedInitializationFunctions headerBuilt data)
        runtimeInterface
        (certificate.lp64_functionEntryResources
          importedInitializationFunctions headerBuilt runtimeInterface data
          initialMemory)
        (GeneratedMainSimulation.wrapperCallContinuation certificate _)
        (ClightSemantics.createUndefinedTemps _
          certificate.occurrence.loweredFunction.function.temporaries)) :
    ∃ body :
      certificate.LP64GeneratedMainBodyExecution
        importedInitializationFunctions headerBuilt runtimeInterface data
        initialMemory,
      run.shape.Returns body.suffix.returnResult.returnedValue :=
  Body.exists_execution_returns _ runtimeInterface _ _ run

end CertiLean.EmitC.EntryAdapter
