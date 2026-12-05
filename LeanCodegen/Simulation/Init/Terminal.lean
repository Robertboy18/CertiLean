/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Init.Exec
import LeanCodegen.Simulation.Call.Box

/-!
# Execution of the generated initializer result

This module connects the exact terminal expression emitted for a successful
module initializer to the source-stage (Clight1) internal definitions of
`lean_box` and `lean_io_result_mk_ok` in the pinned Lean runtime header,
resolved through `Clight1.RuntimeHeader.InitializationBoundaryCertificate`.
The `lean_box(0)` call is the record `FinalReturnBoxCall`, whose callee runs
through `Clight1.BoxExecution.BodyExecution`; the `lean_io_result_mk_ok` call
runs through `Clight1.MkOkExecution.BodyExecution`, whose only execution
premises are its `lean_alloc_ctor` and `lean_ctor_set` calls.
-/

/-!
## Source-stage execution of `lean_io_result_mk_ok`

At Clight1 the parameter `value` and the source local `result` of
`lean_io_result_mk_ok` are memory variables. `BodyExecution` keeps the two
runtime calls `lean_alloc_ctor` and `lean_ctor_set` as execution premises and
derives the rest of the body: the store of the allocated object into
`result`, the memory reads of `result` and `value`, and the return.
-/

namespace LeanCodegen.EmitC.Clight1.MkOkExecution

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open InitializationHeaderClight in
/-- The restored source-stage body of `lean_io_result_mk_ok`. -/
theorem mkOkFunction_body
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers)
    (parameter_ne : ids.mkOkParameter ≠ ids.mkOkAllocTemporary)
    (result_ne : ids.mkOkResult ≠ ids.mkOkAllocTemporary) :
    (InitializationHeader.mkOkFunction context ids).body =
      .sequence
        (.sequence
          (.call (some ids.mkOkAllocTemporary)
            (allocCtorFunction context ids) [zero, one, zero])
          (.assign (.variable ids.mkOkResult (objectPointerType context))
            (.tempVariable ids.mkOkAllocTemporary
              (objectPointerType context))))
        (.sequence
          (.call none (ctorSetFunction context ids)
            [.variable ids.mkOkResult (objectPointerType context), zero,
              .variable ids.mkOkParameter (objectPointerType context)])
          (.return
            (some (.variable ids.mkOkResult
              (objectPointerType context))))) := by
  simp [InitializationHeader.mkOkFunction,
    InitializationHeader.mkOkLiftedVariables,
    RestoreLiftedBindings.function, InitializationHeaderClight.mkOkFunction,
    mkOkBody, mkOkAllocateCall, mkOkSaveResult, mkOkSetValueCall,
    mkOkReturn, RestoreLiftedBindings.statement,
    RestoreLiftedBindings.expression, RestoreLiftedBindings.bindingType?,
    allocCtorFunction, ctorSetFunction, zero, one, parameter_ne, result_ne]


open InitializationHeaderClight in
/--
Execution of the restored source-stage `lean_io_result_mk_ok` body. The
`lean_alloc_ctor` and `lean_ctor_set` calls are the only execution premises;
the memory store of `result`, its two memory reads, the read of the
memory-bound parameter `value`, and the surrounding control flow are derived.
-/
structure BodyExecution
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : InitializationHeaderClight.Identifiers)
    (argumentValue resultValue : model.Value)
    (initialMemory finalMemory : model.Memory) : Type where
  parameter_ne : ids.mkOkParameter ≠ ids.mkOkAllocTemporary
  result_ne : ids.mkOkResult ≠ ids.mkOkAllocTemporary
  bodyMemory : model.Memory
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (InitializationHeader.mkOkFunction context ids)
      [argumentValue] initialMemory locals temps bodyMemory
  allocationTarget :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      bodyMemory ids.allocCtor [uint32Type, uint32Type, uint32Type]
      (objectPointerType context) Clight.defaultCallingConvention
  allocationFunction_eq :
    allocationTarget.calledFunction = allocCtorFundef context
  allocationZeroCast :
    model.cast (model.intValue 0) signedIntType uint32Type bodyMemory =
      some (model.intValue 0)
  allocationOneCast :
    model.cast (model.intValue 1) signedIntType uint32Type bodyMemory =
      some (model.intValue 1)
  allocatedValue : model.Value
  allocatedMemory : model.Memory
  allocationTraces : List model.Trace
  executeAllocation :
    ∀ continuation : ClightSemantics.Continuation model,
      ClightSemantics.Steps model functionEntry
        (.calling allocationTarget.calledFunction
          [model.intValue 0, model.intValue 1, model.intValue 0]
          (.call (some ids.mkOkAllocTemporary)
            (InitializationHeader.mkOkFunction context ids) locals temps
            continuation)
          bodyMemory)
        allocationTraces
        (.executing (InitializationHeader.mkOkFunction context ids) .skip
          continuation locals (temps.set ids.mkOkAllocTemporary allocatedValue)
          allocatedMemory)
  resultBlock : model.Block
  resultLookup :
    locals ids.mkOkResult = some (resultBlock, objectPointerType context)
  savedValue : model.Value
  saveCast :
    model.cast allocatedValue (objectPointerType context)
        (objectPointerType context) allocatedMemory =
      some savedValue
  savedMemory : model.Memory
  save :
    model.assign (objectPointerType context) allocatedMemory resultBlock
      model.zeroOffset model.fullBitfield savedValue savedMemory
  setterTarget :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals
      (temps.set ids.mkOkAllocTemporary allocatedValue) savedMemory
      ids.ctorSet
      [objectPointerType context, uint32Type, objectPointerType context]
      .void Clight.defaultCallingConvention
  setterFunction_eq :
    setterTarget.calledFunction = ctorSetFundef context
  objectValue : model.Value
  objectRead :
    InternalExecution.LocalRead model locals savedMemory ids.mkOkResult
      (objectPointerType context) objectValue
  objectArgument : model.Value
  objectCast :
    model.cast objectValue (objectPointerType context)
        (objectPointerType context) savedMemory =
      some objectArgument
  setterIndexCast :
    model.cast (model.intValue 0) signedIntType uint32Type savedMemory =
      some (model.intValue 0)
  storedArgument : model.Value
  argumentRead :
    InternalExecution.LocalRead model locals savedMemory ids.mkOkParameter
      (objectPointerType context) storedArgument
  valueArgument : model.Value
  argumentCast :
    model.cast storedArgument (objectPointerType context)
        (objectPointerType context) savedMemory =
      some valueArgument
  storedMemory : model.Memory
  setterTraces : List model.Trace
  executeSetter :
    ∀ continuation : ClightSemantics.Continuation model,
      ClightSemantics.Steps model functionEntry
        (.calling setterTarget.calledFunction
          [objectArgument, model.intValue 0, valueArgument]
          (.call none (InitializationHeader.mkOkFunction context ids) locals
            (temps.set ids.mkOkAllocTemporary allocatedValue) continuation)
          savedMemory)
        setterTraces
        (.executing (InitializationHeader.mkOkFunction context ids) .skip
          continuation locals (temps.set ids.mkOkAllocTemporary allocatedValue)
          storedMemory)
  returnedObject : model.Value
  returnRead :
    InternalExecution.LocalRead model locals storedMemory ids.mkOkResult
      (objectPointerType context) returnedObject
  returnCast :
    model.cast returnedObject (objectPointerType context)
        (objectPointerType context) storedMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals) storedMemory finalMemory

/-- The traces of a source-stage `lean_io_result_mk_ok` execution. -/
def BodyExecution.traces
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InitializationHeaderClight.Identifiers}
    {argumentValue resultValue : model.Value}
    {initialMemory finalMemory : model.Memory}
    (execution :
      BodyExecution context model functionEntry ids argumentValue
        resultValue initialMemory finalMemory) :
    List model.Trace :=
  InitializationHeaderClight.mkOkExecutionTraces execution.allocationTraces
    execution.setterTraces

/--
The source-stage `lean_io_result_mk_ok` body runs from its call to the return
into the caller, with `result` set to `resultValue` in the caller.
-/
theorem BodyExecution.steps
    {context : ToClight.Context}
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : InitializationHeaderClight.Identifiers}
    {argumentValue resultValue : model.Value}
    {initialMemory finalMemory : model.Memory}
    (execution :
      BodyExecution context model functionEntry ids argumentValue
        resultValue initialMemory finalMemory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (InitializationHeader.mkOkFunction context ids))
        [argumentValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      execution.traces
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  have body := mkOkFunction_body context ids execution.parameter_ne
    execution.result_ne
  have allocationArguments :
      ClightSemantics.EvalExprList model execution.locals execution.temps
        execution.bodyMemory
        [InitializationHeaderClight.zero, InitializationHeaderClight.one,
          InitializationHeaderClight.zero]
        [InitializationHeaderClight.uint32Type,
          InitializationHeaderClight.uint32Type,
          InitializationHeaderClight.uint32Type]
        [model.intValue 0, model.intValue 1, model.intValue 0] :=
    .cons .constInt execution.allocationZeroCast <|
      .cons .constInt execution.allocationOneCast <|
        .cons .constInt execution.allocationZeroCast .nil
  have setterArguments :
      ClightSemantics.EvalExprList model execution.locals
        (execution.temps.set ids.mkOkAllocTemporary execution.allocatedValue)
        execution.savedMemory
        [.variable ids.mkOkResult
            (InitializationHeaderClight.objectPointerType context),
          InitializationHeaderClight.zero,
          .variable ids.mkOkParameter
            (InitializationHeaderClight.objectPointerType context)]
        [InitializationHeaderClight.objectPointerType context,
          InitializationHeaderClight.uint32Type,
          InitializationHeaderClight.objectPointerType context]
        [execution.objectArgument, model.intValue 0,
          execution.valueArgument] :=
    .cons execution.objectRead.evaluation execution.objectCast <|
      .cons .constInt execution.setterIndexCast <|
        .cons execution.argumentRead.evaluation execution.argumentCast .nil
  have saveLValue :
      ClightSemantics.EvalLValue model execution.locals
        (execution.temps.set ids.mkOkAllocTemporary execution.allocatedValue)
        execution.allocatedMemory
        (.variable ids.mkOkResult
          (InitializationHeaderClight.objectPointerType context))
        execution.resultBlock model.zeroOffset model.fullBitfield :=
    .local execution.resultLookup
  have returnEvaluation :=
    execution.returnRead.evaluation
      (temps := execution.temps.set ids.mkOkAllocTemporary
        execution.allocatedValue)
  clight_steps [execution.entry, body,
    execution.allocationTarget.classify,
    execution.allocationTarget.evaluateFunction, allocationArguments,
    execution.allocationTarget.findFunction,
    execution.allocationTarget.functionType, execution.executeAllocation,
    saveLValue, execution.saveCast, execution.save,
    execution.setterTarget.classify, execution.setterTarget.evaluateFunction,
    setterArguments, execution.setterTarget.findFunction,
    execution.setterTarget.functionType, execution.executeSetter,
    returnEvaluation, execution.returnCast, execution.freeLocals]

end LeanCodegen.EmitC.Clight1.MkOkExecution

namespace LeanCodegen.EmitC.InitializationTerminalExecution

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open InitializationSimulation

/--
A resolved direct-call target whose callee is one exact internal Clight
function supplied by the pinned header.
-/
structure ResolvedInternalHeaderTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (function : Clight.Function)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention) where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory identifier argumentTypes resultType convention
  calledFunction_eq :
    target.calledFunction = .internal function

/--
For every initialization-header boundary certificate of `context` and `header` with identifiers
`ids`, the box-function identifier of the terminal return lowering `exact` is `ids.box`.
-/
theorem OkZeroFinalReturnLoweringData.boxIdentifier_eq_header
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape)
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids) :
    exact.expression.boxFunctionIdentifier = ids.box := by
  have identifier_eq :=
    exact.expression.boxFunctionIdentifier_eq
  rw [certificate.boxIdentifier_eq] at identifier_eq
  exact
    (Option.some.inj identifier_eq).symm

/--
For every initialization-header boundary certificate of `context` and `header` with identifiers
`ids`, the `mkOk`-function identifier of the terminal return lowering `exact` is `ids.mkOk`.
-/
theorem OkZeroFinalReturnLoweringData.mkOkIdentifier_eq_header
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape)
    {ids : InitializationHeaderClight.Identifiers}
    (certificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids) :
    exact.expression.mkOkFunctionIdentifier = ids.mkOk := by
  have identifier_eq :=
    exact.expression.mkOkFunctionIdentifier_eq
  rw [certificate.mkOkIdentifier_eq] at identifier_eq
  exact
    (Option.some.inj identifier_eq).symm

/--
Resolve the exact `lean_box` identifier emitted in the initializer to the
internal Clight body reconstructed from the pinned header.
-/
noncomputable def OkZeroFinalReturnLoweringData.boxTargetInAdapter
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape)
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedInternalHeaderTarget model allocation.locals temps memory
      exact.expression.boxFunctionIdentifier
      (Clight1.InitializationHeader.boxFunction context ids)
      [InitializationHeaderClight.sizeType context]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention := by
  have assembledMember :
      (ids.box,
        .function
          (.internal
            (Clight1.InitializationHeader.boxFunction context ids))) ∈
        executable.assembled.program.definitions :=
    executable.assembled.headerDefinition_mem
      headerCertificate.boxMember
  have adaptedMember :
      (ids.box,
        .function
          (.internal
            (Clight1.InitializationHeader.boxFunction context ids))) ∈
        adapter.program.definitions :=
    adapter.originalDefinition_mem assembledMember
  let rawResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory ids.box
        (.internal
          (Clight1.InitializationHeader.boxFunction context ids)) :=
    (globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember
  have identifier_eq :=
    _root_.LeanCodegen.EmitC.InitializationTerminalExecution.OkZeroFinalReturnLoweringData.boxIdentifier_eq_header
      exact headerCertificate
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        exact.expression.boxFunctionIdentifier
        (.internal
          (Clight1.InitializationHeader.boxFunction context ids)) :=
    identifier_eq.symm ▸ rawResolution
  have functionType :
      ClightSemantics.fundefType
          (.internal
            (Clight1.InitializationHeader.boxFunction context ids)) =
        .function [InitializationHeaderClight.sizeType context]
          (GeneratedMain.objectPointerType context)
          Clight.defaultCallingConvention := by
    rfl
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps)
      programResolution
      (allocation.localAbsentOfSourceName
        exact.expression.boxFunctionIdentifier_eq
        (by decide) (by decide))
      functionType
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Resolve the exact `lean_io_result_mk_ok` identifier emitted in the initializer
to the internal Clight body reconstructed from the pinned header.
-/
noncomputable def OkZeroFinalReturnLoweringData.mkOkTargetInAdapter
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape)
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedInternalHeaderTarget model allocation.locals temps memory
      exact.expression.mkOkFunctionIdentifier
      (Clight1.InitializationHeader.mkOkFunction context ids)
      [GeneratedMain.objectPointerType context]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention := by
  have assembledMember :
      (ids.mkOk,
        .function
          (.internal
            (Clight1.InitializationHeader.mkOkFunction context ids))) ∈
        executable.assembled.program.definitions :=
    executable.assembled.headerDefinition_mem
      headerCertificate.mkOkMember
  have adaptedMember :
      (ids.mkOk,
        .function
          (.internal
            (Clight1.InitializationHeader.mkOkFunction context ids))) ∈
        adapter.program.definitions :=
    adapter.originalDefinition_mem assembledMember
  let rawResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory ids.mkOk
        (.internal
          (Clight1.InitializationHeader.mkOkFunction context ids)) :=
    (globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
      adapter.definitionNamesNodup adaptedMember
  have identifier_eq :=
    _root_.LeanCodegen.EmitC.InitializationTerminalExecution.OkZeroFinalReturnLoweringData.mkOkIdentifier_eq_header
      exact headerCertificate
  let programResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        exact.expression.mkOkFunctionIdentifier
        (.internal
          (Clight1.InitializationHeader.mkOkFunction context ids)) :=
    identifier_eq.symm ▸ rawResolution
  have functionType :
      ClightSemantics.fundefType
          (.internal
            (Clight1.InitializationHeader.mkOkFunction context ids)) =
        .function [GeneratedMain.objectPointerType context]
          (GeneratedMain.objectPointerType context)
          Clight.defaultCallingConvention := by
    rfl
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps)
      programResolution
      (allocation.localAbsentOfSourceName
        exact.expression.mkOkFunctionIdentifier_eq
        (by decide) (by decide))
      functionType
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
A call target in the adapted program that resolves to the exact fundef
`fundef` of the runtime header.
-/
structure ResolvedHeaderFundefTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (fundef : Clight.Fundef)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention) where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory identifier argumentTypes resultType convention
  calledFunction_eq :
    target.calledFunction = fundef

/--
Resolve the `lean_alloc_ctor` call of the source-stage
`lean_io_result_mk_ok` body to the external declaration of the runtime header
in the adapted program, from any locals that do not bind its identifier.
-/
noncomputable def allocationTargetInAdapter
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
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals ids.allocCtor = none)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedHeaderFundefTarget model locals temps memory ids.allocCtor
      (InitializationHeaderClight.allocCtorFundef context)
      [InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.uint32Type]
      (InitializationHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention where
  target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      ((globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem
          (executable.assembled.headerDefinition_mem
            headerCertificate.allocCtorMember)))
      localAbsent rfl (classification.classifyFunctionType _ _ _)
  calledFunction_eq := rfl

/--
Resolve the `lean_ctor_set` call of the source-stage
`lean_io_result_mk_ok` body to the external declaration of the runtime header
in the adapted program, from any locals that do not bind its identifier.
-/
noncomputable def setterTargetInAdapter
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
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals ids.ctorSet = none)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ResolvedHeaderFundefTarget model locals temps memory ids.ctorSet
      (InitializationHeaderClight.ctorSetFundef context)
      [InitializationHeaderClight.objectPointerType context,
        InitializationHeaderClight.uint32Type,
        InitializationHeaderClight.objectPointerType context]
      .void Clight.defaultCallingConvention where
  target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      ((globalLaws.atMemory memory).resolveFunctionMemberWithoutLocals
        adapter.definitionNamesNodup
        (adapter.originalDefinition_mem
          (executable.assembled.headerDefinition_mem
            headerCertificate.ctorSetMember)))
      localAbsent rfl (classification.classifyFunctionType _ _ _)
  calledFunction_eq := rfl

/--
The call `lean_box(0)` in the successful terminal: the literal `0` cast to
`size_t`, the source-stage `lean_box` body run on it from `initialMemory` to
`boxMemory`, and the identity cast of its result to `lean_object *` in
`boxMemory`.
-/
structure FinalReturnBoxCall
    (context : ToClight.Context)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : InitializationHeaderClight.Identifiers)
    (initialMemory boxMemory : model.Memory) : Type where
  argumentValue : model.Value
  argumentCast :
    model.cast (model.intValue (UInt32.ofNat 0))
        GeneratedMainSimulation.integerZeroExpression.typeOf
        (InitializationHeaderClight.sizeType context) initialMemory =
      some argumentValue
  resultValue : model.Value
  body :
    Clight1.BoxExecution.BodyExecution context model functionEntry ids
      argumentValue resultValue initialMemory boxMemory
  resultCast :
    model.cast resultValue
        (GeneratedMain.objectPointerType context)
        (GeneratedMain.objectPointerType context)
        boxMemory =
      some resultValue

/--
The model computations that run the successful terminal
`return lean_io_result_mk_ok(lean_box(0));` from `initialMemory`:
the `lean_box(0)` call to `boxMemory`; the execution of the source-stage
`lean_io_result_mk_ok` body on its result, which returns `mkOkResultValue` in
`secondMemory`; the cast
of that value to the initializer's return type; and the release of the
initializer's locals from `secondMemory` to `finalMemory`. Program lookup and
function typing are derived from the assembled-program certificates.
-/
structure FinalReturnExecutionResources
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape)
    (ids : InitializationHeaderClight.Identifiers)
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (allocator : ClightSemantics.LocalAllocator model)
    {allocationInitialMemory : model.Memory}
    (allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory boxMemory secondMemory finalMemory : model.Memory) :
    Type where
  box :
    FinalReturnBoxCall context model functionEntry ids initialMemory
      boxMemory
  mkOkResultValue : model.Value
  mkOk :
    Clight1.MkOkExecution.BodyExecution context model functionEntry ids
      box.resultValue mkOkResultValue boxMemory secondMemory
  returnedValue : model.Value
  returnCast :
    model.cast mkOkResultValue
        (GeneratedMain.objectPointerType context)
        occurrence.loweredFunction.function.returnType secondMemory =
      some returnedValue
  freeLocals :
    model.freeLocals
        (model.blocksOfLocals allocation.locals)
        secondMemory finalMemory

/--
The exact successful terminal statement contains calls and a return, so
CompCert's source-sequence normalization cannot erase it.
-/
theorem OkZeroFinalReturnLoweringData.statement_ne_skip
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    (exact : OkZeroFinalReturnLoweringData data shape) :
    (data.phaseBodyRemainder shape).returnStatement ≠ .skip := by
  rw [exact.statement_eq]
  intro equality
  cases equality

/--
The exact header bodies, assembled-program lookup, and model computations
construct the generic two-call-and-return execution package.
-/
noncomputable def FinalReturnExecutionResources.toSequential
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {exact : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {continuation : ClightSemantics.Continuation model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory boxMemory secondMemory finalMemory : model.Memory}
    (resources :
      FinalReturnExecutionResources exact ids model functionEntry
        allocator allocation temps initialMemory boxMemory secondMemory
        finalMemory) :
    ResolvedSequentialCallReturnResources model functionEntry
      occurrence.loweredFunction.function continuation allocation.locals
      temps initialMemory boxMemory secondMemory finalMemory
      exact.expression.boxTemporary
      (boxFunction context exact.expression.boxFunctionIdentifier)
      [GeneratedMainSimulation.integerZeroExpression]
      [InitializationHeaderClight.sizeType context]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention
      exact.expression.mkOkTemporary
      (mkOkFunction context exact.expression.mkOkFunctionIdentifier)
      [.tempVariable exact.expression.boxTemporary
        (GeneratedMain.objectPointerType context)]
      [GeneratedMain.objectPointerType context]
      (GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention := by
  let boxTarget :=
    _root_.LeanCodegen.EmitC.InitializationTerminalExecution.OkZeroFinalReturnLoweringData.boxTargetInAdapter
      exact headerCertificate allocation globalLaws classification temps
      initialMemory
  let afterBoxTemps :=
    temps.set exact.expression.boxTemporary resources.box.resultValue
  let mkOkTarget :=
    _root_.LeanCodegen.EmitC.InitializationTerminalExecution.OkZeroFinalReturnLoweringData.mkOkTargetInAdapter
      exact headerCertificate allocation globalLaws classification
      afterBoxTemps boxMemory
  let first :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry occurrence.loweredFunction.function
        (.sequence
          (.call (some exact.expression.mkOkTemporary)
            (mkOkFunction context
              exact.expression.mkOkFunctionIdentifier)
            [.tempVariable exact.expression.boxTemporary
              (GeneratedMain.objectPointerType context)])
          (.sequence
            (.return
              (some
                (.tempVariable exact.expression.mkOkTemporary
                  (GeneratedMain.objectPointerType context))))
            continuation))
        allocation.locals temps initialMemory boxMemory
        exact.expression.boxTemporary
        (boxFunction context exact.expression.boxFunctionIdentifier)
        [GeneratedMainSimulation.integerZeroExpression]
        [InitializationHeaderClight.sizeType context]
        (GeneratedMain.objectPointerType context)
        Clight.defaultCallingConvention := by
    refine {
      calledFunction := boxTarget.target.calledFunction
      functionValue := boxTarget.target.functionValue
      resultValue := resources.box.resultValue
      argumentValues := [resources.box.argumentValue]
      calleeTraces :=
        [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      classify := ?_
      evaluateFunction := ?_
      evaluateArguments := ?_
      findFunction := boxTarget.target.findFunction
      functionType := boxTarget.target.functionType
      executeCallee := ?_
    }
    · simpa [boxFunction, boxFunctionType, Clight.Expr.typeOf] using
        boxTarget.target.classify
    · simpa [boxFunction, boxFunctionType] using
        boxTarget.target.evaluateFunction
    · exact
        .cons .constInt resources.box.argumentCast .nil
    · simpa only [boxTarget.calledFunction_eq] using
        resources.box.body.steps occurrence.loweredFunction.function
          exact.expression.boxTemporary allocation.locals temps _
  let second :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry occurrence.loweredFunction.function
        (.sequence
          (.return
            (some
              (.tempVariable exact.expression.mkOkTemporary
                (GeneratedMain.objectPointerType context))))
          continuation)
        allocation.locals
        (temps.set exact.expression.boxTemporary first.resultValue)
        boxMemory secondMemory exact.expression.mkOkTemporary
        (mkOkFunction context exact.expression.mkOkFunctionIdentifier)
        [.tempVariable exact.expression.boxTemporary
          (GeneratedMain.objectPointerType context)]
        [GeneratedMain.objectPointerType context]
        (GeneratedMain.objectPointerType context)
        Clight.defaultCallingConvention := by
    refine {
      calledFunction := mkOkTarget.target.calledFunction
      functionValue := mkOkTarget.target.functionValue
      resultValue := resources.mkOkResultValue
      argumentValues := [resources.box.resultValue]
      calleeTraces := resources.mkOk.traces
      classify := ?_
      evaluateFunction := ?_
      evaluateArguments := ?_
      findFunction := mkOkTarget.target.findFunction
      functionType := mkOkTarget.target.functionType
      executeCallee := ?_
    }
    · simpa [mkOkFunction, mkOkFunctionType, Clight.Expr.typeOf,
        GeneratedMainSimulation.objectUnaryFunctionType] using
        mkOkTarget.target.classify
    · simpa [mkOkFunction, mkOkFunctionType,
        GeneratedMainSimulation.objectUnaryFunctionType] using
        mkOkTarget.target.evaluateFunction
    · exact
        .cons
          (.temp (by
            simp [first,
              ClightSemantics.TempEnvironment.set]))
          resources.box.resultCast .nil
    · simpa only [mkOkTarget.calledFunction_eq] using
        resources.mkOk.steps occurrence.loweredFunction.function
          exact.expression.mkOkTemporary allocation.locals
          (temps.set exact.expression.boxTemporary resources.box.resultValue)
          _
  exact {
    first
    second
    returnedValue := resources.returnedValue
    returnCast := by
      simpa [second] using resources.returnCast
    freeLocals := resources.freeLocals
  }

/--
Execute the literal terminal statement selected from the
initializer lowering. Both header helpers are resolved from the assembled
program and executed through their exact Clight bodies.
-/
theorem FinalReturnExecutionResources.steps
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
    {occurrence : SelectedOccurrence executable}
    {data : LoweringData occurrence}
    {shape : PhaseBodyShape occurrence}
    {exact : OkZeroFinalReturnLoweringData data shape}
    {adapter : EntryAdapter.Certificate executable}
    {ids : InitializationHeaderClight.Identifiers}
    (headerCertificate :
      Clight1.RuntimeHeader.InitializationBoundaryCertificate
        context header ids)
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {allocator : ClightSemantics.LocalAllocator model}
    {allocationInitialMemory : model.Memory}
    {allocation :
      InitializationAllocationResources data model allocator
        allocationInitialMemory}
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model adapter.program)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws
        model)
    {continuation : ClightSemantics.Continuation model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory boxMemory secondMemory finalMemory : model.Memory}
    (resources :
      FinalReturnExecutionResources exact ids model functionEntry
        allocator allocation temps initialMemory boxMemory secondMemory
        finalMemory) :
    ClightSemantics.Steps model functionEntry
      (.executing occurrence.loweredFunction.function
        (data.phaseBodyRemainder shape).returnStatement
        continuation allocation.locals temps initialMemory)
      (resources.toSequential (continuation := continuation)
        headerCertificate globalLaws classification).traces
      (.returning resources.returnedValue
        continuation.callContinuation finalMemory) := by
  rw [exact.statement_eq]
  exact
    (resources.toSequential (continuation := continuation)
      headerCertificate globalLaws classification).steps

end LeanCodegen.EmitC.InitializationTerminalExecution
