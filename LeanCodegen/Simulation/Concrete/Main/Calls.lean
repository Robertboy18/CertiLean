/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Inline
import LeanCodegen.Simulation.Main.Frame

/-!
# Concrete generated-main calls

The calls generated `main` makes to the internal header wrappers, the result
condition, and the preservation of the result across them.
-/

/-!
## Generated-main calls to exact internal wrappers

The exact runtime header retains three transparent helpers as internal
Clight1 functions. This module packages their complete body executions as the
generic resolved-call resources consumed by the generated-main control-flow
proof.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.Inline

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

private theorem objectParameter_ne_inlineCallTemporary :
    ids.projection.objectParameter ≠ ids.inlineCallTemporary := by
  change
    LP64ClightContext.sourceIdentifier "o" ≠
      LP64ClightContext.freshIdentifier 0
  simp [LP64ClightContext.sourceIdentifier,
    LP64ClightContext.freshIdentifier]

private theorem objectParameter_ne_secondCallTemporary :
    ids.projection.objectParameter ≠ ids.secondCallTemporary := by
  change
    LP64ClightContext.sourceIdentifier "o" ≠
      LP64ClightContext.freshIdentifier 1
  simp [LP64ClightContext.sourceIdentifier,
    LP64ClightContext.freshIdentifier]

private theorem resultParameter_ne_inlineCallTemporary :
    ids.resultParameter ≠ ids.inlineCallTemporary := by
  change
    LP64ClightContext.sourceIdentifier "r" ≠
      LP64ClightContext.freshIdentifier 0
  simp [LP64ClightContext.sourceIdentifier,
    LP64ClightContext.freshIdentifier]

/--
Package one certified internal unary helper as a resolved caller-side result
call. Global lookup and function classification come from the exact checked
program; the callee transition is supplied by the helper-body execution.
-/
noncomputable def unaryResult
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory finalMemory : Memory.State}
    {identifier result : Clight.Ident}
    {argument resultValue : Value}
    {resultType : Clight.CType}
    {function : Clight.Function}
    (functionType :
      ClightSemantics.functionType function =
        InlineHeaderClight.unaryFunctionType ids resultType)
    (member :
      (identifier, .function (.internal function)) ∈
        program.input.definitions)
    (localAbsent : locals identifier = none)
    (argumentExpression : Clight.Expr)
    (evaluateArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        locals temps initialMemory [argumentExpression]
        [InlineHeaderClight.objectPointerType ids] [argument])
    (callee :
      RuntimeRefinement.InternalCalleeExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        function argument resultValue result locals temps
        initialMemory finalMemory) :
    GeneratedMainSimulation.ResolvedCallResultResources
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory finalMemory result
      (.variable identifier
        (InlineHeaderClight.unaryFunctionType ids resultType))
      [argumentExpression] [InlineHeaderClight.objectPointerType ids]
      resultType Clight.defaultCallingConvention := by
  let resolution :=
    certificate.resolveInternal
      (memory := initialMemory)
      runtime functionType member localAbsent
  exact {
    calledFunction := .internal function
    functionValue := resolution.value
    resultValue
    argumentValues := [argument]
    calleeTraces := callee.traces
    classify :=
      (LeanCodegen.CompCert.V318.Concrete.Laws.functionClassification
        program runtime).classifyFunctionType _ _ _
    evaluateFunction := resolution.evaluation temps
    evaluateArguments
    findFunction := resolution.findFunction
    functionType := by
      simpa [ClightSemantics.fundefType,
        InlineHeaderClight.unaryFunctionType] using functionType
    executeCallee := callee.execute caller continuation
  }

/--
Extend a resolved result call whose continuation is the generated assignment
with the exact l-value, cast, and store resources for that assignment.
-/
def withAssignment
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {left : Clight.Expr}
    (call :
      GeneratedMainSimulation.ResolvedCallResultResources model
        functionEntry caller
        (.sequence
          (.assign left (.tempVariable result resultType))
          continuation)
        locals temps initialMemory callMemory result functionExpression
        arguments argumentTypes resultType convention)
    (convertedValue : model.Value)
    (block : model.Block)
    (offset : model.Offset)
    (bitfield : model.Bitfield)
    (evaluateLeft :
      ClightSemantics.EvalLValue model locals
        (temps.set result call.resultValue) callMemory
        left block offset bitfield)
    (castResult :
      model.cast call.resultValue resultType left.typeOf callMemory =
        some convertedValue)
    (assignResult :
      model.assign left.typeOf callMemory block offset bitfield
        convertedValue finalMemory) :
    GeneratedMainSimulation.ResolvedCallAssignmentResources model
      functionEntry caller continuation locals temps initialMemory
      callMemory finalMemory result functionExpression arguments
      argumentTypes resultType convention left where
  calledFunction := call.calledFunction
  functionValue := call.functionValue
  resultValue := call.resultValue
  convertedValue := convertedValue
  argumentValues := call.argumentValues
  calleeTraces := call.calleeTraces
  block := block
  offset := offset
  bitfield := bitfield
  classify := call.classify
  evaluateFunction := call.evaluateFunction
  evaluateArguments := call.evaluateArguments
  findFunction := call.findFunction
  functionType := call.functionType
  executeCallee := call.executeCallee
  evaluateLeft := evaluateLeft
  castResult := castResult
  assignResult := assignResult

/-- Caller resources for the exact internal `lean_io_result_is_ok`. -/
noncomputable def resultIsOk
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory bodyMemory callMemory finalMemory : Memory.State}
    {resultObject tagValue comparisonValue resultValue : Value}
    (result : Clight.Ident)
    (argumentExpression : Clight.Expr)
    (localAbsent : locals ids.resultIsOk = none)
    (evaluateArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        locals temps initialMemory [argumentExpression]
        [InlineHeaderClight.objectPointerType ids] [resultObject])
    (execution :
      LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.ResultIsOkExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        ids resultObject tagValue comparisonValue resultValue
        initialMemory bodyMemory callMemory finalMemory) :
    GeneratedMainSimulation.ResolvedCallResultResources
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory finalMemory result
      (InlineHeaderClight.functionExpression
        ids ids.resultIsOk InlineHeaderClight.boolType)
      [argumentExpression] [InlineHeaderClight.objectPointerType ids]
      InlineHeaderClight.boolType Clight.defaultCallingConvention :=
  unaryResult program runtime certificate
    (functionType := by rfl)
    certificate.resultIsOkMember localAbsent argumentExpression
    evaluateArguments
    (execution.callee resultParameter_ne_inlineCallTemporary
      result locals temps)

/-- Caller resources for the exact internal `lean_io_result_get_value`. -/
noncomputable def resultGetValue
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory bodyMemory callMemory finalMemory : Memory.State}
    {resultObject indexValue payloadValue resultValue : Value}
    (result : Clight.Ident)
    (argumentExpression : Clight.Expr)
    (localAbsent : locals ids.resultGetValue = none)
    (evaluateArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        locals temps initialMemory [argumentExpression]
        [InlineHeaderClight.objectPointerType ids] [resultObject])
    (execution :
      LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.ResultGetValueExecution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        ids resultObject indexValue payloadValue resultValue
        initialMemory bodyMemory callMemory finalMemory) :
    GeneratedMainSimulation.ResolvedCallResultResources
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory finalMemory result
      (InlineHeaderClight.functionExpression
        ids ids.resultGetValue (InlineHeaderClight.objectPointerType ids))
      [argumentExpression] [InlineHeaderClight.objectPointerType ids]
      (InlineHeaderClight.objectPointerType ids)
      Clight.defaultCallingConvention :=
  unaryResult program runtime certificate
    (functionType := by rfl)
    certificate.resultGetValueMember localAbsent argumentExpression
    evaluateArguments
    (execution.callee resultParameter_ne_inlineCallTemporary
      result locals temps)

/-- Caller resources for the exact internal `lean_unbox_uint32`. -/
noncomputable def unboxUInt32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (certificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialMemory bodyMemory callMemory finalMemory : Memory.State}
    {objectValue unboxedValue resultValue : Value}
    (result : Clight.Ident)
    (argumentExpression : Clight.Expr)
    (localAbsent : locals ids.unboxUInt32 = none)
    (evaluateArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        locals temps initialMemory [argumentExpression]
        [InlineHeaderClight.objectPointerType ids] [objectValue])
    (execution :
      LeanCodegen.EmitC.GeneratedMain.Clight1Execution.Inline.UnboxUInt32Execution
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        ids objectValue unboxedValue resultValue
        initialMemory bodyMemory callMemory finalMemory) :
    GeneratedMainSimulation.ResolvedCallResultResources
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      caller continuation locals temps initialMemory finalMemory result
      (InlineHeaderClight.functionExpression
        ids ids.unboxUInt32 LeanObjectTagClight.uint32Type)
      [argumentExpression] [InlineHeaderClight.objectPointerType ids]
      LeanObjectTagClight.uint32Type Clight.defaultCallingConvention :=
  unaryResult program runtime certificate
    (functionType := by rfl)
    certificate.unboxUInt32Member localAbsent argumentExpression
    evaluateArguments
    (execution.callee objectParameter_ne_inlineCallTemporary
      objectParameter_ne_secondCallTemporary result locals temps)

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.Inline

/-!
## Concrete generated-main result preservation

Internal source-stage Clight helpers allocate and free their own local blocks,
so their final memory need not equal the caller memory. Their concrete
execution does preserve every block already valid in the caller. This module
uses the generated-main local-allocation invariant to transport the exact
`res` read across that weaker, precise relation.
-/

namespace LeanCodegen.EmitC.GeneratedMainResultPreservation

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/--
Concrete preservation of the generated `res` read across an internal call
that preserves every existing caller block.
-/
theorem Readiness.preserveExistingBlocks
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtimeBoundary context header main}
    {adapter : EntryAdapter.Certificate executable}
    {certificate : GeneratedMain.Certificate adapter.occurrence}
    {data :
      GeneratedMainSimulation.InitializationPrefixLoweringData certificate}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    {temps temps' :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory later : Memory.State}
    {value : Value}
    (readiness :
      Readiness data (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        temps memory value)
    (invariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals memory)
    (preservation :
      memory.PreservesExistingBlocks later) :
    Readiness data (clightModel program runtime)
      functionEntryResources.allocationResources.locals
      temps' later value := by
  have valid :
      memory.validBlock
        functionEntryResources.allocationResources.resultBlock :=
    invariant.blockValid
      functionEntryResources.allocationResources.resultLookup
  have earlierDereference :=
    ClightSemantics.EvalExpr.local_variable_dereference
      functionEntryResources.allocationResources.resultLookup
      readiness.evaluation
  exact {
    evaluation :=
      .lvalue
        (.local
          functionEntryResources.allocationResources.resultLookup)
        (by
          change
            Memory.dereferenceLocation
                (GeneratedMain.objectPointerType context) later
                functionEntryResources.allocationResources.resultBlock
                Offset.zero .full =
              some value
          rw [← preservation.dereferenceLocation
            valid (GeneratedMain.objectPointerType context)
            Offset.zero .full]
          exact earlierDereference)
    casted := readiness.casted
  }

/--
The generated-main local-allocation invariant itself survives the same
internal call.
-/
theorem invariant_preserved
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory later : Memory.State}
    (invariant :
      Memory.LocalAllocationInvariant program.composites locals memory)
    (preservation :
      memory.PreservesExistingBlocks later) :
    Memory.LocalAllocationInvariant program.composites locals later :=
  invariant.ofPreservesExistingBlocks preservation

end LeanCodegen.EmitC.GeneratedMainResultPreservation

/-!
## Generated-main result-condition caller

This module connects the represented source-stage
`lean_io_result_is_ok(res)` body to its exact call site in generated `main`.
The resulting package retains the caller-frame facts needed by either final
return branch.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Condition

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/--
Caller-side state after the exact internal
`lean_io_result_is_ok(res)` call of generated `main`, where `resultIdentifier`
is the `res` local, `functionIdentifier` the helper's identifier and
`resultTemporary` the temporary that receives the call's result.
-/
structure Resources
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
    (resultIdentifier functionIdentifier resultTemporary : Clight.Ident)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {entryMemory : Memory.State}
    (functionEntryResources :
      GeneratedMainSimulation.GeneratedMainFunctionEntryResources data
        (clightModel program runtime) (allocator program runtime)
        (.long 0) entryMemory)
    (continuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (value : Value)
    (view : IOResultView Value) where
  finalMemory : Memory.State
  call :
    GeneratedMainSimulation.ResolvedCallResultResources
      (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      adapter.occurrence.loweredFunction.function continuation
      functionEntryResources.allocationResources.locals temps
      initialMemory finalMemory resultTemporary
      (GeneratedMainSimulation.resultIsOkFunction
        LP64ClightContext.context functionIdentifier)
      [GeneratedMain.resultExpression
        LP64ClightContext.context resultIdentifier]
      [GeneratedMain.objectPointerType LP64ClightContext.context]
      EmitC.ScalarClight.boolType
      Clight.defaultCallingConvention
  resultValue_eq :
    call.resultValue =
      LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool view.isOk
  preservation :
    initialMemory.PreservesExistingBlocks finalMemory
  readiness :
    GeneratedMainResultPreservation.Readiness data
      (clightModel program runtime)
      functionEntryResources.allocationResources.locals
      (temps.set resultTemporary call.resultValue)
      finalMemory value
  invariant :
    Memory.LocalAllocationInvariant program.composites
      functionEntryResources.allocationResources.locals finalMemory
  representation :
    Result ids.projection value finalMemory view

/--
Execute the represented internal helper and install its exact result in the
condition temporary `resultTemporary`: either test of `res` in generated
`main` (after module initialization and before the final return).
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
    {resultIdentifier functionIdentifier : Clight.Ident}
    (resultIdentifier_eq :
      LP64ClightContext.context.identifier "res" = some resultIdentifier)
    (functionIdentifier_eq :
      LP64ClightContext.context.identifier "lean_io_result_is_ok" =
        some functionIdentifier)
    (resultTemporary : Clight.Ident)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (programCertificate :
      LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
        program)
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
    (temps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (initialMemory : Memory.State)
    (value : Value)
    (view : IOResultView Value)
    (readiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        temps initialMemory value)
    (invariant :
      Memory.LocalAllocationInvariant program.composites
        functionEntryResources.allocationResources.locals initialMemory)
    (representation :
      Result ids.projection value initialMemory view) :
    Nonempty
      (Resources adapter resultIdentifier functionIdentifier resultTemporary
        program runtime
        functionEntryResources continuation temps initialMemory value view) := by
  obtain ⟨bodyMemory, callMemory, finalMemory, ⟨execution⟩,
      preservation⟩ :=
    Represented.Inline.resultIsOk
      program runtime programCertificate composites_eq representation
  have localAbsent :
      functionEntryResources.allocationResources.locals
          ids.resultIsOk =
        none :=
    functionEntryResources.allocationResources.localAbsentOfSourceName
      (name := "lean_io_result_is_ok")
      (identifier := ids.resultIsOk)
      (by rfl) (by decide) (by decide) (by decide) (by decide)
  have evaluateArguments :
      ClightSemantics.EvalExprList (clightModel program runtime)
        functionEntryResources.allocationResources.locals temps
        initialMemory
        [GeneratedMain.resultExpression
          LP64ClightContext.context resultIdentifier]
        [InlineHeaderClight.objectPointerType ids] [value] := by
    have objectPointerType_eq :
        GeneratedMain.objectPointerType LP64ClightContext.context =
          InlineHeaderClight.objectPointerType ids := by
      rfl
    simpa only [objectPointerType_eq] using
      readiness.objectArgument resultIdentifier_eq
  let internalCall :=
    Caller.Inline.resultIsOk
      (caller := adapter.occurrence.loweredFunction.function)
      (continuation := continuation)
      program runtime programCertificate resultTemporary
      (GeneratedMain.resultExpression
        LP64ClightContext.context resultIdentifier)
      localAbsent evaluateArguments execution
  have functionIdentifier_eq :
      functionIdentifier = ids.resultIsOk :=
    Option.some.inj
      (functionIdentifier_eq.symm.trans (by rfl))
  let callEq :
      GeneratedMainSimulation.ResolvedCallResultResources
        (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        adapter.occurrence.loweredFunction.function continuation
        functionEntryResources.allocationResources.locals temps
        initialMemory finalMemory resultTemporary
        (GeneratedMainSimulation.resultIsOkFunction
          LP64ClightContext.context functionIdentifier)
        [GeneratedMain.resultExpression
          LP64ClightContext.context resultIdentifier]
        [GeneratedMain.objectPointerType LP64ClightContext.context]
        EmitC.ScalarClight.boolType
        Clight.defaultCallingConvention := {
    calledFunction := internalCall.calledFunction
    functionValue := internalCall.functionValue
    resultValue :=
      LeanCodegen.CompCert.V318.Concrete.Scalar.valueOfBool view.isOk
    argumentValues := internalCall.argumentValues
    calleeTraces := internalCall.calleeTraces
    classify := by
      simpa [ids, functionIdentifier_eq,
        GeneratedMainSimulation.resultIsOkFunction,
        GeneratedMainSimulation.resultIsOkFunctionType,
        EmitC.ScalarClight.boolType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.boolType,
        InlineHeaderClight.functionExpression,
        InlineHeaderClight.unaryFunctionType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ProjectionHeaderClight.objectPointerType] using
        internalCall.classify
    evaluateFunction := by
      simpa [ids, functionIdentifier_eq,
        GeneratedMainSimulation.resultIsOkFunction,
        GeneratedMainSimulation.resultIsOkFunctionType,
        EmitC.ScalarClight.boolType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.boolType,
        InlineHeaderClight.functionExpression,
        InlineHeaderClight.unaryFunctionType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ProjectionHeaderClight.objectPointerType] using
        internalCall.evaluateFunction
    evaluateArguments := by
      simpa [GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ProjectionHeaderClight.objectPointerType] using
        internalCall.evaluateArguments
    findFunction := internalCall.findFunction
    functionType := by
      simpa [ids,
        EmitC.ScalarClight.boolType,
        GeneratedMain.objectPointerType,
        ToClight.pointerType,
        InlineHeaderClight.boolType,
        InlineHeaderClight.objectPointerType,
        InlineHeaderClight.objectType,
        ProjectionHeaderClight.objectPointerType] using
        internalCall.functionType
    executeCallee := internalCall.executeCallee
  }
  have postReadiness :
      GeneratedMainResultPreservation.Readiness data
        (clightModel program runtime)
        functionEntryResources.allocationResources.locals
        (temps.set resultTemporary callEq.resultValue)
        finalMemory value := by
    simpa using
      readiness.preserveExistingBlocks
        functionEntryResources invariant preservation
  exact ⟨{
    finalMemory
    call := callEq
    resultValue_eq := by
      rfl
    preservation
    readiness := postReadiness
    invariant :=
      GeneratedMainResultPreservation.invariant_preserved
        invariant preservation
    representation :=
      Layout.result_preserved representation preservation
  }⟩

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Caller.GeneratedMain.Condition
