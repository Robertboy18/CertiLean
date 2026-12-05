/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Call.Box
import LeanCodegen.Simulation.Names

/-!
# Executions of constructor calls

Clight executions of `lean_alloc_ctor` with its tag, object-count and scalar-size
arguments, and of both forms of the object-field update `lean_ctor_set`.
-/

/-!
## Arguments of generated object-field updates

The LCNF object-field instruction is emitted in two forms.

* A captured value executes one external `lean_ctor_set` call.
* An erased value executes the internal `lean_box(0)` body, installs its result
  in the fresh temporary chosen by checked lowering, and then executes the
  external `lean_ctor_set` call using that temporary.

This section gives the argument values each form passes to `lean_ctor_set` and
the trace list of the erased form. The Clight1 executions of both forms are in
`LeanCodegen/Simulation/Concrete/Ctor/Set.lean`.
-/

namespace LeanCodegen.EmitC.ObjectSetExecution

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.ObjectSet

/--
The generated field-index literal admits conversion to the pinned unsigned
setter parameter.
-/
def NatLiteralUnsignedCastAvailable
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop :=
  ∀ index memory,
    ∃ converted,
      model.cast
          (emittedNatLiteralValue model clightContext index)
          (emittedNatLiteralClightExpr clightContext index).typeOf
          RuntimeHeaderClight.uint32Type
          memory =
        some converted

/-- Converted values passed by the captured-value generated form. -/
inductive FVarCallArguments
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (objectValue valueValue : model.Value)
    (index : Nat)
    (memory : model.Memory) :
    List model.Value → Prop where
  | converted
      (convertedIndex : model.Value)
      (objectType : Clight.CType)
      (objectCast :
        model.cast objectValue objectType
            (RuntimeHeaderClight.objectPointerType clightContext)
            memory =
          some objectValue)
      (indexCast :
        model.cast
            (emittedNatLiteralValue model clightContext index)
            (emittedNatLiteralClightExpr clightContext index).typeOf
            RuntimeHeaderClight.uint32Type
            memory =
          some convertedIndex)
      (valueType : Clight.CType)
      (valueCast :
        model.cast valueValue valueType
            (RuntimeHeaderClight.objectPointerType clightContext)
            memory =
          some valueValue) :
      FVarCallArguments model clightContext objectValue valueValue index
        memory [objectValue, convertedIndex, valueValue]

/-- Converted argument of the generated internal boxing call. -/
abbrev BoxArgumentExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) : Type :=
  BoxExecution.ArgumentExecution model clightContext targetLocals
    targetTemps memory

/-- Converted values passed after the erased value has been boxed. -/
inductive ErasedCallArguments
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (objectValue boxResultValue : model.Value)
    (index : Nat)
    (memory : model.Memory) :
    List model.Value → Prop where
  | converted
      (convertedIndex : model.Value)
      (objectType : Clight.CType)
      (objectCast :
        model.cast objectValue objectType
            (RuntimeHeaderClight.objectPointerType clightContext)
            memory =
          some objectValue)
      (indexCast :
        model.cast
            (emittedNatLiteralValue model clightContext index)
            (emittedNatLiteralClightExpr clightContext index).typeOf
            RuntimeHeaderClight.uint32Type
            memory =
          some convertedIndex)
      (boxResultCast :
        model.cast boxResultValue
            (RuntimeHeaderClight.objectPointerType clightContext)
            (RuntimeHeaderClight.objectPointerType clightContext)
            memory =
          some boxResultValue) :
      ErasedCallArguments model clightContext objectValue boxResultValue
        index memory [objectValue, convertedIndex, boxResultValue]

/--
Evaluation of the setter arguments after the internal box call has
installed its result in the generated temporary.
-/
structure ErasedSetterArgumentExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (objectRead :
      GeneratedLocalRead (clightContext := clightContext) model
        loweringState targetLocals targetTemps memory)
    (index : Nat)
    (temporary : Clight.Ident)
    (boxResultValue : model.Value)
    (clightArguments : List Clight.Expr) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals
      (targetTemps.set temporary boxResultValue) memory
      clightArguments (setterClightParameters clightContext) values
  callArguments :
    ErasedCallArguments model clightContext objectRead.targetValue
      boxResultValue index memory values

/-- Trace list produced by the generated two-call statement. -/
def erasedStatementTraces
    {model : ClightSemantics.Model}
    (trace : model.Trace) : List model.Trace :=
  model.emptyTrace ::
    ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]) ++
    model.emptyTrace ::
      [model.emptyTrace, trace, model.emptyTrace]

end LeanCodegen.EmitC.ObjectSetExecution

/-!
## Execution of generated constructor allocation

This module discharges the target semantics of the first statement emitted
for a reference constructor:

* the exact tag, object-count, and scalar-byte expressions are evaluated and
  converted to the runtime-header parameter types;
* the assembled complete program resolves `lean_alloc_ctor` to the exact
  external declaration reconstructed from the pinned header; and
* the returned object pointer is assigned through the exact generated
  constructor local.

The scalar-size arithmetic and the external allocator remain explicit
model-specific semantic certificates. Everything around them is derived from
the checked lowering, complete-program lookup, and Clight small-step rules.
-/

namespace LeanCodegen.EmitC.ConstructorAllocationExecution

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
The exact checked scalar-byte expression evaluates and converts to the
unsigned allocation parameter.
-/
structure ScalarSizeArgumentExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (usize scalarBytes : Nat) : Type where
  rawValue : model.Value
  convertedValue : model.Value
  evaluates :
    ClightSemantics.EvalExpr model targetLocals targetTemps memory
      (ConstructorAllocation.clightScalarSizeExpression clightContext
        usize scalarBytes)
      rawValue
  cast :
    model.cast rawValue
        (ConstructorAllocation.clightScalarSizeExpression clightContext
          usize scalarBytes).typeOf
        InitializationHeaderClight.uint32Type memory =
      some convertedValue

/-- Converted values passed to `lean_alloc_ctor`. -/
structure ArgumentExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (info : CtorInfo) : Type where
  tagValue : model.Value
  sizeValue : model.Value
  scalarSize :
    ScalarSizeArgumentExecution model clightContext targetLocals
      targetTemps memory info.usize info.ssize
  tagCast :
    model.cast
        (emittedNatLiteralValue model clightContext info.cidx)
        (emittedNatLiteralClightExpr clightContext info.cidx).typeOf
        InitializationHeaderClight.uint32Type memory =
      some tagValue
  sizeCast :
    model.cast
        (emittedNatLiteralValue model clightContext info.size)
        (emittedNatLiteralClightExpr clightContext info.size).typeOf
        InitializationHeaderClight.uint32Type memory =
      some sizeValue
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      [emittedNatLiteralClightExpr clightContext info.cidx,
        emittedNatLiteralClightExpr clightContext info.size,
        ConstructorAllocation.clightScalarSizeExpression clightContext
          info.usize info.ssize]
      ConstructorAllocation.clightParameters
      [tagValue, sizeValue, scalarSize.convertedValue]

/--
The two literal casts and one exact scalar-size evaluation construct the full
allocation argument evaluation.
-/
theorem argumentsExecute
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {info : CtorInfo}
    (literalCasts :
      ObjectSetExecution.NatLiteralUnsignedCastAvailable
        model clightContext)
    (scalarSize :
      ScalarSizeArgumentExecution model clightContext targetLocals
        targetTemps memory info.usize info.ssize) :
    Nonempty
      (ArgumentExecution model clightContext targetLocals targetTemps
        memory info) := by
  obtain ⟨tagValue, tagCast⟩ :=
    literalCasts info.cidx memory
  obtain ⟨sizeValue, sizeCast⟩ :=
    literalCasts info.size memory
  exact ⟨{
    tagValue
    sizeValue
    scalarSize
    tagCast
    sizeCast
    evaluates :=
      .cons
        (evalEmittedNatLiteral model clightContext targetLocals
          targetTemps memory info.cidx)
        tagCast <|
      .cons
        (evalEmittedNatLiteral model clightContext targetLocals
          targetTemps memory info.size)
        sizeCast <|
      .cons scalarSize.evaluates scalarSize.cast <|
      .nil
  }⟩

/-- Complete-program resolution of the exact external constructor allocator. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory ids.allocCtor ConstructorAllocation.clightParameters
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      InitializationHeaderClight.allocCtorFundef clightContext

/-- Resolve `lean_alloc_ctor` in the assembled complete program. -/
def resolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals ids.allocCtor = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.allocCtorMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (InitializationHeaderClight.allocCtorFundef_type clightContext)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- Function-entry allocation supplies non-shadowing for `lean_alloc_ctor`. -/
def resolvedTarget_of_function_entry
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {ids : InitializationHeaderClight.Identifiers}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      ids.allocCtor ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedTarget model locals temps memory clightContext header :=
  resolvedTarget certified header globalLaws classification
    (allocation.localAbsent identifierAbsent)

/--
All target-side resources for the exact constructor-allocation call, before
the returned pointer is copied into the generated constructor local.
-/
structure CallExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    (info : CtorInfo)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory : model.Memory) : Type where
  target :
    ResolvedTarget model targetLocals targetTemps initialMemory
      clightContext header
  arguments :
    ArgumentExecution model clightContext targetLocals targetTemps
      initialMemory info
  trace : model.Trace
  resultValue : model.Value
  callMemory : model.Memory
  externalCall :
    model.externalCall (ConstructorAllocation.external clightContext)
      [arguments.tagValue, arguments.sizeValue,
        arguments.scalarSize.convertedValue]
      initialMemory trace resultValue callMemory

/--
All target-side resources for the exact allocation call and assignment into
the generated constructor local.
-/
structure CallAssignmentExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : InitializationHeaderClight.Identifiers}
    (header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext loweringState
        surfaceType name)
    (info : CtorInfo)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    ResolvedTarget model targetLocals targetTemps initialMemory
      clightContext header
  arguments :
    ArgumentExecution model clightContext targetLocals targetTemps
      initialMemory info
  trace : model.Trace
  resultValue : model.Value
  callMemory : model.Memory
  externalCall :
    model.externalCall (ConstructorAllocation.external clightContext)
      [arguments.tagValue, arguments.sizeValue,
        arguments.scalarSize.convertedValue]
      initialMemory trace resultValue callMemory
  block : model.Block
  convertedValue : model.Value
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (block, generatedLocal.binding.type)
  castResult :
    model.cast resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        generatedLocal.binding.type callMemory =
      some convertedValue
  assignResult :
    model.assign generatedLocal.binding.type callMemory block
      model.zeroOffset model.fullBitfield convertedValue finalMemory

namespace CallExecution

/-- Attach the exact generated-local assignment to an allocation call. -/
def withAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids}
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext loweringState
        surfaceType name}
    {info : CtorInfo}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (call :
      CallExecution header info targetLocals targetTemps initialMemory)
    (block : model.Block)
    (convertedValue : model.Value)
    (localLookup :
      targetLocals generatedLocal.binding.identifier =
        some (block, generatedLocal.binding.type))
    (castResult :
      model.cast call.resultValue
          (RuntimeHeaderClight.objectPointerType clightContext)
          generatedLocal.binding.type call.callMemory =
        some convertedValue)
    (assignResult :
      model.assign generatedLocal.binding.type call.callMemory block
        model.zeroOffset model.fullBitfield convertedValue finalMemory) :
    CallAssignmentExecution header generatedLocal info fresh targetLocals
      targetTemps initialMemory finalMemory where
  target := call.target
  arguments := call.arguments
  trace := call.trace
  resultValue := call.resultValue
  callMemory := call.callMemory
  externalCall := call.externalCall
  block := block
  convertedValue := convertedValue
  localLookup := localLookup
  castResult := castResult
  assignResult := assignResult

end CallExecution

/-- Execute the exact lowered allocation call and destination assignment. -/
theorem CallAssignmentExecution.steps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : InitializationHeaderClight.Identifiers}
    {header :
      ConstructorAllocation.HeaderBoundaryCertificate
        clightContext runtimeHeader ids}
    {loweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    {generatedLocal :
      GeneratedLocalBindingCertificate clightContext loweringState
        surfaceType name}
    {info : CtorInfo}
    {fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (execution :
      CallAssignmentExecution header generatedLocal info fresh targetLocals
        targetTemps initialMemory finalMemory)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (.sequence .skip
            (.call (some fresh.identifier)
              (ConstructorAllocation.functionExpression header)
              [emittedNatLiteralClightExpr clightContext info.cidx,
                emittedNatLiteralClightExpr clightContext info.size,
                ConstructorAllocation.clightScalarSizeExpression
                  clightContext info.usize info.ssize]))
          (.assign (ToClight.localExpr generatedLocal.binding)
            (.tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType clightContext))))
        continuation targetLocals targetTemps initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace, execution.trace, model.emptyTrace,
        model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.external (ConstructorAllocation.external clightContext)
            ConstructorAllocation.clightParameters
            (RuntimeHeaderClight.objectPointerType clightContext)
            Clight.defaultCallingConvention) := by
    rw [execution.target.target.findFunction,
      execution.target.calledFunction_eq,
      ConstructorAllocation.fundef_eq_external]
  have evaluateLeft :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        execution.callMemory
        (ToClight.localExpr generatedLocal.binding)
        execution.block model.zeroOffset model.fullBitfield := by
    simpa [ToClight.localExpr, generatedLocal.kind] using
      ClightSemantics.EvalLValue.local execution.localLookup
  have assign :
      model.assign
        (ToClight.localExpr generatedLocal.binding).typeOf
        execution.callMemory execution.block model.zeroOffset
        model.fullBitfield execution.convertedValue finalMemory := by
    simpa [ToClight.localExpr, generatedLocal.kind,
      Clight.Expr.typeOf] using execution.assignResult
  have castResult :
      model.cast execution.resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        (ToClight.localExpr generatedLocal.binding).typeOf
        execution.callMemory =
          some execution.convertedValue := by
    simpa [ToClight.localExpr, generatedLocal.kind,
      Clight.Expr.typeOf] using execution.castResult
  clight_steps [execution.target.target.classify,
    execution.target.target.evaluateFunction,
    execution.arguments.evaluates, findFunction, execution.externalCall,
    evaluateLeft, castResult, assign]

end LeanCodegen.EmitC.ConstructorAllocationExecution
