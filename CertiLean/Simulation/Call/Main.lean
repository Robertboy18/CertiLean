/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Extern

/-!
# Resolved execution of generated-main runtime operations

This module turns one indexed reconstructed-header declaration into an exact
resolved Clight target. `ExternalCallExecution` is one exact execution of an
external function; its `resultSteps` and `voidSteps` give the two callee
transitions of a result call and a void call for every fundef equal to that
external. The indexed operations' `ExternalExecution` is
`ExternalCallExecution` at the operation's external. `ResolvedFundefTarget` is a resolved
global call target with its called function; `ResolvedFundefTarget.ofProgramResolution` builds it
from program resolution for every function, and the resolved targets of the indexed operations
and of the reference-count calls are its instances.
-/

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

/--
One exact execution of the external function `external` on the argument values `arguments` from `initialMemory`:
the trace, the result value and the final memory of `model.externalCall`.
-/
structure ExternalCallExecution
    (model : ClightSemantics.Model)
    (external : Clight.ExternalFunction)
    (arguments : List model.Value)
    (initialMemory : model.Memory) : Type where
  trace : model.Trace
  resultValue : model.Value
  finalMemory : model.Memory
  externalCall :
    model.externalCall external arguments initialMemory trace resultValue
      finalMemory

section ExternalCallSteps

variable {model : ClightSemantics.Model} {external : Clight.ExternalFunction}
  {arguments : List model.Value} {initialMemory : model.Memory}
  (execution : ExternalCallExecution model external arguments initialMemory)
  {fundef : Clight.Fundef} {parameterTypes : List Clight.CType}
  {resultType : Clight.CType} {convention : Clight.CallingConvention}
  (functionEntry : ClightSemantics.FunctionEntry model) (result : Clight.Ident)
  (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
  (temps : ClightSemantics.TempEnvironment model)
  (continuation : ClightSemantics.Continuation model)

/--
For every fundef equal to `.external external ...`, a call that keeps its result in `result` runs the callee in two
steps to `caller` with `result` set to the execution's result value and the execution's final memory.
-/
theorem ExternalCallExecution.resultSteps
    (fundef_eq : fundef = .external external parameterTypes resultType convention) :
    ClightSemantics.Steps model functionEntry
      (.calling fundef arguments
        (.call (some result) caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set result execution.resultValue)
        execution.finalMemory) := by
  subst fundef_eq
  clight_steps [execution.externalCall]

/--
For every fundef equal to `.external external ...`, a call that drops its result runs the callee in two steps to
`caller` with unchanged temporaries and the execution's final memory.
-/
theorem ExternalCallExecution.voidSteps
    (fundef_eq : fundef = .external external parameterTypes resultType convention) :
    ClightSemantics.Steps model functionEntry
      (.calling fundef arguments
        (.call none caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals temps
        execution.finalMemory) := by
  subst fundef_eq
  clight_steps [execution.externalCall]

end ExternalCallSteps

/-- A global call target at `identifier` with the parameter types `argumentTypes`, the result type `resultType` and
the default calling convention, whose called function is `function`. -/
structure ResolvedFundefTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (function : Clight.Fundef) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory identifier argumentTypes resultType
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction = function

/-- Program resolution of `function` at `identifier`, the absence of a local named `identifier`, the function's type
and the structural classification laws resolve the call target, for every function. -/
def ResolvedFundefTarget.ofProgramResolution
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {function : Clight.Fundef}
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (resolution :
      LeanObjectTagClight.ProgramFundefResolution
        model memory identifier function)
    (localAbsent : locals identifier = none)
    (functionType :
      ClightSemantics.fundefType function =
        .function argumentTypes resultType Clight.defaultCallingConvention) :
    ResolvedFundefTarget model locals temps memory identifier argumentTypes
      resultType function where
  target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      resolution localAbsent functionType
      (classification.classifyFunctionType _ _ _)
  calledFunction_eq := rfl

end CertiLean.EmitC

namespace CertiLean.EmitC.GeneratedMainRuntimeExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Complete-program resolution of one generated-main runtime operation. -/
abbrev ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {header : Program.HeaderBoundary}
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation) : Type :=
  ResolvedFundefTarget model locals temps memory boundary.identifier
    (operation.arguments context) (operation.result context)
    (operation.fundef context)

/-- Resolve an indexed operation through the assembled complete program. -/
def resolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context header main)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals boundary.identifier = none) :
    ResolvedTarget model locals temps memory context operation boundary :=
  .ofProgramResolution classification
    (certified.headerFunctionResolution globalLaws boundary.member) localAbsent
    (operation.fundef_type context)

/--
Resolve an indexed operation through the actual adapted whole program used by
the process-entry execution theorem.
-/
noncomputable def resolvedTargetInAdapter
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
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (adapter : EntryAdapter.Certificate executable)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model adapter.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals boundary.identifier = none) :
    ResolvedTarget model locals temps memory context operation boundary :=
  .ofProgramResolution classification
    (adapter.headerFunctionResolution globalLaws boundary.member) localAbsent
    (operation.fundef_type context)

/-- One exact external execution of an indexed runtime operation. -/
abbrev ExternalExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (arguments : List model.Value)
    (initialMemory : model.Memory) : Type :=
  ExternalCallExecution model (operation.external context) arguments
    initialMemory

/--
Package a resolved indexed operation and exact external execution as the
generic result-call resource used by generated-main simulation.
-/
def resultResources
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {operation : GeneratedMainRuntimeHeaderClight.Operation}
    {boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (target :
      ResolvedTarget model locals temps initialMemory context operation
        boundary)
    (result : Clight.Ident)
    (arguments : List Clight.Expr)
    (argumentValues : List model.Value)
    (evaluateArguments :
      ClightSemantics.EvalExprList model locals temps initialMemory
        arguments (operation.arguments context) argumentValues)
    (execution :
      ExternalExecution model context operation argumentValues initialMemory) :
    GeneratedMainSimulation.ResolvedCallResultResources model functionEntry
      caller continuation locals temps initialMemory execution.finalMemory
      result
      (.variable boundary.identifier (operation.functionType context))
      arguments (operation.arguments context) (operation.result context)
      Clight.defaultCallingConvention where
  calledFunction := target.target.calledFunction
  functionValue := target.target.functionValue
  resultValue := execution.resultValue
  argumentValues := argumentValues
  calleeTraces := [execution.trace, model.emptyTrace]
  classify := target.target.classify
  evaluateFunction := target.target.evaluateFunction
  evaluateArguments := evaluateArguments
  findFunction := target.target.findFunction
  functionType := target.target.functionType
  executeCallee := by
    rw [target.calledFunction_eq]
    exact execution.resultSteps functionEntry result caller locals temps
      continuation (operation.fundef_eq_external context)

/--
Package a resolved indexed operation and exact external execution as the
generic void-call resource used by generated-main simulation.
-/
def voidResources
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {operation : GeneratedMainRuntimeHeaderClight.Operation}
    {boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (target :
      ResolvedTarget model locals temps initialMemory context operation
        boundary)
    (arguments : List Clight.Expr)
    (argumentValues : List model.Value)
    (evaluateArguments :
      ClightSemantics.EvalExprList model locals temps initialMemory
        arguments (operation.arguments context) argumentValues)
    (execution :
      ExternalExecution model context operation argumentValues initialMemory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      caller continuation locals temps initialMemory execution.finalMemory
      (.variable boundary.identifier (operation.functionType context))
      arguments (operation.arguments context) (operation.result context)
      Clight.defaultCallingConvention :=
  GeneratedMainSimulation.ResolvedVoidCallResources.ofGlobalTarget
    target.target argumentValues [execution.trace, model.emptyTrace]
      evaluateArguments <| by
        rw [target.calledFunction_eq]
        exact execution.voidSteps functionEntry caller locals temps
          continuation (operation.fundef_eq_external context)

end CertiLean.EmitC.GeneratedMainRuntimeExecution
