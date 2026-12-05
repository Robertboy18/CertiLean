/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Extern

/-!
# Resolved execution of generated-main runtime operations

This module turns one indexed reconstructed-header declaration into an exact
resolved Clight target. An operation-specific external-call relation then
supplies the two callee transitions shared by result and void calls.
-/

namespace LeanCodegen.EmitC.GeneratedMainRuntimeExecution

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
The generated-main runtime operations of the reconstructed header,
`GeneratedMainRuntimeHeaderClight.Operation`.
-/
abbrev Operation :=
  GeneratedMainRuntimeHeaderClight.Operation

/-- Complete-program resolution of one generated-main runtime operation. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {header : Program.HeaderBoundary}
    (operation : Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory boundary.identifier
      (operation.arguments context) (operation.result context)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction = operation.fundef context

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
    (operation : Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals boundary.identifier = none) :
    ResolvedTarget model locals temps memory context operation boundary := by
  let resolution :=
    certified.headerFunctionResolution globalLaws boundary.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (operation.fundef_type context)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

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
    (operation : Operation)
    (boundary :
      GeneratedMainRuntimeHeaderClight.HeaderBoundaryCertificate
        context header operation)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model adapter.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals boundary.identifier = none) :
    ResolvedTarget model locals temps memory context operation boundary := by
  let resolution :=
    adapter.headerFunctionResolution globalLaws boundary.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (operation.fundef_type context)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- One exact external execution of an indexed runtime operation. -/
structure ExternalExecution
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (operation : Operation)
    (arguments : List model.Value)
    (initialMemory : model.Memory) : Type where
  trace : model.Trace
  resultValue : model.Value
  finalMemory : model.Memory
  externalCall :
    model.externalCall (operation.external context) arguments
      initialMemory trace resultValue finalMemory

section ExternalSteps

variable {model : ClightSemantics.Model} {context : ToClight.Context} {operation : Operation}
  {arguments : List model.Value} {initialMemory : model.Memory}
  (execution : ExternalExecution model context operation arguments initialMemory)
  (functionEntry : ClightSemantics.FunctionEntry model) (result : Clight.Ident)
  (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
  (temps : ClightSemantics.TempEnvironment model)
  (continuation : ClightSemantics.Continuation model)

/-- Callee steps for a result-retaining indexed external call. -/
theorem ExternalExecution.resultSteps :
    ClightSemantics.Steps model functionEntry
      (.calling (operation.fundef context) arguments
        (.call (some result) caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals
        (temps.set result execution.resultValue)
        execution.finalMemory) := by
  rw [operation.fundef_eq_external context]
  clight_steps [execution.externalCall]

/-- Callee steps for a void indexed external call. -/
theorem ExternalExecution.voidSteps :
    ClightSemantics.Steps model functionEntry
      (.calling (operation.fundef context) arguments
        (.call none caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals temps
        execution.finalMemory) := by
  rw [operation.fundef_eq_external context]
  clight_steps [execution.externalCall]

end ExternalSteps

/--
Package a resolved indexed operation and exact external execution as the
generic result-call resource used by generated-main simulation.
-/
def resultResources
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {operation : Operation}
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
      continuation

/--
Package a resolved indexed operation and exact external execution as the
generic void-call resource used by generated-main simulation.
-/
def voidResources
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {operation : Operation}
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
          continuation

end LeanCodegen.EmitC.GeneratedMainRuntimeExecution
