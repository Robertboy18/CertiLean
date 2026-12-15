/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Call.RefCount

/-!
# Executions of reference-count calls

Clight argument evaluation and resolution for the generated ownership decrements
and for `lean_del_object`, and resolution of the generated ownership increments.
-/

/-!
## Execution of generated direct-deletion arguments

This module connects exact direct-deletion lowering to Clight argument
evaluation and resolves `lean_del_object` in the complete generated program.
-/

namespace CertiLean.EmitC.DeleteExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Delete

/-- The Clight argument values of a `lean_del_object` call: exactly the object value. -/
inductive CallArguments
    (model : ClightSemantics.Model)
    (objectValue : model.Value) :
    List model.Value → Prop where
  | converted :
      CallArguments model objectValue [objectValue]

/-- Clight evaluation of the lowered arguments of a direct deletion: the values they evaluate to at the
`lean_del_object` parameter types, which form the `CallArguments` of the value read from the captured object local. -/
structure ArgumentExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (clightArguments : List Clight.Expr) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      clightArguments (clightParameters clightContext) values
  callArguments :
    CallArguments model read.targetValue values

theorem argumentsExecute
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (lowering :
      LoweringCertificate header read)
    (objectType :
      read.sourceSurfaceType = .leanObjectPointer) :
    Nonempty (ArgumentExecution read lowering.clightArguments) := by
  refine ⟨{
    values := [read.targetValue]
    evaluates := ?_
    callArguments := .converted
  }⟩
  rw [lowering.clightArguments_eq]
  exact
    ClightSemantics.EvalExprList.cons
      read.evaluation (read.objectPointerCast objectType)
      (ClightSemantics.EvalExprList.nil
        (model := model) (locals := targetLocals)
        (temps := targetTemps) (memory := memory))

/-- Resolution of the `lean_del_object` call: a global call target at the header's identifier with the `lean_del_object`
parameter types and `void` result, whose called function is the external definition
`RuntimeHeaderClight.externalFundef clightContext (DeleteHeaderClight.spec clightContext)`. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier (clightParameters clightContext) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext (DeleteHeaderClight.spec clightContext)

def resolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.identifier = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (RuntimeHeaderClight.externalFundef_type clightContext
        (DeleteHeaderClight.spec clightContext))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

def resolvedTarget_of_function_entry
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.identifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedTarget model locals temps memory clightContext header :=
  resolvedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.DeleteExecution

/-!
## Execution of generated ownership-decrement arguments

This module connects exact decrement lowering to Clight call-argument
evaluation and complete-program global resolution. The captured source local
retains its canonical `lean_object *` representation. A generated known-layout
literal conversion to the pinned C `unsigned` type remains explicit.
-/

namespace CertiLean.EmitC.OwnershipDecrementExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.OwnershipDecrement

/-- The external function behind the selected decrement: `selectedFundef clightContext check objects` is this external
with the selected parameter types and `void` result, and it is the named external of `operation check objects`. -/
structure SelectedExternalCertificate
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) : Type where
  external : Clight.ExternalFunction
  fundef_eq :
    selectedFundef clightContext check objects =
      .external external (clightParameters clightContext objects) .void
        Clight.defaultCallingConvention
  named :
    NamedExternal clightContext (operation check objects) external

/-- The `SelectedExternalCertificate` for any `check` and `objects`, built with `ToClight.externalFunction` from the
name `operation check objects`. -/
def selectedExternalCertificate
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) :
    SelectedExternalCertificate clightContext check objects := by
  let signature :=
    ToClight.externalSignature (clightParameters clightContext objects)
      .void Clight.defaultCallingConvention
  let external :=
    ToClight.externalFunction clightContext (operation check objects)
      signature
  exact {
    external
    fundef_eq := by
      simpa [external, signature] using
        selectedFundef_eq_external clightContext check objects
    named := ⟨signature, rfl⟩
  }

/-- Resolution of the selected decrement call: a global call target at `selectedIdentifier header check objects` with
the selected parameter types and `void` result, whose called function is `selectedFundef clightContext check objects`.
-/
structure ResolvedDecrementTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (check : Bool)
    (objects : Option Nat) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory (selectedIdentifier header check objects)
      (clightParameters clightContext objects) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      selectedFundef clightContext check objects

/-- Resolve the selected decrement in the certified program `certified.program`, given its global environment laws, the
function classification laws, and the absence of a local named by the selected identifier. -/
def resolvedDecrementTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (check : Bool)
    (objects : Option Nat)
    (localAbsent :
      locals (selectedIdentifier header check objects) = none) :
    ResolvedDecrementTarget model locals temps memory clightContext header
      check objects := by
  let resolution :=
    certified.headerFunctionResolution globalLaws
      (selectedFundef_mem header check objects)
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (selectedFundef_type clightContext check objects)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Resolve a selected decrement through the actual adapted whole program used by
the process-entry theorem.
-/
noncomputable def resolvedDecrementTargetInAdapter
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime clightContext runtimeHeader main}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (adapter : EntryAdapter.Certificate executable)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model adapter.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (check : Bool)
    (objects : Option Nat)
    (localAbsent :
      locals (selectedIdentifier header check objects) = none) :
    ResolvedDecrementTarget model locals temps memory clightContext header
      check objects := by
  let resolution :=
    adapter.headerFunctionResolution globalLaws
      (selectedFundef_mem header check objects)
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (selectedFundef_type clightContext check objects)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- The Clight argument values of a selected decrement call: the object value alone when `objects` is `none`, or the
object value followed by the object count literal cast to `uint32` for a known layout. -/
inductive CallArguments
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (objectValue : model.Value)
    (memory : model.Memory) :
    Option Nat → List model.Value → Prop where
  | single :
      CallArguments model clightContext objectValue memory none
        [objectValue]
  | knownLayout
      (objectCount : Nat)
      (converted : model.Value)
      (literalCast :
        model.cast
            (emittedNatLiteralValue model clightContext objectCount)
            (emittedNatLiteralClightExpr
              clightContext objectCount).typeOf
            RuntimeHeaderClight.uint32Type memory =
          some converted) :
      CallArguments model clightContext objectValue memory
        (some objectCount) [objectValue, converted]

/-- Clight evaluation of the lowered arguments of an ownership decrement: the values they evaluate to at the selected
parameter types, which form the `CallArguments` of the value read from the captured object local. -/
structure ArgumentExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (objects : Option Nat)
    (clightArguments : List Clight.Expr) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      clightArguments (clightParameters clightContext objects) values
  callArguments :
    CallArguments model clightContext read.targetValue memory
      objects values

/-- One exact external execution of the selected decrement operation. -/
structure ExternalExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat)
    (argumentValues : List model.Value)
    (initialMemory : model.Memory) : Type where
  trace : model.Trace
  resultValue : model.Value
  finalMemory : model.Memory
  externalCall :
    model.externalCall
      (selectedExternalCertificate clightContext check objects).external
      argumentValues initialMemory trace resultValue finalMemory

/-- Callee and return transitions for a selected decrement. -/
theorem ExternalExecution.voidSteps
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {check : Bool}
    {objects : Option Nat}
    {argumentValues : List model.Value}
    {initialMemory : model.Memory}
    (execution :
      ExternalExecution model clightContext check objects argumentValues
        initialMemory)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (selectedFundef clightContext check objects) argumentValues
        (.call none caller locals temps continuation)
        initialMemory)
      [execution.trace, model.emptyTrace]
      (.executing caller .skip continuation locals temps
        execution.finalMemory) := by
  rw [(selectedExternalCertificate clightContext check objects).fundef_eq]
  clight_steps [execution.externalCall]

/--
Package exact argument evaluation, whole-program target resolution, and one
selected decrement execution as the generic generated-call resource.
-/
def voidResources
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader}
    {check : Bool}
    {objects : Option Nat}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory : model.Memory}
    (target :
      ResolvedDecrementTarget model locals temps initialMemory clightContext
        header check objects)
    (arguments : List Clight.Expr)
    (argumentValues : List model.Value)
    (evaluateArguments :
      ClightSemantics.EvalExprList model locals temps initialMemory arguments
        (clightParameters clightContext objects) argumentValues)
    (execution :
      ExternalExecution model clightContext check objects argumentValues
        initialMemory) :
    GeneratedMainSimulation.ResolvedVoidCallResources model functionEntry
      caller continuation locals temps initialMemory execution.finalMemory
      (.variable (selectedIdentifier header check objects)
        (.function (clightParameters clightContext objects) .void
          Clight.defaultCallingConvention))
      arguments (clightParameters clightContext objects) .void
      Clight.defaultCallingConvention :=
  GeneratedMainSimulation.ResolvedVoidCallResources.ofGlobalTarget
    target.target argumentValues [execution.trace, model.emptyTrace]
      evaluateArguments <| by
        rw [target.calledFunction_eq]
        exact execution.voidSteps functionEntry caller locals temps
          continuation

end CertiLean.EmitC.OwnershipDecrementExecution

/-!
## Resolution of the generated ownership increment

The runtime certificate selected for an LCNF ownership increment, its
resolution in the complete generated program, and the object-pointer type of
its captured argument.
-/

namespace CertiLean.EmitC.OwnershipIncrementExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.OwnershipIncrement

/--
The selected ownership declaration exposes its exact external payload and
runtime name.
-/
structure SelectedExternalCertificate
    (clightContext : ToClight.Context)
    (count : Nat)
    (check : Bool) : Type where
  external : Clight.ExternalFunction
  fundef_eq :
    selectedFundef clightContext count check =
      .external external (clightParameters clightContext count) .void
        Clight.defaultCallingConvention
  named :
    NamedExternal clightContext (operation count check) external

/-- Construct the exact named external payload selected by one increment. -/
def selectedExternalCertificate
    (clightContext : ToClight.Context)
    (count : Nat)
    (check : Bool) :
    SelectedExternalCertificate clightContext count check := by
  let signature :=
    ToClight.externalSignature (clightParameters clightContext count)
      .void Clight.defaultCallingConvention
  let external :=
    ToClight.externalFunction clightContext (operation count check)
      signature
  exact {
    external
    fundef_eq := by
      simpa [external, signature] using
        selectedFundef_eq_external clightContext count check
    named := ⟨signature, rfl⟩
  }

/--
A resolved direct-call target whose callee is the exact ownership declaration
retained from the reconstructed runtime header.
-/
structure ResolvedOwnershipTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (count : Nat)
    (check : Bool) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory (selectedIdentifier header count check)
      (clightParameters clightContext count) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction = selectedFundef clightContext count check

/--
Complete-program assembly resolves the exact selected ownership declaration
at any current memory, provided the caller has no local at the global atom.
-/
def resolvedOwnershipTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (count : Nat)
    (check : Bool)
    (localAbsent :
      locals (selectedIdentifier header count check) = none) :
    ResolvedOwnershipTarget model locals temps memory clightContext header
      count check := by
  let resolution :=
    certified.headerFunctionResolution globalLaws
      (selectedFundef_mem header count check)
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (selectedFundef_type clightContext count check)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation discharges local non-shadowing from the static
absence of the selected runtime atom in the generated function declarations.
-/
def resolvedOwnershipTarget_of_function_entry
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (count : Nat)
    (check : Bool)
    (identifierAbsent :
      selectedIdentifier header count check ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedOwnershipTarget model locals temps memory clightContext header
      count check :=
  resolvedOwnershipTarget certified header globalLaws classification
    count check (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.OwnershipIncrementExecution
