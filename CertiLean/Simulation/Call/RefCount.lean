/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Main
public import CertiLean.ToClight.Call.RefCount

/-!
# Executions of reference-count calls

Clight argument evaluation and resolution for the generated ownership decrements
and for `lean_del_object`, and resolution of the generated ownership increments.
`NamedVoidExternal` is the named `void` external behind a fundef, built by
`NamedVoidExternal.ofExternalFunction` for every fundef equal to an emitted external; the
selected external certificates of the decrements and increments are its instances.
-/

@[expose] public section

/-!
## Execution of generated direct-deletion arguments

This module connects exact direct-deletion lowering to Clight argument
evaluation and resolves `lean_del_object` in the complete generated program.
-/

namespace CertiLean.EmitC

open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- The external function behind `fundef`: `fundef` is this external with the parameter types `parameters`, the `void`
result and the default calling convention, and it is the external named `name`. -/
structure NamedVoidExternal
    (clightContext : ToClight.Context)
    (fundef : Clight.Fundef)
    (parameters : List Clight.CType)
    (name : String) : Type where
  external : Clight.ExternalFunction
  fundef_eq :
    fundef = .external external parameters .void Clight.defaultCallingConvention
  named :
    NamedExternal clightContext name external

/-- The `NamedVoidExternal` of a fundef that is `ToClight.externalFunction` of `name` at the `void` signature over
`parameters`, for every fundef, parameter list and name. -/
def NamedVoidExternal.ofExternalFunction
    {clightContext : ToClight.Context}
    {fundef : Clight.Fundef}
    {parameters : List Clight.CType}
    {name : String}
    (fundef_eq :
      fundef =
        .external
          (ToClight.externalFunction clightContext name
            (ToClight.externalSignature parameters .void Clight.defaultCallingConvention))
          parameters .void Clight.defaultCallingConvention) :
    NamedVoidExternal clightContext fundef parameters name where
  external :=
    ToClight.externalFunction clightContext name
      (ToClight.externalSignature parameters .void Clight.defaultCallingConvention)
  fundef_eq := fundef_eq
  named := ⟨_, rfl⟩

end CertiLean.EmitC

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
abbrev ArgumentExecution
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
    (clightArguments : List Clight.Expr) : Type :=
  ArgumentListExecution model targetLocals targetTemps memory clightArguments
    (clightParameters clightContext) (CallArguments model read.targetValue)

/-- For a captured object local whose source surface type is `lean_object *` and a direct-deletion lowering certificate,
the lowered `lean_del_object` arguments evaluate in Clight to the one value `read.targetValue`: an `ArgumentExecution`
exists. -/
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
      read.evaluation (read.toTargetRead.objectPointerCast objectType)
      (ClightSemantics.EvalExprList.nil
        (model := model) (locals := targetLocals)
        (temps := targetTemps) (memory := memory))

/-- Resolution of the `lean_del_object` call: a global call target at the header's identifier with the `lean_del_object`
parameter types and `void` result, whose called function is the external definition
`RuntimeHeaderClight.externalFundef clightContext (DeleteHeaderClight.spec clightContext)`. -/
abbrev ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type :=
  ResolvedFundefTarget model locals temps memory header.identifier
    (clightParameters clightContext) .void
    (RuntimeHeaderClight.externalFundef clightContext (DeleteHeaderClight.spec clightContext))

/-- Resolve the `lean_del_object` call in the certified program `certified.program`, given its global environment laws,
the function classification laws, and the absence of a local named by the header's identifier. -/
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
    ResolvedTarget model locals temps memory clightContext header :=
  .ofProgramResolution classification
    (certified.headerFunctionResolution globalLaws header.member) localAbsent
    (RuntimeHeaderClight.externalFundef_type clightContext (DeleteHeaderClight.spec clightContext))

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
abbrev SelectedExternalCertificate
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) : Type :=
  NamedVoidExternal clightContext (selectedFundef clightContext check objects)
    (clightParameters clightContext objects) (operation check objects)

/-- The `SelectedExternalCertificate` for any `check` and `objects`, built with `ToClight.externalFunction` from the
name `operation check objects`. -/
def selectedExternalCertificate
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) :
    SelectedExternalCertificate clightContext check objects :=
  .ofExternalFunction (selectedFundef_eq_external clightContext check objects)

/-- Resolution of the selected decrement call: a global call target at `selectedIdentifier header check objects` with
the selected parameter types and `void` result, whose called function is `selectedFundef clightContext check objects`.
-/
abbrev ResolvedDecrementTarget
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
    (objects : Option Nat) : Type :=
  ResolvedFundefTarget model locals temps memory
    (selectedIdentifier header check objects)
    (clightParameters clightContext objects) .void
    (selectedFundef clightContext check objects)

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
      check objects :=
  .ofProgramResolution classification
    (certified.headerFunctionResolution globalLaws (selectedFundef_mem header check objects))
    localAbsent (selectedFundef_type clightContext check objects)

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
      check objects :=
  .ofProgramResolution classification
    (adapter.headerFunctionResolution globalLaws (selectedFundef_mem header check objects))
    localAbsent (selectedFundef_type clightContext check objects)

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
abbrev ArgumentExecution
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
    (clightArguments : List Clight.Expr) : Type :=
  ArgumentListExecution model targetLocals targetTemps memory clightArguments
    (clightParameters clightContext objects)
    (CallArguments model clightContext read.targetValue memory objects)

/-- One exact external execution of the selected decrement operation. -/
abbrev ExternalExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (check : Bool)
    (objects : Option Nat)
    (argumentValues : List model.Value)
    (initialMemory : model.Memory) : Type :=
  ExternalCallExecution model
    (selectedExternalCertificate clightContext check objects).external
    argumentValues initialMemory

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
          (selectedExternalCertificate clightContext check objects).fundef_eq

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
abbrev SelectedExternalCertificate
    (clightContext : ToClight.Context)
    (count : Nat)
    (check : Bool) : Type :=
  NamedVoidExternal clightContext (selectedFundef clightContext count check)
    (clightParameters clightContext count) (operation count check)

/-- Construct the exact named external payload selected by one increment. -/
def selectedExternalCertificate
    (clightContext : ToClight.Context)
    (count : Nat)
    (check : Bool) :
    SelectedExternalCertificate clightContext count check :=
  .ofExternalFunction (selectedFundef_eq_external clightContext count check)

/--
A resolved direct-call target whose callee is the exact ownership declaration
retained from the reconstructed runtime header.
-/
abbrev ResolvedOwnershipTarget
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
    (check : Bool) : Type :=
  ResolvedFundefTarget model locals temps memory
    (selectedIdentifier header count check)
    (clightParameters clightContext count) .void
    (selectedFundef clightContext count check)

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
      count check :=
  .ofProgramResolution classification
    (certified.headerFunctionResolution globalLaws (selectedFundef_mem header count check))
    localAbsent (selectedFundef_type clightContext count check)

end CertiLean.EmitC.OwnershipIncrementExecution
