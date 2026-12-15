/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Call.Field

/-!
# Executions of field setters

Resolution of the scalar setters, `lean_ctor_set_tag` and `lean_ctor_set_usize` in the
complete generated program, and Clight argument evaluation for `lean_ctor_set_tag`.
-/

/-!
## Resolution of the generated scalar setters

The selected scalar setter declaration of the reconstructed runtime header,
resolved in the complete generated program (`resolvedTarget`,
`resolvedTarget_of_function_entry`).
-/

namespace CertiLean.EmitC.ScalarSetExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.ScalarSet

/--
A resolved direct-call target whose callee is the exact selected scalar setter
retained from the reconstructed runtime header.
-/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    {type : Correspondence.ScalarFieldType}
    (header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader type) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier (clightParameters clightContext type) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      ScalarSetHeaderClight.fundef clightContext type

/--
Complete-program assembly resolves the exact selected scalar setter at the
current memory, provided the caller has no local at its global atom.
-/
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
    {type : Correspondence.ScalarFieldType}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader type)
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
      (ScalarSetHeaderClight.fundef_type clightContext type)
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation discharges local non-shadowing from static absence
of the selected scalar setter atom in generated declarations.
-/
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
    {type : Correspondence.ScalarFieldType}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (header :
      ScalarSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader type)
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

end CertiLean.EmitC.ScalarSetExecution

/-!
## Execution of generated constructor-tag arguments

This module connects the exact syntax-and-lowering certificate for an LCNF
constructor-tag instruction to Clight's left-to-right call-argument semantics.
It also resolves the exact `lean_ctor_set_tag` declaration in the complete
generated program.

Final-IR readiness identifies the captured object's emitted pointer type, and
the read retains its canonical pointer representation. The generated natural
literal conversion to the pinned `uint8_t` type remains explicit.

The runtime state transition is specified separately.
-/

namespace CertiLean.EmitC.SetTagExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SetTag

/--
The generated natural literal admits the ordinary C conversion to the pinned
`uint8_t` formal type.
-/
def NatLiteralUInt8CastAvailable
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop :=
  ∀ tag memory,
    ∃ converted,
      model.cast
          (emittedNatLiteralValue model clightContext tag)
          (emittedNatLiteralClightExpr clightContext tag).typeOf
          RuntimeHeaderClight.uint8Type
          memory =
        some converted

/--
The exact converted values passed to `lean_ctor_set_tag`.
-/
inductive CallArguments
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (objectValue : model.Value)
    (tag : Nat)
    (memory : model.Memory) :
    List model.Value → Prop where
  | converted
      (convertedTag : model.Value)
      (tagCast :
        model.cast
            (emittedNatLiteralValue model clightContext tag)
            (emittedNatLiteralClightExpr clightContext tag).typeOf
            RuntimeHeaderClight.uint8Type
            memory =
          some convertedTag) :
      CallArguments model clightContext objectValue tag memory
        [objectValue, convertedTag]

/--
Clight evaluation of the generated constructor-tag argument list.
-/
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
    (tag : Nat)
    (clightArguments : List Clight.Expr) : Type where
  values : List model.Value
  evaluates :
    ClightSemantics.EvalExprList model targetLocals targetTemps memory
      clightArguments (clightParameters clightContext) values
  callArguments :
    CallArguments model clightContext read.targetValue tag memory values

/--
The exact lowered argument list evaluates to the exact runtime-call values.
-/
theorem argumentsExecute
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {compatibility :
      NatLiteralTargetCompatibility directContext clightContext}
    {header :
      SetTagHeaderClight.HeaderBoundaryCertificate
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
    (tag : Nat)
    (lowering :
      LoweringCertificate compatibility header read tag)
    (objectType :
      read.sourceSurfaceType = .leanObjectPointer)
    (uint8Casts :
      NatLiteralUInt8CastAvailable model clightContext) :
    Nonempty (ArgumentExecution read tag lowering.clightArguments) := by
  obtain ⟨convertedTag, tagCast⟩ := uint8Casts tag memory
  refine ⟨{
    values := [read.targetValue, convertedTag]
    evaluates := ?_
    callArguments := .converted convertedTag tagCast
  }⟩
  rw [lowering.clightArguments_eq]
  exact
    ClightSemantics.EvalExprList.cons
      read.evaluation (read.objectPointerCast objectType)
      (ClightSemantics.EvalExprList.cons
        (evalEmittedNatLiteral model clightContext
          targetLocals targetTemps memory tag)
        tagCast
        (ClightSemantics.EvalExprList.nil
          (model := model) (locals := targetLocals)
          (temps := targetTemps) (memory := memory)))

/--
A resolved direct-call target whose callee is the exact constructor-tag
declaration retained from the reconstructed runtime header.
-/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier (clightParameters clightContext) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext (SetTagHeaderClight.spec clightContext)

/--
Complete-program assembly resolves the exact constructor-tag declaration at
the current memory, provided the caller has no local at its global atom.
-/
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
      SetTagHeaderClight.HeaderBoundaryCertificate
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
        (SetTagHeaderClight.spec clightContext))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation discharges local non-shadowing from static absence
of the constructor-tag runtime atom in the generated function declarations.
-/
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
      SetTagHeaderClight.HeaderBoundaryCertificate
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

end CertiLean.EmitC.SetTagExecution

/-!
## Resolution of the generated `lean_ctor_set_usize`

The `lean_ctor_set_usize` declaration of the reconstructed runtime header,
resolved in the complete generated program (`resolvedTarget`,
`resolvedTarget_of_function_entry`).
-/

namespace CertiLean.EmitC.USizeSetExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.USizeSet

/--
A resolved direct-call target whose callee is the exact machine-word update
declaration retained from the reconstructed runtime header.
-/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      USizeSetHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier (clightParameters clightContext) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext (USizeSetHeaderClight.spec clightContext)

/--
Complete-program assembly resolves the exact machine-word update declaration
at the current memory, provided the caller has no local at its global atom.
-/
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
      USizeSetHeaderClight.HeaderBoundaryCertificate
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
        (USizeSetHeaderClight.spec clightContext))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Function-entry allocation discharges local non-shadowing from static absence
of the machine-word update runtime atom in generated declarations.
-/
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
      USizeSetHeaderClight.HeaderBoundaryCertificate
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

end CertiLean.EmitC.USizeSetExecution
