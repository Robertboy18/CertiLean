/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Call.Ctor

/-!
# Resolution of the closure helpers

Complete-program resolution of the runtime helpers called by closure application
(`lean_apply_N` and `lean_apply_m`) and by partial application (`lean_alloc_closure`
and `lean_closure_set`): each resolved target is a global call target of the assembled
program whose called function is the exact external of the pinned header.
-/

/-!
## Closure application helpers

The resolved `lean_apply_N` and `lean_apply_m` targets.
-/

namespace CertiLean.EmitC.ClosureApplicationExecution

open Lean
open CertiLean.CompCert.V318

/--
Complete-program resolution of one selected fixed-arity closure application.
-/
structure FixedResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (arity : ClosureApplicationHeaderClight.FixedArity)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate
        context runtimeHeader arity) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier
      (List.replicate (arity.value + 1)
        (RuntimeHeaderClight.objectPointerType context))
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context
        (ClosureApplicationHeaderClight.fixedSpec context arity)

/-- Resolve a selected fixed helper from the complete generated program. -/
def fixedResolvedTarget
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (arity : ClosureApplicationHeaderClight.FixedArity)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate
        context runtimeHeader arity)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.identifier = none) :
    FixedResolvedTarget model locals temps memory context arity header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.member
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (RuntimeHeaderClight.externalFundef_type context
        (ClosureApplicationHeaderClight.fixedSpec context arity))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/--
Resolve a selected fixed helper using the caller's successful local
allocation and generated-name separation.
-/
def fixedResolvedTarget_of_function_entry
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (arity : ClosureApplicationHeaderClight.FixedArity)
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate
        context runtimeHeader arity)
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
    FixedResolvedTarget model locals temps memory context arity header :=
  fixedResolvedTarget certified arity header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

/--
Complete-program resolution of the array-taking closure application.
-/
structure ManyResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (context : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      ClosureApplicationHeaderClight.ManyHeaderBoundaryCertificate
        context runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.identifier
      [RuntimeHeaderClight.objectPointerType context,
        RuntimeHeaderClight.uint32Type,
        .pointer (RuntimeHeaderClight.objectPointerType context)
          Clight.noAttr]
      (RuntimeHeaderClight.objectPointerType context)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef context
        (ClosureApplicationHeaderClight.manySpec context)

end CertiLean.EmitC.ClosureApplicationExecution

/-!
## Closure allocation helper

The resolved `lean_alloc_closure` target.
-/

namespace CertiLean.EmitC.PartialApplicationAllocationExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- Complete-program resolution of the exact closure allocator. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.allocationIdentifier
      PartialApplication.allocationClightParameters
      (RuntimeHeaderClight.objectPointerType clightContext)
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext
        (PartialApplicationHeaderClight.allocationSpec clightContext)

/-- Resolve `lean_alloc_closure` in the assembled complete program. -/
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
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.allocationIdentifier = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.allocationMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (RuntimeHeaderClight.externalFundef_type clightContext
        (PartialApplicationHeaderClight.allocationSpec clightContext))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- Function-entry allocation supplies non-shadowing for the allocator. -/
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
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.allocationIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedTarget model locals temps memory clightContext header :=
  resolvedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.PartialApplicationAllocationExecution

/-!
## Closure setter helper

The resolved `lean_closure_set` target.
-/

namespace CertiLean.EmitC.PartialApplicationSetterExecution

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Complete-program resolution of the exact external closure setter. -/
structure ResolvedTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (clightContext : ToClight.Context)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader) : Type where
  target :
    GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps
      memory header.setterIdentifier
      (RuntimeHeaderClight.objectSetParameters clightContext) .void
      Clight.defaultCallingConvention
  calledFunction_eq :
    target.calledFunction =
      RuntimeHeaderClight.externalFundef clightContext
        (PartialApplicationHeaderClight.setterSpec clightContext)

/-- Resolve `lean_closure_set` in the assembled complete program. -/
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
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (localAbsent : locals header.setterIdentifier = none) :
    ResolvedTarget model locals temps memory clightContext header := by
  let resolution :=
    certified.headerFunctionResolution globalLaws header.setterMember
  let target :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps) resolution localAbsent
      (RuntimeHeaderClight.externalFundef_type clightContext
        (PartialApplicationHeaderClight.setterSpec clightContext))
      (classification.classifyFunctionType _ _ _)
  exact {
    target
    calledFunction_eq := rfl
  }

/-- Function-entry allocation supplies non-shadowing for the setter. -/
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
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certified.program memory)
    (classification :
      GeneratedMainSimulation.CompCertV318FunctionClassificationLaws model)
    (allocation :
      ClightSemantics.FunctionEntry1LocalAllocation model function locals)
    (identifierAbsent :
      header.setterIdentifier ∉
        (function.parameters ++ function.variables).map Prod.fst) :
    ResolvedTarget model locals temps memory clightContext header :=
  resolvedTarget certified header globalLaws classification
    (allocation.elim (·.localAbsent identifierAbsent))

end CertiLean.EmitC.PartialApplicationSetterExecution
