/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Shared
public import CertiLean.Simulation.Concrete.Call.Callee

/-!
# Shared resolvers in the body check

All members of one recording have the same resolved functions, join declarations
and local variables. Use one resolver when evaluating the body check under each
member's current declaration.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- Replace the resolver of a checked callee by an equal one. Keep every
computational field accessible without evaluating the equality proof. -/
@[no_expose] noncomputable def resolveAs (callee : JoinedCallee program runtime)
    (context : Direct.Context) (same : callee.directContext = context) :
    JoinedCallee program runtime :=
  { callee with
      directContext := context
      placement := by subst context; exact callee.placement
      outerEmpty := by subst context; exact callee.outerEmpty
      context_eq := same.symm.trans callee.context_eq
      functionEmission := by subst context; exact callee.functionEmission
      parametersReady := same ▸ callee.parametersReady
      labelsUnique := same ▸ callee.labelsUnique
      cNamesReady := same ▸ callee.cNamesReady
      joinResolutionReady := same ▸ callee.joinResolutionReady
      jumpTypesReady := same ▸ callee.jumpTypesReady
      selfCallsReady := same ▸ callee.selfCallsReady
      partialApplicationsReady := same ▸ callee.partialApplicationsReady
      objectRepresentationsReady := same ▸ callee.objectRepresentationsReady
      returnTypesReady := same ▸ callee.returnTypesReady
      partialApplicationLocalsReady := same ▸ callee.partialApplicationLocalsReady
      globalsCovered := same ▸ callee.globalsCovered
      origins := by subst context; exact callee.origins
      parameters_eq := by subst context; exact callee.parameters_eq
      loweringIdentifiers := by subst context; exact callee.loweringIdentifiers
      localNamesInjective := same ▸ callee.localNamesInjective
      parameterTypes := same ▸ callee.parameterTypes }

/-- Transport only changes the expression used to reduce the callee. -/
private theorem resolveAs_eq (callee : JoinedCallee program runtime)
    (context : Direct.Context) (same : callee.directContext = context) :
    resolveAs callee context same = callee := by
  subst context
  rfl

/-- Test the callee with the resolver of any member of its recording.
The current function and parameters still come from the callee. This applies
to checks both at a fixed program and at every larger program. -/
theorem withResolver (input reference : Input) (same : input.recording = reference.recording)
    (callee : JoinedCallee program runtime) (isCurrent : callee.directContext = input.directContext)
    (test : JoinedCallee program runtime → Bool)
    (checked : test (resolveAs callee
      (FunctionContext.forDeclaration (reference.resolved.context reference.runtime)
        input.declaration) (isCurrent.trans (contextAt input reference same))) = true) :
    test callee = true := by
  rw [resolveAs_eq] at checked
  exact checked

end CertiLean.EndToEnd.Closing.Input
