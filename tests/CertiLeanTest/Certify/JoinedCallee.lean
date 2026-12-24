/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Joined.Callee
import CertiLean.EndToEnd.Closing.Joined.Module
import CertiLean.EndToEnd.EntryCheck.Callees
import CertiLeanTest.Certify.JoinPoint

/-!
# The callee of a certified declaration with join points

`atLeastTwoNat` (`CertiLeanTest.Certify.JoinPoint`) is certified on the join route: certify
records its `JoinsReady` fact. It is not a modeled extern, so it is on the join route with steps
(`Closing.Input.JoinsReady.toJoinStepsReady`): it has the `JoinedCallee` of
`Closing.Input.JoinStepsReady.joinedCallee` at every checked program with its input, and the module
callee of `Closing.Input.JoinStepsReady.moduleCallee` at every runtime with the specialized-boxing
and constructor layers. As the one member of a module linked with no extern, its Clight function
refines its body with the calls of the module closed at the runtime of the closed theorems
(`Closing.moduleCallRefinesAt_of_joinedCallees`).
-/

namespace CertiLean.Tactic.JoinPointTests

open Lean Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- `atLeastTwoNat` is not a modeled extern. -/
theorem atLeastTwoNat_notExtern :
    atLeastTwoNat.certified.input.declaration.name ∉ Source.primNames := by
  decide

/-- The callee of `atLeastTwoNat`, whose body declares a join point. -/
noncomputable example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    CompCert.V318.Concrete.Runtime.JoinedCallee atLeastTwoNat.certified.input.program runtime :=
  (atLeastTwoNat.certified.ready.toJoinStepsReady atLeastTwoNat_notExtern).joinedCallee _ runtime

/-- The module callee of `atLeastTwoNat` at every runtime with the specialized-boxing and
constructor layers and every primitive set with the literal, boxing and little-endian facts. -/
noncomputable example {runtime : CompCert.V318.Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option CompCert.V318.Clight.Function}
    (functionLookup :
      functions atLeastTwoNat.certified.input.declaration.name =
        some atLeastTwoNat.certified.input.lowered.function)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes :
      CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Includes runtime
        atLeastTwoNat.certified.input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : EmitC.Correspondence.ScalarBoxingType,
        EmitC.Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          EmitC.LP64ClightContext.context atLeastTwoNat.certified.input.header type)
    (setterHeader :
      EmitC.Clight1.ObjectSet.HeaderBoundaryCertificate EmitC.LP64ClightContext.context
        atLeastTwoNat.certified.input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little) :
    CompCert.V318.Concrete.Runtime.JoinedModuleCallee atLeastTwoNat.certified.input.program runtime
      projectionIds P primitives functions atLeastTwoNat.certified.input.declaration :=
  (atLeastTwoNat.certified.ready.toJoinStepsReady atLeastTwoNat_notExtern).moduleCallee functionLookup
    literalRefinement boxIncludes constructorIncludes scalarBoxHeader setterHeader
    boxingRefinement littleEndian

/-- `atLeastTwoNat` alone is a module whose body refines, at every runtime with the
specialized-boxing and constructor layers and every primitive set with the literal, boxing and
little-endian facts. -/
example {runtime : CompCert.V318.Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : EmitC.ProjectionHeaderClight.Identifiers}
    {functions : Name → Option CompCert.V318.Clight.Function}
    (own :
      functions atLeastTwoNat.certified.input.declaration.name =
        some atLeastTwoNat.certified.input.function)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes :
      CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer.Includes runtime
        atLeastTwoNat.certified.input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : EmitC.Correspondence.ScalarBoxingType,
        EmitC.Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          EmitC.LP64ClightContext.context atLeastTwoNat.certified.input.header type)
    (setterHeader :
      EmitC.Clight1.ObjectSet.HeaderBoundaryCertificate EmitC.LP64ClightContext.context
        atLeastTwoNat.certified.input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little) :
    CompCert.V318.Concrete.Runtime.BodiesRefine atLeastTwoNat.certified.input.program runtime
      projectionIds [atLeastTwoNat.certified.input.declaration] primitives functions :=
  (atLeastTwoNat.certified.ready.toJoinStepsReady atLeastTwoNat_notExtern).bodiesRefine own
    literalRefinement boxIncludes constructorIncludes scalarBoxHeader setterHeader boxingRefinement
    littleEndian

/-- The kernel reduces the check of the join route with steps to `true` on the input of
`atLeastTwoNat`, as certify reduces the check of the join route. -/
example : atLeastTwoNat.certified.input.JoinStepsReady :=
  Closing.Input.of_joinStepsCheck_of_evaluation_eq rfl (by decide +kernel)

/-- The Clight function of `atLeastTwoNat`, whose body declares a join point, refines its body with
its calls closed at the runtime of the closed theorems (`CallRefines`): its input is not filtered
and has no inline closure, so its header is the LP64 header, which has the certificates of the
specialized boxing helpers and of `lean_ctor_set`. -/
theorem atLeastTwoNat_callRefines :
    CallRefines atLeastTwoNat.certified.input.program atLeastTwoNat.certified.input.function
      atLeastTwoNat.certified.input.declaration atLeastTwoNat.certified.input.code :=
  (atLeastTwoNat.certified.ready.toJoinStepsReady atLeastTwoNat_notExtern).callRefines_unfiltered
    rfl rfl

/-- `atLeastTwoNat` as the one member of a module linked with no extern: its Clight function
refines its body with the calls of the module closed (`ModuleCallRefinesAt`), at the runtime of
the closed theorems and every header with the certificates of the specialized boxing helpers and
of `lean_ctor_set`, by `Closing.moduleCallRefinesAt_of_joinedCallees` at its module callee. -/
example
    (scalarBoxHeader :
      ∀ type : EmitC.Correspondence.ScalarBoxingType,
        EmitC.Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          EmitC.LP64ClightContext.context atLeastTwoNat.certified.input.header type)
    (setterHeader :
      EmitC.Clight1.ObjectSet.HeaderBoundaryCertificate EmitC.LP64ClightContext.context
        atLeastTwoNat.certified.input.header) :
    ModuleCallRefinesAt atLeastTwoNat.certified.input.program
      (dispatcher atLeastTwoNat.certified.input.program) dispatcherIds
      ([atLeastTwoNat.certified.input].map Closing.Input.declaration)
      atLeastTwoNat.certified.input.function atLeastTwoNat.certified.input.declaration
      atLeastTwoNat.certified.input.code :=
  have ready := atLeastTwoNat.certified.ready.toJoinStepsReady atLeastTwoNat_notExtern
  have lookup := Closing.moduleLinkedFunctions_of_mem [] (by simp)
    (List.mem_singleton_self atLeastTwoNat.certified.input)
  Closing.moduleCallRefinesAt_of_joinedCallees [] (fun _ member => nomatch member) _ _
    (fun _ member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨ready.moduleCallee lookup (fun _ _ _ _ evaluation => evaluation)
        (dataRuntimeIncludes_dispatcher _).scalarBoxing
        (dataRuntimeIncludes_dispatcher _).constructor scalarBoxHeader setterHeader
        { box := fun _ _ _ _ _ evaluation => evaluation
          unbox := fun _ _ _ _ _ evaluation => evaluation } rfl⟩)
    (fun _ member => by
      rw [List.mem_singleton] at member
      subst member
      exact atLeastTwoNat_notExtern)
    (List.mem_singleton_self _) ready.toCalleeEntryReady.value lookup

end CertiLean.Tactic.JoinPointTests
