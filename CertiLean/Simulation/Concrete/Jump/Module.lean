/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Steps

/-!
# Module callees whose bodies may declare join points

`JoinedModuleCallee` is a declaration of a module compiled to a callee whose body may declare
join points (`JoinedCallee`), with the `ClightCallRun` of its lowered function, from the arguments
of the non-void parameters (`nonvoidEntries`), for every terminating source run under every call
relation whose calls refine. `ModuleCallee.toJoined`
turns every `ModuleCallee` into one (`ClightCallRun.of_framedLocatedRecursive`), and
`bodiesRefine_of_joinedCallees` is the module theorem over them: if every declaration of the
module is a `JoinedModuleCallee`, the bodies of the module refine (`BodiesRefine`).
`JoinedModuleCallee.ofStepCheck` is the one of a callee whose body `JoinBodyReady.check` accepts
with the box and constructor `let` steps of `JoinLetStep.check` and the `let`s of an extra check
that have the framed simulation under every call relation whose calls refine
(`JoinedCallee.callRun_of_stepCheck`).

Claim level (1), for every program and module.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A declaration `declaration` of the module `P`, compiled to a callee of `functions` whose body
may declare join points: its `JoinedCallee` `callee`, whose declaration is `declaration` and
whose lowered function is the one `functions` maps `declaration.name` to, and, for every call
relation `R` contained in the closed calls of `P` whose calls refine, the `ClightCallRun` of
that function from the arguments of the non-void parameters (`nonvoidEntries`, those of its C
definition) for every terminating run of its body under `R` from a typed entry state.
-/
structure JoinedModuleCallee (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  callee : JoinedCallee program runtime
  declaration_eq : callee.declaration = declaration
  functionLookup : functions declaration.name = some callee.lowered.function
  callRun :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result) →
      CallsRefine program runtime projectionIds P functions R →
      ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
        (result : Runtime.Value),
        bindParams (Runtime.model { primitives with call := R })
            callee.declaration.params.toList arguments (Source.Model.enter state) =
          some entryState →
        SourceStateTyped callee.directContext entryState →
        Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds callee.lowered.function
          (GeneratedValueType · callee.declaration.type)
          (nonvoidEntries callee.declaration.params.toList arguments) state
          (Source.Model.leave state bodyState) result

/-- Every `ModuleCallee` is a `JoinedModuleCallee`: its generated callee forgets that it declares
no join point (`GeneratedCallee.toJoinedCallee`), and its call run is
`ClightCallRun.of_framedLocatedRecursive`. -/
def ModuleCallee.toJoined {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee : ModuleCallee program runtime projectionIds P primitives functions declaration) :
    JoinedModuleCallee program runtime projectionIds P primitives functions declaration where
  callee := moduleCallee.callee.toJoinedCallee
  declaration_eq := moduleCallee.declaration_eq
  functionLookup := moduleCallee.functionLookup
  callRun R closed refined arguments state entryState bodyState result bound typed execution := by
    obtain ⟨callee, rfl, _, recursive⟩ := moduleCallee
    exact ClightCallRun.of_framedLocatedRecursive callee
      (primitives := { primitives with call := R })
      (fun entryLocals rootAllocation reserved rootMemory =>
        recursive R closed refined entryLocals rootAllocation reserved rootMemory result
          bodyState)
      bound typed execution

/-- The body of a `JoinedModuleCallee` refines from the arguments of its C definition
(`BodyRefines`): its call run, from the entry state that binding typed arguments gives
(`SourceStateTyped.of_bindParams`). -/
theorem JoinedModuleCallee.bodyRefines
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee :
      JoinedModuleCallee program runtime projectionIds P primitives functions declaration) :
    BodyRefines program runtime projectionIds P primitives functions declaration := by
  intro R closed refined body value function mapped arguments state entryState result bodyState
    typed bound execution
  obtain ⟨callee, rfl, functionLookup, callRun⟩ := moduleCallee
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have entryTyped : SourceStateTyped callee.directContext entryState :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound
  exact callRun R closed refined arguments state entryState bodyState result
    ((Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans bound)
    entryTyped execution

/-- The function that `functions` maps a `JoinedModuleCallee` to has one C parameter per
non-void parameter of its declaration (`JoinedCallee.parameters_length`). -/
theorem JoinedModuleCallee.parameters_length
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (moduleCallee :
      JoinedModuleCallee program runtime projectionIds P primitives functions declaration)
    {function : Clight.Function} (mapped : functions declaration.name = some function) :
    (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      function.parameters.length := by
  obtain ⟨callee, rfl, functionLookup, _⟩ := moduleCallee
  cases Option.some.inj (functionLookup.symm.trans mapped)
  exact callee.parameters_length

/--
**The module theorem for callees whose bodies may declare join points.** If every declaration
of the module `P` is a `JoinedModuleCallee` of `functions`, the bodies of `P` refine
(`BodiesRefine`): `bodiesRefine_of_bodyRefines` at `JoinedModuleCallee.bodyRefines`. With
`ModuleCallee.toJoined` it covers the modules of `bodiesRefine_of_moduleCallees`.
-/
theorem bodiesRefine_of_joinedCallees
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (callees : ∀ d ∈ P, JoinedModuleCallee program runtime projectionIds P primitives functions d) :
    BodiesRefine program runtime projectionIds P primitives functions :=
  bodiesRefine_of_bodyRefines (fun d member => (callees d member).bodyRefines)
    fun d member _ mapped => (callees d member).parameters_length mapped

/--
The `JoinedModuleCallee` of a callee whose body `JoinBodyReady.check` accepts with the box and
constructor `let` steps of `JoinLetStep.check` and the `let`s of `extraCheck`, at a runtime that
includes the specialized-boxing layer and the constructor layer, where the `let`s of `extraCheck`
satisfy `extraStep` and, for every call relation `R` contained in the closed calls of `P` whose
calls refine, have the framed simulation at the primitives of `R` (`extraRecursive`): its call
run is `JoinedCallee.callRun_of_stepCheck` at the primitives of each call relation.
-/
def JoinedModuleCallee.ofStepCheck
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {declaration : Decl .impure}
    (callee : JoinedCallee program runtime)
    (declaration_eq : callee.declaration = declaration)
    (functionLookup : functions declaration.name = some callee.lowered.function)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {extraCheck : LetDecl .impure → Bool} {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraRecursive :
      ∀ R : Source.CallRel (Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        CallsRefine program runtime projectionIds P functions R →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (reserved : Block → Prop)
          (rootMemory : Memory.State) ⦃declaration : LetDecl .impure⦄, extraStep declaration →
          LetPreserves (fun _ => True) { primitives with call := R } declaration →
          ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
            ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
            ⦃clightTail : List Clight.Statement⦄,
            FramedLocatedRecursiveUnder (fun _ => True) program runtime
                { primitives with call := R } projectionIds callee.directContext callee.lowered
                .stop executionContinuation entryLocals rootAllocation reserved rootMemory
                callee.declaration.type env next clightTail
                (some ⟨callee.declaration.params.toList, callee.code⟩) →
              FramedLocatedRecursiveUnder (fun _ => True) program runtime
                { primitives with call := R } projectionIds callee.directContext callee.lowered
                .stop executionContinuation entryLocals rootAllocation reserved rootMemory
                callee.declaration.type env (.let declaration next) clightTail
                (some ⟨callee.declaration.params.toList, callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
        callee.code = true) :
    JoinedModuleCallee program runtime projectionIds P primitives functions declaration where
  callee := callee
  declaration_eq := declaration_eq
  functionLookup := functionLookup
  callRun R closed refined _ _ _ _ _ bound typed execution :=
    (nonvoidEntries_of_nonvoid nonvoid).symm ▸
    callee.callRun_of_stepCheck (primitives := { primitives with call := R }) sectionCertificate
      member notBoxed nonvoid
      argumentsEnvironment header literalHeader compatibility literalEnvironment literalRefinement
      boxIncludes constructorIncludes scalarBoxHeader setterHeader checkedProgramInput
      directContext_eq functionNames ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian
      extraSound (extraRecursive R closed refined) checked bound typed execution

end CertiLean.CompCert.V318.Concrete.Runtime
