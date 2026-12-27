/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ShapedClosed
public import CertiLean.Simulation.Concrete.Jump.Nested
public import CertiLean.Simulation.Concrete.Jump.ShapedFramed

/-!
# The call of a callee whose body with join points has object `cases`

* `JoinedCallee.callRun_of_shapedCheckWith`: a callee with join points whose body
  `JoinBodyReady.checkWith` accepts at the heap-shape tests of `shapes`, with the call `let`s of
  `calls` and the `let` steps of `letCheck` and no leaf (join declarations, jumps, scalar `if`s,
  object `cases` on locals that `constructorShaped shapes` claims, scalar and small natural
  literal `let`s, the `let`s of `letCheck` and returns), at every runtime with the object-tag
  layer `ObjectTagLayer`, has the `ClightCallRun` of its lowered function from every source run
  entered in a state with `HeapInvariant shapes`, when at `calls = true` the calls of the
  primitives are shaped and the `let` steps have their framed simulation at every root. It is
  `JoinedCallee.returning_of_framedOn` at the framed simulation `JoinBodyReady.shapedFramed`, whose
  object `cases` step is `ObjectCasesPremised.of_objectTag` at the target locals of the entry,
  where no local shadows `lean_obj_tag` (`objectTagLocalAbsent`).
* `JoinedCallee.callRun_of_shapedCheck`: the same with no call `let` and no `let` step.
* `JoinedCallee.shapedCallRefines`: the same callee refines its body in the model of the closed
  calls of its declaration (`ShapedCallRefines`), from arguments with the parameter shapes of
  `shapes` (`HeapInvariant.bindParams_enter`).

Compiler IR → C refinement, for every program, runtime with that layer, primitive set, shape context and
body.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {functionDeclaration : Decl .impure} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {signature : ShapeSignature} {shapes : ShapeContext}

/--
**The call of a callee whose body with join points has object `cases` and checked `let` steps,
from every caller frame.**
Let `callee` be a callee whose declaration is a member of a certified function section at the
placement of the callee, with an unboxed entry and parameters of non-void types, under the program
environments of erased `let`s and scalar literals and the box and `lean_unsigned_to_nat` headers of
the program, at a runtime with the object-tag layer `layer`, with the emitted names of its function
(`functionNames`). When `JoinBodyReady.checkWith` accepts its body with the heap-shape tests of
`shapes` (join parameters without a claimed shape, `let`s that `letShapedWith` accepts with the
call `let`s of `calls`, object `cases` on `constructorShaped` locals), no leaf and the `let`
steps of `letCheck` (`checked`), when at `calls = true` the calls of `primitives` are shaped
(`callsShaped`), every `let` that `letCheck` accepts is a `letStep` (`letSound`) and every
`letStep` that keeps `HeapInvariant shapes` has the framed simulation at every root of the
callee from that of its continuation (`stepRecursive`), every run of the body from the binding
`entryState` of the parameters in the frame `Source.Model.enter state`, typed by the body's
context and with `HeapInvariant shapes` (`entryFact`), to `result` in `bodyState` gives the
`ClightCallRun` of `callee.lowered.function` from `state` to `Source.Model.leave state bodyState`.
Compiler IR → C refinement, for every program, runtime with the layer, primitive set, call and `let` checks,
shape context and body.
-/
theorem JoinedCallee.callRun_of_shapedCheckWith
    (callee : JoinedCallee program runtime)
    {calls : Bool} {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (callsShaped : calls = true → CallsShaped P signature primitives.call)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (HeapInvariant shapes) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (HeapInvariant shapes) program runtime primitives
            projectionIds callee.directContext callee.lowered .stop executionContinuation
            entryLocals rootAllocation reserved rootMemory callee.declaration.type env next
            clightTail (some ⟨callee.declaration.params.toList, callee.code⟩) →
          FramedLocatedRecursiveUnder (HeapInvariant shapes) program runtime primitives
            projectionIds callee.directContext callee.lowered .stop executionContinuation
            entryLocals rootAllocation reserved rootMemory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩))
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
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes calls declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) letCheck [] callee.code =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation reservedValid related casted
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  have keep : (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      callee.declaration.params.toList :=
    filter_nonvoid_of_nonvoid nonvoid
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, extension, frame, finalRelation,
      valueRelated, resultTyped⟩ :=
    callee.returning_of_framedOn (invariant := HeapInvariant shapes)
      (fun entryLocals allocated rootAllocation reserved rootMemory clightTail => keep.symm ▸
        (JoinBodyReady.shapedFramed (leaf := fun _ => False)
          (casesSimulated := ObjectCasesSimulated.of_premised (casesPremised := fun _ =>
            ObjectCasesPremised.of_objectTag slice identifier leanObjectType compatibility
              (functionNames.objectTagLocalAbsent allocated
                  (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids)
                identifier)))
          argumentsEnvironment header literalHeader
          (callee.jumpStructural sectionCertificate member notBoxed nonvoid) compatibility
          literalEnvironment literalRefinement boxing callsShaped
          (fun _ found => absurd found Bool.false_ne_true) letSound
          (fun _ impossible => impossible.elim)
          (stepRecursive entryLocals rootAllocation reserved rootMemory) checked
          (executionContinuation := .stop)
          (clightTail := clightTail) FramedJoinBodies.empty).recursiveOnAt_of_empty _ _)
      bound typed entryFact execution reserved allocation memory argumentValues relation
      reservedValid ((nonvoidEntries_of_nonvoid nonvoid).symm ▸ related) casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, valueRelated, resultTyped⟩

/--
**The call of a callee whose body with join points has object `cases`, from every caller frame.**
Let `callee` be a callee whose declaration is a member of a certified function section at the
placement of the callee, with an unboxed entry and parameters of non-void types, under the program
environments of erased `let`s and scalar literals and the box and `lean_unsigned_to_nat` headers of
the program, at a runtime with the object-tag layer `layer`, with the emitted names of its function
(`functionNames`). When `JoinBodyReady.checkWith` accepts its body with the heap-shape tests of
`shapes` (join parameters without a claimed shape, `let`s that `letShapedWith` accepts with no
call, object `cases` on `constructorShaped` locals), no leaf and no other `let` step (`checked`),
every run of the body from the binding `entryState` of the parameters in the frame
`Source.Model.enter state`, typed by the body's context and with `HeapInvariant shapes`
(`entryFact`), to `result` in `bodyState` gives the `ClightCallRun` of `callee.lowered.function`
from `state` to `Source.Model.leave state bodyState`. It is
`JoinedCallee.callRun_of_shapedCheckWith` with no call `let` and no `let` step. Compiler IR → C refinement,
for every program, runtime with the layer, primitive set, shape context and body.
-/
theorem JoinedCallee.callRun_of_shapedCheck
    (callee : JoinedCallee program runtime)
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
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes false declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) (fun _ => false) [] callee.code =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.callRun_of_shapedCheckWith (calls := false) (letCheck := fun _ => false)
    (letStep := fun _ => False) (fun impossible => absurd impossible Bool.false_ne_true)
    (fun _ found => absurd found Bool.false_ne_true) (fun _ _ _ _ _ impossible => impossible.elim)
    sectionCertificate member notBoxed nonvoid argumentsEnvironment header literalHeader
    compatibility literalEnvironment literalRefinement boxing layer functionNames checked bound
    typed entryFact execution

/--
**A callee whose body with join points has object `cases` refines in the model of its closed
calls (compiler IR → C refinement).** The callee of `JoinedCallee.callRun_of_shapedCheck`, with typed
arguments that have the parameter shapes of `shapes`, has
`ShapedCallRefines` of `callee.lowered.function` over `primitives`: `callRun_of_shapedCheck` at the
closed calls `primitives.closeCalls [callee.declaration]`, whose literal and boxing primitives are
those of `primitives`, from the entry state of `HeapInvariant.bindParams_enter`. For every program,
runtime with the object-tag layer, primitive set, shape context and body.
-/
theorem JoinedCallee.shapedCallRefines
    (callee : JoinedCallee program runtime)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes false declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false) (fun _ => false) [] callee.code =
        true)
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
    (boxing : Runtime.BoxingRefinement primitives)
    (layer : ObjectTagLayer program runtime)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function) :
    ShapedCallRefines program runtime projectionIds primitives shapes callee.lowered.function
      callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped bound execution =>
    ClightCallRun.of_heapBelowNext fun below =>
    callee.callRun_of_shapedCheck (primitives := primitives.closeCalls [callee.declaration])
      sectionCertificate member notBoxed nonvoid argumentsEnvironment header literalHeader
      compatibility literalEnvironment literalRefinement ⟨boxing.box, boxing.unbox⟩ layer
      functionNames checked bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      (HeapInvariant.bindParams_enter shaped below bound) execution

end CertiLean.CompCert.V318.Concrete.Runtime
