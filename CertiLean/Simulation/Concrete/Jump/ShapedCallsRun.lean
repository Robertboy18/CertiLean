/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.FreeRun
public import CertiLean.Simulation.Concrete.Jump.Calls
public import CertiLean.Simulation.Concrete.Jump.Data
public import CertiLean.Simulation.Concrete.Jump.ShapedRun
public import CertiLean.Source.Ownership.Enter

/-!
# The call of a callee with join points, object `cases`, call, projection and unbox `let`s

* `JoinedCallee.callRun_of_shapedStepsCheck`: a callee with join points whose body
  `JoinBodyReady.checkWith` accepts at the heap-shape tests of `shapes` with a `let` check
  `letCheck` and no leaf, where every `let` that `letCheck` accepts is a call `let` (`JoinCallStep`:
  a full application of a function other than the current one that the call table accepts,
  ordinary or extern) or a projection or unbox `let` (`JoinDataStep`), at every runtime with the
  object-tag layer `ObjectTagLayer`, has the `ClightCallRun` of its lowered function from every
  source run at the primitives with the calls `R`, entered in a state with `HeapInvariant shapes`,
  for every call relation `R` contained in the closed calls of `P` (`closed`) whose typed calls
  refine (`refined`) and that is shaped (`callsShaped`). It is
  `JoinedCallee.callRun_of_shapedCheckWith` at `calls = true` with the step simulations
  `JoinCallStep.stepRecursive` and `JoinDataStep.stepRecursive`.
* `JoinedCallee.shapedStepsRefines`: such a callee in the module of its own declaration, whose
  body applies no function of its own name (`letsAll`), has `ShapedCallRefines` over every
  primitive set whose calls are shaped, when the closed calls of the declaration refine over the
  function map of the call table: its runs in the model of the closed calls are runs under those
  calls restricted to the other names (`exec_restrict`), which are primitive calls
  (`Source.closedCall_cases`).
* `LetsHold.imp`: `LetsHold` of a predicate gives `LetsHold` of every weaker predicate.

Compiler IR → C refinement, for every program, runtime with that layer, primitive set, call relation, `let`
check, shape context and body.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean.Compiler.LCNF

variable {P Q : LetDecl .impure → Prop}

mutual
/-- `LetsHold P` gives `LetsHold Q` of the same code when `P` implies `Q` at every `let`. -/
theorem LetsHold.imp (implies : ∀ declaration, P declaration → Q declaration) :
    ∀ code : Code .impure, LetsHold P code → LetsHold Q code
  | .let declaration k, held => ⟨implies declaration held.1, LetsHold.imp implies k held.2⟩
  | .fun .., _ => trivial
  | .jp (.mk _ _ _ _ body) k, held =>
      ⟨LetsHold.imp implies body held.1, LetsHold.imp implies k held.2⟩
  | .jmp .., _ => trivial
  | .cases ⟨_, _, _, alternatives⟩, held => AltsLetsHold.imp implies alternatives held
  | .return _, _ => trivial
  | .unreach _, _ => trivial
  | .oset _ _ _ k _, held => LetsHold.imp implies k held
  | .uset _ _ _ k _, held => LetsHold.imp implies k held
  | .sset _ _ _ _ _ k _, held => LetsHold.imp implies k held
  | .setTag _ _ k _, held => LetsHold.imp implies k held
  | .inc _ _ _ _ k _, held => LetsHold.imp implies k held
  | .dec _ _ _ _ _ k _, held => LetsHold.imp implies k held
  | .del _ k _, held => LetsHold.imp implies k held
  termination_by structural code _ => code
/-- `LetsHold.imp` for the alternatives of an array. -/
theorem AltsLetsHold.imp (implies : ∀ declaration, P declaration → Q declaration) :
    ∀ alternatives : Array (Alt .impure), AltsLetsHold P alternatives →
      AltsLetsHold Q alternatives
  | ⟨alternatives⟩, held => AltListLetsHold.imp implies alternatives held
  termination_by structural alternatives _ => alternatives
/-- `LetsHold.imp` for the alternatives of a list. -/
theorem AltListLetsHold.imp (implies : ∀ declaration, P declaration → Q declaration) :
    ∀ alternatives : List (Alt .impure), AltListLetsHold P alternatives →
      AltListLetsHold Q alternatives
  | [], _ => trivial
  | alternative :: alternatives, held =>
      ⟨AltLetsHold.imp implies alternative held.1,
        AltListLetsHold.imp implies alternatives held.2⟩
  termination_by structural alternatives _ => alternatives
/-- `LetsHold.imp` for an alternative. -/
theorem AltLetsHold.imp (implies : ∀ declaration, P declaration → Q declaration) :
    ∀ alternative : Alt .impure, AltLetsHold P alternative → AltLetsHold Q alternative
  | .alt _ _ k _, held => LetsHold.imp implies k held
  | .ctorAlt _ k _, held => LetsHold.imp implies k held
  | .default k, held => LetsHold.imp implies k held
  termination_by structural alternative _ => alternative
end

end CertiLean.Source.Ownership.Invariant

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
  {functions : Name → Option Clight.Function}

/--
**The call of a callee whose body with join points has object `cases`, call `let`s and projection
and unbox `let`s, from every caller frame.** Let `callee` be a callee whose declaration is a member
of a certified function section at the placement of the callee, with an unboxed entry and parameters
of non-void types, under the program environments of erased `let`s and scalar literals and the box
and `lean_unsigned_to_nat` headers of the program, at a runtime with the object-tag layer `layer`,
with the emitted names of its function (`functionNames`). Let `R` be a call relation contained in
the closed calls of `P` (`closed`) whose typed calls refine (`refined`) and are shaped
(`callsShaped`). When `JoinBodyReady.checkWith` accepts its body with the heap-shape tests of
`shapes` (join parameters without a claimed shape, `let`s that `letShapedWith` accepts with calls,
object `cases` on `constructorShaped` locals), no leaf and the `let` check `letCheck` (`checked`),
and every `let` that `letCheck` accepts is a call `let` of `P` over the function map `functions`
(`JoinCallStep`) or a projection or unbox `let` at the projection identifiers `projectionIds`
(`JoinDataStep`) (`letSound`), every run of the body at the primitives with the calls `R` from the
binding `entryState` of the parameters in the frame `Source.Model.enter state`, typed by the body's
context and with `HeapInvariant shapes` (`entryFact`), to `result` in `bodyState` gives the
`ClightCallRun` of `callee.lowered.function` from `state` to `Source.Model.leave state bodyState`.
It is `JoinedCallee.callRun_of_shapedCheckWith` at `calls = true` with the step simulations
`JoinCallStep.stepRecursive` and `JoinDataStep.stepRecursive`. Compiler IR → C refinement, for every program,
runtime with the layer, primitive set, call relation, `let` check, shape context and body.
-/
theorem JoinedCallee.callRun_of_shapedStepsCheck
    (callee : JoinedCallee program runtime)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (callsShaped : CallsShaped P signature R)
    {letCheck : LetDecl .impure → Bool}
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep program primitives callee.directContext callee.lowered.function functions P
          declaration ∨
        JoinDataStep program projectionIds declaration)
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
            letShapedWith P signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false)
          letCheck [] callee.code =
        true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : HeapInvariant shapes entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  callee.callRun_of_shapedCheckWith (primitives := { primitives with call := R }) (calls := true)
    (letStep := fun declaration =>
      JoinCallStep program primitives callee.directContext callee.lowered.function functions P
          declaration ∨
        JoinDataStep program projectionIds declaration)
    (fun _ => callsShaped) letSound
    (by
      intro _ _ _ _ _ step preserves
      rcases step with call | data
      · exact JoinCallStep.stepRecursive closed refined call preserves
      · exact JoinDataStep.stepRecursive (primitives := { primitives with call := R })
          functionNames compatibility ⟨boxing.box, boxing.unbox⟩ data preserves)
    sectionCertificate member notBoxed nonvoid argumentsEnvironment header literalHeader
    compatibility literalEnvironment literalRefinement ⟨boxing.box, boxing.unbox⟩ layer
    functionNames checked bound typed entryFact execution

/--
**A callee whose body with join points has object `cases`, call `let`s of other functions and
projection and unbox `let`s refines in the model of its closed calls (compiler IR → C refinement).** Let `callee`
be a callee as in `JoinedCallee.callRun_of_shapedStepsCheck` for the module `[callee.declaration]`,
and let every `let` that `letCheck` accepts be a call `let` of that module over `functions` at
`primitives` with the partial applications at its arity (`JoinCallStep`) or a projection or unbox
`let` at `projectionIds` (`JoinDataStep`) (`letSound`). Let the calls of `primitives` be shaped
(`primitiveShaped`), let the closed calls of the declaration over `primitives` refine over the
function map of the call table (`refined`), and let no `let` of the body apply a function named as
the declaration (`selfFree`). When `JoinBodyReady.checkWith` accepts its body with the heap-shape
tests of `shapes` and the `let` check `letCheck` (`checked`), the callee has `ShapedCallRefines` of
`callee.lowered.function` over `primitives`. A run in the model of the closed calls is a run under
the closed calls of the other names (`exec_restrict`); these are calls of `primitives`
(`Source.closedCall_cases`), so they are shaped and refine
(`JoinedCallee.callRun_of_shapedStepsCheck`). For every program, runtime with the object-tag layer,
primitive set, `let` check, shape context and body.
-/
theorem JoinedCallee.shapedStepsRefines
    (callee : JoinedCallee program runtime)
    {letCheck : LetDecl .impure → Bool}
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep program (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
          callee.directContext callee.lowered.function functions [callee.declaration] declaration ∨
        JoinDataStep program projectionIds declaration)
    (refined :
      CallsRefine program runtime projectionIds [callee.declaration] functions
        (primitives.closeCalls [callee.declaration]).call)
    (primitiveShaped : CallsShaped [callee.declaration] signature primitives.call)
    (selfFree :
      letsAll
          (fun declaration =>
            match declaration.value with
            | .fap name _ => name != callee.declaration.name
            | _ => true)
          callee.code =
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
        callee.directContext callee.lowered.function)
    (checked :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith [callee.declaration] signature shapes true declaration.fvarId
              declaration.value)
          (constructorShaped shapes) callee.directContext callee.declaration.type
          (fun _ => false)
          letCheck [] callee.code =
        true) :
    ShapedCallRefines program runtime projectionIds primitives shapes callee.lowered.function
      callee.declaration callee.code := by
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine ClightCallRun.of_heapBelowNext fun below => ?_
  have others :
      CertiLean.Source.Ownership.Invariant.LetsHold
        (fun declaration => ∀ name arguments, declaration.value = .fap name arguments →
          name ≠ callee.declaration.name)
        callee.code :=
    CertiLean.Source.Ownership.Invariant.LetsHold.imp
      (fun declaration accepted name arguments value_eq => by
        rw [value_eq] at accepted
        simpa using accepted)
      callee.code (letsAll_sound callee.code selfFree)
  have restricted :=
    CertiLean.Source.Ownership.Invariant.exec_restrict
      (S := fun name => name ≠ callee.declaration.name) execution
      (fun _ _ found => by simp [JoinEnv.empty] at found) others
  exact callee.callRun_of_shapedStepsCheck
    (primitives := primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
    (P := [callee.declaration])
    (R := fun name arguments state finalState result =>
      (primitives.closeCalls [callee.declaration]).call name arguments state finalState result ∧
        name ≠ callee.declaration.name)
    (fun _ _ _ _ _ call => call.1)
    (fun name arguments state finalState result call =>
      refined name arguments state finalState result ⟨call.1, call.2.1⟩)
    (CallsShaped.mono
      (fun _ _ _ _ _ call =>
        (Source.closedCall_cases call.1).resolve_right fun ⟨_, member, named, _⟩ => by
          rw [List.mem_singleton] at member
          subst member
          exact call.2 named.symm)
      primitiveShaped)
    letSound sectionCertificate member notBoxed nonvoid argumentsEnvironment header literalHeader
    compatibility literalEnvironment literalRefinement ⟨boxing.box, boxing.unbox⟩ layer
    functionNames checked
    ((Source.bindParams_withCall (rt := Runtime.model (primitives.closeCalls [callee.declaration]))
        (fun name arguments state finalState result =>
          (primitives.closeCalls [callee.declaration]).call name arguments state finalState result ∧
            name ≠ callee.declaration.name) _ _ _).trans bound)
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (HeapInvariant.bindParams_enter shaped below bound) restricted

end CertiLean.CompCert.V318.Concrete.Runtime
