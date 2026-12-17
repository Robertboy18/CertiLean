/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Callee
import CertiLean.EndToEnd.Closing.Joins
import CertiLean.Simulation.Concrete.Jump.Module

/-!
# The callee of a declaration whose body may declare join points

`Closing.Input.CalleeEntryReady.callee` builds the `GeneratedCallee` of a recorded declaration,
whose body emits no join point. This module builds the `JoinedCallee` of the same declaration,
whose body may declare join points:

* `Closing.Input.CalleeEntryReady.joinedCallee ready selfCallsReady localsReady globals
  globalsCovered codeReady program runtime` takes the entry facts of the declaration
  (`CalleeEntryReady`), the facts of its body that the function-section certificate of the
  recording does not give (no self call, the partial-application obligations of the locals in
  the empty join environment, the globals the body calls and its compiler readiness), and gives
  the `JoinedCallee` of the declaration at every checked program with the input of
  `input.program` (`SameInput`) and every runtime interface;
* `Closing.Input.CalleeEntryReady.joinedCallee_eq`: at the facts of a body that emits no join
  point (`CalleeBody`), it is the generated callee `CalleeEntryReady.callee` with its
  `joinPoints` field forgotten (`GeneratedCallee.toJoinedCallee`);
* `JoinBodyReady.checkWith_of_letCheck`: `JoinBodyReady.checkWith` is monotone in its `let`
  check, at every invariant test; `JoinBodyReady.check_of_letCheck` is its instance for `check`;
* `Closing.joinStepsBodyCheck`, `Closing.Input.joinStepsBody`, `Closing.Input.joinStepsCheck` and
  `Closing.Input.of_joinStepsCheck` (and
  `Closing.Input.of_joinStepsCheck_of_evaluation_eq`, the form certify uses): the check of the
  join route with steps and its soundness (`Closing.Input.JoinStepsReady`): the entry facts of the
  validator route (scalar or object parameters) and a body that `JoinBodyReady.check` accepts
  with the step check `JoinLetStep.check` (`box`es and constructors with a field);
  `Closing.Input.JoinsReady.toJoinStepsReady`: every declaration of the join route that no
  modeled extern names is on it;
* `Closing.Input.JoinStepsBody extraCheck functionArity`: the four facts of the body that the
  check of the join route gives, with `JoinLetStep.check d || extraCheck d` as the step check
  and the lexical check over the arities `functionArity` of the globals; `JoinStepsReady` is its
  instance at `fun _ => false` and `fun _ => none`;
* `Closing.Input.CalleeEntryReady.joinStepsCallee` and
  `Closing.Input.CalleeEntryReady.joinStepsModuleCallee`: the `JoinedCallee` and the
  `JoinedModuleCallee` of every declaration with such a body, given the soundness of
  `extraCheck` for a step relation whose steps are full applications of other functions and
  the recursive facts of those steps;
* `Closing.Input.CalleeEntryReady.callRefines_of_bodiesRefine`: the declaration alone as a
  module whose body refines at the runtime of the closed theorems (`BodiesRefine`) gives
  `ModuleCallRefinesAt` with the calls closed, for every list of extern links with header
  certificates;
* `Closing.Input.JoinStepsReady.joinedCallee`: its `JoinedCallee`, from the four facts of the
  body;
* `Closing.Input.JoinStepsReady.moduleCallee`: its `JoinedModuleCallee`
  (`JoinedModuleCallee.ofStepCheck`), at every runtime with the specialized-boxing and
  constructor layers, so that `bodiesRefine_of_joinedCallees` applies to it;
* `Closing.Input.JoinStepsReady.bodiesRefine`: the declaration alone is a module whose body
  refines (`BodiesRefine`) at every such runtime;
* `Closing.Input.JoinStepsReady.callRefines`: at the runtime of the closed theorems, the Clight
  function refines the body with the calls of the declaration closed (`CallRefines`), given the
  header certificates of the specialized boxing helpers and of `lean_ctor_set`;
  `Closing.Input.JoinStepsReady.callRefines_unfiltered`: the same with the LP64 certificates,
  for an input that is not filtered and has no inline closure.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

mutual

/-- `JoinBodyReady.checkWith` is monotone in its `let` check: a body that the check accepts with
`letCheck` is accepted with every `let` check `widerCheck` that accepts what `letCheck`
accepts, at every `joinKeeps`, `letKeeps` and `objectShaped`. -/
theorem JoinBodyReady.checkWith_of_letCheck {joinKeeps : FunDecl .impure → Bool}
    {letKeeps : LetDecl .impure → Bool} {objectShaped : FVarId → Bool}
    {directContext : Direct.Context} {returnType : Expr}
    {leafCheck : Code .impure → Bool} {letCheck widerCheck : LetDecl .impure → Bool}
    (widen : ∀ declaration, letCheck declaration = true → widerCheck declaration = true) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType leafCheck
          letCheck joins code = true →
        JoinBodyReady.checkWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck widerCheck joins code = true
  | _, .return _, checked => checked
  | _, .jmp _ _, checked => checked
  | joins, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true] at checked ⊢
      rcases checked with ⟨⟨keepsFresh, body⟩, rest⟩ | checked
      · exact .inl ⟨⟨keepsFresh, JoinBodyReady.checkWith_of_letCheck widen joins value body⟩,
          JoinBodyReady.checkWith_of_letCheck widen _ next rest⟩
      · exact .inr checked
  | joins, .let declaration next, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true] at checked ⊢
      rcases checked with ⟨⟨keeps, (literal | natural) | step⟩, rest⟩ | checked
      · exact .inl ⟨⟨keeps, .inl (.inl literal)⟩,
          JoinBodyReady.checkWith_of_letCheck widen joins next rest⟩
      · exact .inl ⟨⟨keeps, .inl (.inr natural)⟩,
          JoinBodyReady.checkWith_of_letCheck widen joins next rest⟩
      · exact .inl ⟨⟨keeps, .inr (widen _ step)⟩,
          JoinBodyReady.checkWith_of_letCheck widen joins next rest⟩
      · exact .inr checked
  | joins, .cases ⟨_, _, _, ⟨alternatives⟩⟩, checked => by
      simp only [JoinBodyReady.checkWith, Bool.or_eq_true, Bool.and_eq_true] at checked ⊢
      rcases checked with (⟨route, arms⟩ | ⟨object, arms⟩) | checked
      · exact .inl (.inl ⟨route, JoinBodyReady.checkAltsWith_of_letCheck widen joins
          alternatives arms⟩)
      · exact .inl (.inr ⟨object, JoinBodyReady.checkAltsWith_of_letCheck widen joins
          alternatives arms⟩)
      · exact .inr checked
  | _, .fun _ _ _, checked => checked
  | _, .unreach _, checked => checked
  | _, .oset _ _ _ _ _, checked => checked
  | _, .uset _ _ _ _ _, checked => checked
  | _, .sset _ _ _ _ _ _ _, checked => checked
  | _, .setTag _ _ _ _, checked => checked
  | _, .inc _ _ _ _ _ _, checked => checked
  | _, .dec _ _ _ _ _ _ _, checked => checked
  | _, .del _ _ _, checked => checked

/-- `JoinBodyReady.checkAltsWith` is monotone in its `let` check
(`JoinBodyReady.checkWith_of_letCheck` on every alternative). -/
theorem JoinBodyReady.checkAltsWith_of_letCheck {joinKeeps : FunDecl .impure → Bool}
    {letKeeps : LetDecl .impure → Bool} {objectShaped : FVarId → Bool}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck widerCheck : LetDecl .impure → Bool}
    (widen : ∀ declaration, letCheck declaration = true → widerCheck declaration = true) :
    ∀ (joins : List (FunDecl .impure)) (alternatives : List (Alt .impure)),
      JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck letCheck joins alternatives = true →
        JoinBodyReady.checkAltsWith joinKeeps letKeeps objectShaped directContext returnType
          leafCheck widerCheck joins alternatives = true
  | _, [], checked => checked
  | joins, .alt _ _ code _ :: alternatives, checked => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked ⊢
      exact ⟨⟨checked.1.1, JoinBodyReady.checkWith_of_letCheck widen joins code checked.1.2⟩,
        JoinBodyReady.checkAltsWith_of_letCheck widen joins alternatives checked.2⟩
  | joins, .ctorAlt _ code _ :: alternatives, checked => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked ⊢
      exact ⟨⟨checked.1.1, JoinBodyReady.checkWith_of_letCheck widen joins code checked.1.2⟩,
        JoinBodyReady.checkAltsWith_of_letCheck widen joins alternatives checked.2⟩
  | joins, .default code :: alternatives, checked => by
      simp only [JoinBodyReady.checkAltsWith, Bool.and_eq_true] at checked ⊢
      exact ⟨⟨checked.1.1, JoinBodyReady.checkWith_of_letCheck widen joins code checked.1.2⟩,
        JoinBodyReady.checkAltsWith_of_letCheck widen joins alternatives checked.2⟩

end

/-- `JoinBodyReady.check` is monotone in its `let` check (`checkWith_of_letCheck` at the
trivial invariant). -/
theorem JoinBodyReady.check_of_letCheck {directContext : Direct.Context} {returnType : Expr}
    {leafCheck : Code .impure → Bool} {letCheck widerCheck : LetDecl .impure → Bool}
    (widen : ∀ declaration, letCheck declaration = true → widerCheck declaration = true) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      JoinBodyReady.check directContext returnType leafCheck letCheck joins code = true →
        JoinBodyReady.check directContext returnType leafCheck widerCheck joins code = true :=
  JoinBodyReady.checkWith_of_letCheck widen

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing

namespace Input

variable {input : Input}

/--
The callee of the declaration of `input`, whose body may declare join points, at the checked
program `program` with the input of `input.program` (`SameInput`) and the runtime interface
`runtime`. Its base context, emitter context, declaration, body, lowered function, placement and
parameter origins are those of `CalleeEntryReady.callee`; the facts of the body it needs beyond
the function-section certificate of the recording are the arguments: no self call
(`selfCallsReady`), the partial-application obligations of the locals in the empty join
environment (`localsReady`), the globals the body calls (`globals`, `globalsCovered`) and the
compiler readiness `codeReady` of the body in the scope of its parameters that are not void.
-/
noncomputable def CalleeEntryReady.joinedCallee (ready : input.CalleeEntryReady)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady input.directContext.currentFunction
        input.directContext.currentParameters.toList input.code)
    (localsReady :
      PartialApplicationLocalReadiness.Environment input.directContext
        LP64ClightContext.context input.lowered.function JoinEnv.empty input.code)
    (globals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals input.directContext globals)
    (codeReady :
      CodeReady globals RuntimeLimits.lean64
        (Scope.empty.addParams
          (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        input.code)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [same : SameInput program input.program] : JoinedCallee program runtime :=
  let entry := Classical.choice (ready.calleeEntry program runtime)
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  { baseContext := input.resolved.context input.runtime
    directContext := input.directContext
    declaration := input.declaration
    code := input.code
    info := entry.info
    lowered := input.lowered
    placement := entry.placement
    outerEmpty := entry.outerEmpty
    context_eq := rfl
    functionInfo := entry.functionInfo
    active := entry.active
    value := ready.value
    functionEmission := entry.functionEmission
    parametersReady := functionSection.functionParametersCNamesReady member
    boxedParametersReady := functionSection.boxedEntryParametersReady member
    labelsUnique := functionSection.codeGeneratedLabelsUnique member ready.value
    cNamesReady := functionSection.codeCNamesReady member ready.value
    joinResolutionReady := functionSection.codeJoinResolutionReady member ready.value
    jumpTypesReady := functionSection.codeJumpTypesReady member ready.value
    selfCallsReady := selfCallsReady
    partialApplicationsReady :=
      CheckedProgram.eq_of_input same.input_eq ▸
        input.partialApplicationsReadyAt ready.value runtime
    objectRepresentationsReady :=
      functionSection.codeObjectRepresentationsReady member ready.value
    scalarBoxingReady := functionSection.codeScalarBoxingReady member ready.value
    returnTypesReady := functionSection.codeReturnTypesReady member ready.value
    partialApplicationLocalsReady := localsReady
    globals := globals
    globalsCovered := globalsCovered
    ready := codeReady
    origins := entry.origins
    parameters_eq := entry.parameters_eq
    namesNodup := ready.namesNodup
    parametersByValue := entry.parametersByValue
    loweringIdentifiers := entry.loweringIdentifiers
    localNamesInjective := localNamesInjective_forDeclaration ready.localNamesNodup
    parameterTypes := fun parameter member => by
      cases isVoid : parameter.type.isVoid
      · obtain ⟨_, _, _, parametersReady, _⟩ := ready.entry
        exact localType_of_calleeParametersReady parametersReady parameter
          (List.mem_filter.2 ⟨member, by simp [isVoid]⟩)
      · exact ready.voidTypes parameter member isVoid
    parametersNodup := ready.parametersNodup }

/-- At the facts `body` of a body that emits no join point (`CalleeBody`), the callee
`joinedCallee` is the generated callee `CalleeEntryReady.callee` with its `joinPoints` field
forgotten (`GeneratedCallee.toJoinedCallee`). -/
theorem CalleeEntryReady.joinedCallee_eq (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] :
    ready.joinedCallee body.selfCallsReady
        (PartialApplicationLocalReadiness.Environment.empty body.localPartialApplicationsReady)
        body.globals body.globalsCovered body.ready program runtime =
      (ready.callee body program runtime).toJoinedCallee :=
  rfl

end Input

/-- Each member of a list related elementwise to another (`List.Forall₂`) is related to a member
of the other list. -/
theorem exists_mem_of_forall₂ {α β : Type _} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ {a}, a ∈ as → ∃ b ∈ bs, R a b
  | [], [], .nil, _, member => nomatch member
  | _ :: _, b :: _, .cons head tail, _, member => by
      rcases List.mem_cons.1 member with rfl | member
      · exact ⟨b, by simp, head⟩
      · obtain ⟨other, otherMember, related⟩ := exists_mem_of_forall₂ tail member
        exact ⟨other, by simp [otherMember], related⟩

/-- Parameters with the facts `ParameterReady` at C parameters of distinct identifiers have
distinct names: parameters of one name are one variable, with one emitter local, one binding and
one identifier. -/
theorem nodup_names_of_parameterReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (ParameterReady directContext locals) parameters targets →
        (targets.map Prod.fst).Nodup → (parameters.map (·.fvarId.name)).Nodup
  | [], [], .nil, _ => List.nodup_nil
  | parameter :: _, target :: _, .cons head tail, nodup => by
      rw [List.map_cons, List.nodup_cons] at nodup ⊢
      refine ⟨fun member => nodup.1 ?_, nodup_names_of_parameterReady tail nodup.2⟩
      obtain ⟨other, otherMember, sameName⟩ := List.mem_map.1 member
      obtain ⟨otherTarget, targetMember, otherReady⟩ := exists_mem_of_forall₂ tail otherMember
      obtain ⟨_, name, binding, _, _, emitted, lookup, identifier, _⟩ := head
      obtain ⟨_, otherName, otherBinding, _, _, otherEmitted, otherLookup, otherIdentifier, _⟩ :=
        otherReady
      have same : other.fvarId = parameter.fvarId := congrArg FVarId.mk sameName
      rw [same, emitted] at otherEmitted
      have names : name = otherName := by
        injection otherEmitted with local_eq
        injection local_eq
      subst names
      rw [lookup] at otherLookup
      cases otherLookup
      exact List.mem_map.2 ⟨otherTarget, targetMember, otherIdentifier.symm.trans identifier⟩

/-- The body check of the join route with steps: `JoinBodyReady.check` with no leaf and the
`let` step check `JoinLetStep.check` (`box`es and constructors with a field) and
`joinLexicalCheck` from the parameters with the tags of `joinTagRoot code`. `joinsBodyCheck` is
the same with no `let` step. -/
def joinStepsBodyCheck (directContext : Direct.Context) (returnType : Expr)
    (parameters : List (Param .impure)) (code : Code .impure) : Bool :=
  JoinBodyReady.check directContext returnType (fun _ => false) JoinLetStep.check [] code &&
    joinLexicalCheck (joinTagRoot code) (fun _ => none) (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code

namespace Input

variable {input : Input}

variable (input) in
/-- `joinStepsBodyCheck` on the body of the input. -/
def joinStepsBody : Bool :=
  joinStepsBodyCheck input.directContext input.declaration.type input.parameters input.code

variable (input) in
/-- The readiness check of the join route with steps: the declaration has a body that passes
`joinStepsBodyCheck`; the declaration has at most `closureMaxArgs` parameters, none of the void
type; and the checks of `CalleeEntryReady` (`of_calleeEntryChecks`), whose parameters may be
scalars or objects. -/
def joinStepsCheck : Bool :=
  input.isCode && input.joinStepsBody && input.unboxedCheck && input.nonvoidCheck &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck

variable (input) in
/--
The body facts of the join route with the `let`s of `extraCheck` and the function arities
`functionArity`: a body that `JoinBodyReady.check` accepts with no leaf and the `let` check that
accepts the steps of `JoinLetStep.check` and the `let`s of `extraCheck` and which passes
`joinLexicalCheck` over `functionArity` from the parameters, and at most `closureMaxArgs`
parameters, none of them of the void type.
-/
structure JoinStepsBody (extraCheck : LetDecl .impure → Bool)
    (functionArity : Name → Option Nat) : Prop where
  stepBody :
    JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
      (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
      input.code = true
  lexical :
    joinLexicalCheck (joinTagRoot input.code) functionArity (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code = true
  unboxed : input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs
  nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false

variable (input) in
/--
The facts of the join route with steps: the entry facts of the validator route
(`CalleeEntryReady`, scalar or object parameters) and the body facts `JoinStepsBody` with no other
`let` and no function arity: a body that `JoinBodyReady.check` accepts with no leaf and the step
check `JoinLetStep.check` and which passes `joinLexicalCheck` from the parameters, and at most
`closureMaxArgs` parameters, none of them of the void type.
-/
structure JoinStepsReady : Prop extends input.CalleeEntryReady,
    input.JoinStepsBody (fun _ => false) (fun _ => none)

/-- `joinStepsCheck` is sound. -/
theorem of_joinStepsCheck (checked : input.joinStepsCheck = true) : input.JoinStepsReady := by
  simp only [joinStepsCheck, joinStepsBody, joinStepsBodyCheck, unboxedCheck, nonvoidCheck,
    Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨isCode, ⟨stepBody, lexical⟩⟩, unboxed⟩, nonvoid⟩, function⟩, entry⟩,
    names⟩, localNames⟩, externName⟩ := checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    stepBody :=
      JoinBodyReady.check_of_letCheck (fun _ accepted => by simp only [accepted, Bool.true_or])
        [] _ stepBody
    lexical
    unboxed := of_decide_eq_true unboxed
    nonvoid := fun parameter member => by
      have passed := List.all_eq_true.mp nonvoid parameter member
      rw [Utf8.Expr.bytesIsVoid_eq] at passed
      simpa using passed }

/-- `of_joinStepsCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`). -/
theorem of_joinStepsCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).joinStepsCheck = true) :
    input.JoinStepsReady := by
  have ready := of_joinStepsCheck checked
  rwa [withEvaluation_eq] at ready

/-- A declaration of the join route (`JoinsReady`) that no modeled extern names is on the join
route with steps: its integer parameters are
ready as callee parameters (`CalleeParameterReady`, left case), and the check with no step accepts
its body, so the step check does (`JoinBodyReady.check_of_letCheck`). -/
theorem JoinsReady.toJoinStepsReady (ready : input.JoinsReady)
    (notExtern : input.declaration.name ∉ Source.primNames) :
    input.JoinStepsReady := by
  obtain ⟨parameters, parameterState, lowering, parametersReady, identifiers, rest⟩ := ready.entry
  have widen :
      ∀ {sources : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
        List.Forall₂ (ParameterReady input.directContext parameterState.locals) sources targets →
          List.Forall₂ (CalleeParameterReady input.directContext parameterState.locals) sources
            targets := by
    intro sources targets ready
    induction ready with
    | nil => exact .nil
    | cons head _ tail => exact .cons (Or.inl head) tail
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid ready.nonvoid
  exact {
    value := ready.value
    function := ready.function
    entry := ⟨parameters, parameterState, lowering, keep.symm ▸ widen parametersReady,
      identifiers, rest⟩
    namesNodup := ready.namesNodup
    localNamesNodup := ready.localNamesNodup
    notExtern
    parametersNodup := nodup_names_of_parameterReady parametersReady (by
      have names := ready.namesNodup
      rw [List.map_append, List.nodup_append] at names
      exact names.1)
    voidTypes := fun parameter member isVoid => by
      simp [ready.nonvoid parameter member] at isVoid
    stepBody :=
      JoinBodyReady.check_of_letCheck (fun _ rejected => absurd rejected Bool.false_ne_true) []
        _ ready.joinBody
    lexical := ready.lexical
    unboxed := ready.unboxed
    nonvoid := ready.nonvoid }

/-- The callee of a declaration with the entry facts `CalleeEntryReady` and the body facts
`JoinStepsBody extraCheck functionArity`, whose `let`s of `extraCheck` satisfy `extraStep`
(`extraSound`) and are full applications of functions other than the current one, projections,
unboxings or scalar and `usize` field reads (`extraShape`),
with the globals of the constructor tags of `joinTagRoot input.code` and the arities
`functionArity`, which the emitter context covers (`covered`): `CalleeEntryReady.joinedCallee` at
the facts of the body from `JoinBodyReady.check` (`selfCallsReady_of_joinBodyReady`,
`partialApplicationsReady_of_joinBodyReady`) and from `joinLexicalCheck`
(`codeReady_of_joinLexicalCheck_parameters`). -/
noncomputable def CalleeEntryReady.joinStepsCallee (ready : input.CalleeEntryReady)
    {extraCheck : LetDecl .impure → Bool} {functionArity : Name → Option Nat}
    (body : input.JoinStepsBody extraCheck functionArity) {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraShape : ∀ declaration, extraStep declaration →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  have bodyReady :=
    JoinBodyReady.check_sound (primitives := Source.Model.prims)
      (leaf := fun _ => False)
      (letStep := fun declaration => JoinLetStep declaration ∨ extraStep declaration)
      (fun _ rejected => absurd rejected Bool.false_ne_true)
      (fun declaration accepted =>
        ((Bool.or_eq_true _ _).mp accepted).imp JoinLetStep.check_sound (extraSound declaration))
      [] _ body.stepBody
  have steps := fun declaration (step : JoinLetStep declaration ∨ extraStep declaration) =>
    step.imp_right (extraShape declaration)
  have shapes := fun declaration (step : JoinLetStep declaration ∨ extraStep declaration) =>
    (steps declaration step).imp_right
      (Or.imp_left fun ⟨name, arguments, shape, _⟩ => ⟨name, arguments, shape⟩)
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid body.nonvoid
  ready.joinedCallee (selfCallsReady_of_joinBodyReady bodyReady steps)
    (PartialApplicationLocalReadiness.Environment.empty
      (partialApplicationsReady_of_joinBodyReady bodyReady shapes).2)
    (bodyGlobals (joinTagRoot input.code) functionArity) covered
    (keep.symm ▸ codeReady_of_joinLexicalCheck_parameters bodyReady shapes body.lexical)
    program runtime

/-- The callee of a declaration of the join route with steps (`JoinStepsReady`):
`CalleeEntryReady.joinStepsCallee` with no other `let`, with the globals of the constructor tags
of `joinTagRoot input.code`. -/
noncomputable def JoinStepsReady.joinedCallee (ready : input.JoinStepsReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  ready.toCalleeEntryReady.joinStepsCallee ready.toJoinStepsBody (extraStep := fun _ => False)
    (fun _ rejected => absurd rejected Bool.false_ne_true) (fun _ impossible => impossible.elim)
    (Readiness.ContextCoversGlobals.ofConstructorTags _ _) program runtime

/--
The module callee of a declaration with the entry facts `CalleeEntryReady` and the body facts
`JoinStepsBody extraCheck functionArity` of `CalleeEntryReady.joinStepsCallee`, over every
checked program with the input of `input.program` (`SameInput`), at a runtime that
includes the specialized-boxing layer and the constructor layer and a primitive set with the
literal, boxing and little-endian facts, whose `let`s of `extraStep` have the framed simulation
at every call relation `R` contained in the closed calls of `P` whose calls refine, given the
emitted names of the function (`extraRecursive`): `JoinedModuleCallee.ofStepCheck` at
`CalleeEntryReady.joinStepsCallee`.
-/
noncomputable def CalleeEntryReady.joinStepsModuleCallee (ready : input.CalleeEntryReady)
    {extraCheck : LetDecl .impure → Bool} {functionArity : Name → Option Nat}
    (body : input.JoinStepsBody extraCheck functionArity) {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraShape : ∀ declaration, extraStep declaration →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    {program : CheckedProgram} [same : SameInput program input.program]
    {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (functionLookup : functions input.declaration.name = some input.lowered.function)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (extraRecursive :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefine program runtime projectionIds P functions R →
        OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
          (model := clightModel program runtime)
          (clightContext := LP64ClightContext.context) input.directContext
          input.lowered.function →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (reserved : Block → Prop)
          (rootMemory : Memory.State) ⦃declaration : LetDecl .impure⦄, extraStep declaration →
          LetPreserves (fun _ => True) { primitives with call := R } declaration →
          ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
            ⦃executionContinuation :
              ClightSemantics.Continuation (clightModel program runtime)⦄
            ⦃clightTail : List Clight.Statement⦄,
            FramedLocatedRecursiveUnder (fun _ => True) program runtime
                { primitives with call := R } projectionIds input.directContext input.lowered
                .stop executionContinuation entryLocals rootAllocation reserved rootMemory
                input.declaration.type env next clightTail
                (some ⟨input.declaration.params.toList, input.code⟩) →
              FramedLocatedRecursiveUnder (fun _ => True) program runtime
                { primitives with call := R } projectionIds input.directContext input.lowered
                .stop executionContinuation entryLocals rootAllocation reserved rootMemory
                input.declaration.type env (.let declaration next) clightTail
                (some ⟨input.declaration.params.toList, input.code⟩)) :
    JoinedModuleCallee program runtime projectionIds P primitives functions
      input.declaration :=
  let callee := ready.joinStepsCallee body extraSound extraShape covered program runtime
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  JoinedModuleCallee.ofStepCheck (certified := input.programCertificate)
    (functionDeclaration := input.declaration) callee rfl functionLookup
    input.valid.translationUnit.envelope.functionSection member
    (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid
    ⟨same.input_eq, rfl, functionNames⟩
    (Classical.choice input.headerCertificates.1) (Classical.choice input.headerCertificates.2)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ literalRefinement boxIncludes constructorIncludes scalarBoxHeader setterHeader
    same.input_eq rfl
    functionNames boxingRefinement littleEndian extraSound
    (fun R closed refined => extraRecursive R closed refined functionNames) body.stepBody

/--
**The call of a declaration with join points after a head from one caller frame of one caller
world (claim level 1).** For a declaration with the entry facts `CalleeEntryReady` and the body
facts `JoinStepsBody extraCheck functionArity` of `CalleeEntryReady.joinStepsCallee`, join
declarations `joins` and a body `next` such that `JoinBodyReady.check` accepts
`joins.foldr .jp next` with the `let`s of `JoinLetStep.check` and `nextCheck`, at a
runtime that includes the specialized-boxing layer and the constructor layer and a primitive set
with the literal, boxing and little-endian facts, whose `let`s of `nextStep` have the framed
simulation at the roots that extend the caller world, at the blocks `kept` and the caller's memory
(`extraRecursive`), and a `head` that extends each framed simulation of `next` under the join
environment of `joins` at the frame of `kept` to one of the body at the frame of `reserved`: every
terminating run of the body entered with arguments of the parameter types of the declaration returns
to the caller's frame in a memory that keeps the `kept` blocks
(`JoinedCallee.callReturn_of_stepHeadCheck` at
`CalleeEntryReady.joinStepsCallee`). For every declaration, primitive set, head and world.
-/
theorem CalleeEntryReady.joinStepsCallReturn (ready : input.CalleeEntryReady)
    {extraCheck : LetDecl .impure → Bool} {functionArity : Name → Option Nat}
    (body : input.JoinStepsBody extraCheck functionArity) {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraShape : ∀ declaration, extraStep declaration →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} {joins : List (FunDecl .impure)} {next : Code .impure}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {nextCheck : LetDecl .impure → Bool} {nextStep : LetDecl .impure → Prop}
    (nextSound : ∀ declaration, nextCheck declaration = true → nextStep declaration)
    (extraRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ ⦃declaration : LetDecl .impure⦄, nextStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation :
            ClightSemantics.Continuation (clightModel input.program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) input.program runtime primitives
              projectionIds input.directContext input.lowered .stop executionContinuation
              entryLocals rootAllocation kept memory input.declaration.type env next
              clightTail (some ⟨input.declaration.params.toList, input.code⟩) →
            FramedLocatedRecursiveUnder (fun _ => True) input.program runtime primitives
              projectionIds input.directContext input.lowered .stop executionContinuation
              entryLocals rootAllocation kept memory input.declaration.type env
              (.let declaration next) clightTail
              (some ⟨input.declaration.params.toList, input.code⟩))
    (checked :
      JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
        (fun declaration => JoinLetStep.check declaration || nextCheck declaration) []
        (joins.foldr .jp next) = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (head :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          FramedLocatedRecursiveOn (fun _ => True) input.program runtime primitives projectionIds
            input.directContext input.lowered .stop .stop entryLocals rootAllocation kept memory
            input.declaration.type (joins.foldl JoinEnv.insert JoinEnv.empty)
            (.returned result bodyState) next clightTail
            (some ⟨input.declaration.params.toList, input.code⟩) →
          LocatedRecursiveWith (some ⟨reserved, memory, input.declaration.type⟩)
            (some fun _ => True) input.program runtime primitives projectionIds
            input.directContext input.lowered .stop .stop entryLocals rootAllocation
            JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, input.declaration.type⟩)
              (ResultRelation input.program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            input.code clightTail (some ⟨input.declaration.params.toList, input.code⟩))
    (typed : ParametersTyped input.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) input.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState input.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted input.program runtime memory (input.function.parameters.map Prod.snd)
        argumentValues)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
    (continuation : ClightSemantics.Continuation (clightModel input.program runtime))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel input.program runtime)
        (Clight1FunctionEntry input.program runtime)
        (.calling (.internal input.function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks kept finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation
        (Source.Model.leave state bodyState) finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result input.declaration.type :=
  let callee := ready.joinStepsCallee body extraSound extraShape covered input.program runtime
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program runtime)
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  have keep :
      (callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
        callee.declaration.params.toList :=
    filter_nonvoid_of_nonvoid body.nonvoid
  have entries : nonvoidEntries callee.declaration.params.toList arguments = arguments :=
    nonvoidEntries_of_nonvoid body.nonvoid
  callee.callReturn_of_stepHeadCheck (certified := input.programCertificate)
    (functionDeclaration := input.declaration)
    input.valid.translationUnit.envelope.functionSection member
    (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1)
    ⟨rfl, rfl, functionNames⟩
    (Classical.choice input.headerCertificates.1) (Classical.choice input.headerCertificates.2)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ literalRefinement boxIncludes constructorIncludes scalarBoxHeader setterHeader rfl rfl
    functionNames boxingRefinement littleEndian nextSound (by rw [keep]; exact extraRecursive)
    checked (by rw [keep]; exact head) bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    execution relation reservedValid (by rw [entries]; exact related) casted caller callerLocals
    callerTemps continuation temporary

/--
**The call of a declaration with join points from every caller frame of a world that satisfies
`warm` (claim level 1 under the premise `warm` of the caller world).** For a declaration with
the entry facts `CalleeEntryReady` and the body facts `JoinStepsBody extraCheck functionArity`
of `CalleeEntryReady.joinStepsCallee`, at a runtime that includes the specialized-boxing layer
and the constructor layer and a primitive set with the literal, boxing and little-endian facts,
whose `let`s of `extraStep` have the framed simulation at the roots that extend a caller world
that satisfies `warm`, at the caller's memory (`extraRecursive`): every terminating run of the
body entered with arguments of the parameter types of the declaration gives the
`ClightCallRunWarm warm` of `input.function`: `CalleeEntryReady.joinStepsCallReturn` at every
caller world that satisfies `warm`, with no join declaration before the head, the body after
the head `input.code`, its `let` check
`extraCheck`, `kept := reserved` and the identity head. For every declaration, primitive set and
premise `warm`.
-/
theorem CalleeEntryReady.joinStepsCallRunWarm (ready : input.CalleeEntryReady)
    {extraCheck : LetDecl .impure → Bool} {functionArity : Name → Option Nat}
    (body : input.JoinStepsBody extraCheck functionArity) {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraShape : ∀ declaration, extraStep declaration →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (extraRecursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (rootMemory : Memory.State),
        warm reserved allocation rootMemory →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
          (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ ⦃declaration : LetDecl .impure⦄, extraStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation :
            ClightSemantics.Continuation (clightModel input.program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) input.program runtime primitives
              projectionIds input.directContext input.lowered .stop executionContinuation
              entryLocals rootAllocation reserved rootMemory input.declaration.type env next
              clightTail (some ⟨input.declaration.params.toList, input.code⟩) →
            FramedLocatedRecursiveUnder (fun _ => True) input.program runtime primitives
              projectionIds input.directContext input.lowered .stop executionContinuation
              entryLocals rootAllocation reserved rootMemory input.declaration.type env
              (.let declaration next) clightTail
              (some ⟨input.declaration.params.toList, input.code⟩))
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped input.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) input.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState input.code
        (.returned result bodyState)) :
    ClightCallRunWarm warm input.program runtime projectionIds input.function
      (GeneratedValueType · input.declaration.type) arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation warmWorld reservedValid related casted
  exact ready.joinStepsCallReturn body extraSound extraShape covered literalRefinement boxIncludes
    constructorIncludes scalarBoxHeader setterHeader boxingRefinement littleEndian extraSound
    (extraRecursive reserved allocation memory warmWorld) (joins := []) body.stepBody
    (fun _ _ _ _ framed => framed) typed bound execution relation reservedValid related casted
    caller callerLocals callerTemps continuation temporary

/--
The module callee of a declaration of the join route with steps (`JoinStepsReady`), at a runtime
that includes the specialized-boxing layer and the constructor layer and a primitive set with
the literal, boxing and little-endian facts: `CalleeEntryReady.joinStepsModuleCallee` with no
other `let`.
-/
noncomputable def JoinStepsReady.moduleCallee (ready : input.JoinStepsReady)
    {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (functionLookup : functions input.declaration.name = some input.lowered.function)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little) :
    JoinedModuleCallee input.program runtime projectionIds P primitives functions
      input.declaration :=
  ready.toCalleeEntryReady.joinStepsModuleCallee ready.toJoinStepsBody
    (extraStep := fun _ => False) (fun _ rejected => absurd rejected Bool.false_ne_true)
    (fun _ impossible => impossible.elim) (Readiness.ContextCoversGlobals.ofConstructorTags _ _)
    functionLookup literalRefinement boxIncludes constructorIncludes scalarBoxHeader setterHeader
    boxingRefinement littleEndian (by intro _ _ _ _ _ _ _ _ _ impossible; exact impossible.elim)

/--
**The body of a declaration of the join route with steps refines, as a module of one
declaration, at every runtime with the specialized-boxing and constructor layers.** For a
declaration of the join route with steps (`JoinStepsReady`) and a function map `functions` that
maps it to `input.function`, the declaration alone is a module whose body refines
(`BodiesRefine`): `bodiesRefine_of_joinedCallees` at `JoinStepsReady.moduleCallee`. Claim level
(1), for every declaration of the route.
-/
theorem JoinStepsReady.bodiesRefine (ready : input.JoinStepsReady)
    {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxIncludes : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime input.program projectionIds)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little) :
    BodiesRefine input.program runtime projectionIds [input.declaration] primitives functions :=
  bodiesRefine_of_joinedCallees fun declaration member => by
    rw [List.mem_singleton] at member
    subst member
    exact ready.moduleCallee own literalRefinement boxIncludes constructorIncludes
      scalarBoxHeader setterHeader boxingRefinement littleEndian

/--
**A declaration whose body refines as a module of one declaration refines under its closed calls,
linked with header-table functions (claim level 1).**

For an input whose `CalleeEntryReady` holds and a list `links` of extern names with Clight
functions (`Header.ExternLink`), in a runtime interface `runtime` at the projection identifiers
`projectionIds`, over every checked program `program` with the input of `input.program`
(`SameInput`): if the declaration alone is a module whose body refines for the top-half
primitives with the partial applications at the arities of the declaration and the function map
`input.linkedFunctions links` (`BodiesRefine`), then the Clight function `input.function` refines
the body with the calls of the declaration closed (`ModuleCallRefinesAt`). The primitive calls
refine over the linked map: a call of the declaration's own name is no primitive (`notExtern`),
and the calls of the linked names are linked extern steps
(`Header.callsRefine_externLinks`). For every declaration and body with no parameter of
the void type `lcVoid` (`nonvoid`): the C definition then takes every argument.
-/
theorem CalleeEntryReady.callRefines_of_bodiesRefine (ready : input.CalleeEntryReady)
    (nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {program : CheckedProgram} [same : SameInput program input.program]
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (bodies :
      BodiesRefine program runtime projectionIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links)) :
    ModuleCallRefinesAt program runtime projectionIds [input.declaration] input.function
      input.declaration input.code := by
  obtain ⟨header⟩ := input.headerCertificates.2
  have refined :=
    callsRefine_closeCalls
      (CallsRefine.or
        (CallsRefine.of_eq_none fun name _ _ _ _ primitive =>
          ite_eq_right fun same : name = input.declaration.name =>
            ready.notExtern (same ▸ Source.Model.Prim.mem_primNames primitive))
        ((Header.callsRefine_externLinks input.programCertificate program same.input_eq header
          runtime projectionIds linked ready.undeclared).mono
          fun _ _ _ _ _ call => call))
      bodies
  intro arguments state entryState result bodyState typed bound execution
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid nonvoid
  exact ClightCallRun.nonvoid typed (keep ▸ ready.parameters_length)
    (bodies (Source.Model.prims.closeCalls [input.declaration]).call
      (fun _ _ _ _ _ call => call) refined input.declaration (List.mem_singleton_self _) input.code
      ready.value input.function (input.linkedFunctions_declaration links) arguments state
      entryState result bodyState typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
        (Source.Model.prims.closeCalls [input.declaration]).call _ _ _).symm.trans bound)
      execution)

/--
**The body of a declaration of the join route with steps refines under its closed calls (claim
level 1).**

For a declaration of the join route with steps (`JoinStepsReady`), at the runtime of the closed
theorems `EndToEnd.dispatcher input.program` with its projection identifiers
`EndToEnd.dispatcherIds`, whose specialized-boxing and constructor layers are rules of the
dispatcher (`dataRuntimeIncludes_dispatcher`), and for the top-half primitives with the partial
applications at the arities of the declaration, whose literal, box and unbox steps are the
concrete relations and whose byte order is little-endian: if the header of the input has the
certificates of the specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set`
(`setterHeader`), then the Clight function `input.function` refines the body with the calls of
the declaration closed (`CallRefines`): `CalleeEntryReady.callRefines_of_bodiesRefine` at
`JoinStepsReady.bodiesRefine` with no link. For every declaration of the route.
-/
theorem JoinStepsReady.callRefines (ready : input.JoinStepsReady)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.toCalleeEntryReady.callRefines_of_bodiesRefine ready.nonvoid (links := [])
    (fun _ member => nomatch member)
    (ready.bodiesRefine (input.linkedFunctions_declaration [])
      (fun _ _ _ _ evaluation => evaluation)
      (dataRuntimeIncludes_dispatcher input.program).scalarBoxing
      (dataRuntimeIncludes_dispatcher input.program).constructor scalarBoxHeader setterHeader
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation } rfl)

/-- `JoinStepsReady.callRefines` for an input that is not `filtered` and has no inline closure:
its header is the LP64 header (`header_of_unfiltered`), which has the certificates of the
specialized boxing helpers (`boxCertificate_of_build`) and of `lean_ctor_set`
(`lp64ObjectSetHeader`). -/
theorem JoinStepsReady.callRefines_unfiltered (ready : input.JoinStepsReady)
    (unfiltered : input.filtered = false) (notInline : input.inlineClosure = false) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.callRefines
    (fun type => by
      rw [input.header_of_unfiltered unfiltered, notInline]
      exact Classical.choice
        (Clight1.ScalarBoxingHeader.boxCertificate_of_build _ _ _ type
          Config.lp64Facts.header_eq))
    (by
      rw [input.header_of_unfiltered unfiltered, notInline]
      exact Classical.choice lp64ObjectSetHeader)

end Input

end Closing

end CertiLean.EndToEnd
