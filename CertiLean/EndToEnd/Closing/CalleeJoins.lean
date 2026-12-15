/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Counted
import CertiLean.EndToEnd.Closing.JoinedCallee
import CertiLean.Simulation.Concrete.Heap.CalleeJoinsCheck

/-!
# The counted route of bodies with join points

`CalleeJoinsReady` (`Heap/CalleeJoins.lean`) certifies the counted run of a body with join
points, jumps, `if`s on a byte, and calls of other functions, scalar literals and nonpersistent
increments before them, under the empty join environment of the body. This module closes it at
the generated function of a declaration.

* `CalleeJoinsReady.partialApplicationsReady`: a ready body creates no partial application.
* `CalleeJoinsReady.selfCallsReady_of_check`: a body that `CalleeJoinsReady.check` accepts, with a
  `let` check that accepts only full applications of other functions, makes no self call.
* `CalleeJoinsReady.codeReady_of_joinLexicalCheck`: a ready body that passes
  `Closing.joinLexicalCheck` is ready (`CodeReady`); `codeReady_of_joinLexicalCheck_parameters` is
  the same from the scope of the parameters.

* `Closing.Input.ownershipHeader`: the header of an input has the ownership certificate of the
  increment declarations.

* `Closing.Input.CalleeEntryReady.joinsCountedRefines_facts`: for a declaration with the entry
  facts `CalleeEntryReady` and the facts of its callee (no self call, no partial application, a
  ready body, at most `closureMaxArgs` parameters, none void), whose body is `CalleeJoinsReady`
  over the function map of the declaration linked with header-table functions
  (`Input.linkedFunctions`), the Clight function of the declaration refines the body from every
  caller memory with `CountsReady 0` (`EntryCountedRefines` at headroom 0, claim level 1).

* `Closing.Input.CalleeEntryReady.joinsCountedRefines_linked`: the same for a body with the static
  facts `JoinStepsBody`, which give the facts of its callee.

* `Closing.Input.CalleeEntryReady.joinsCountedRefines_check`: the same at a body that the kernel
  check `CalleeJoinsReady.check` accepts with the call `let`s of `JoinCallStep.check`.

* `Closing.Input.CalleeEntryReady.joinsCountedRefines_ready`: `joinsCountedRefines_facts` at a body
  that `CalleeJoinsReady.check` accepts with the call `let`s of `JoinCallStep.check` and that is
  ready (`CodeReady`), without `JoinBodyReady.check`, so with increments at `counted = true`.

* `Closing.Input.CalleeEntryReady.joinsCountedRefines_lexical`: the same at a body that passes
  `Closing.joinLexicalCheck` from its parameters, in place of `CodeReady`.

* `Closing.Input.calleeJoinsBodyWith` and `Closing.Input.CalleeEntryReady.joinsCountedRefines_profile`:
  the Boolean check of such a body at `counted = true` over the arities `lineArity`, and the
  closing theorem at it.
-/

/-! ## Self calls and partial applications of ready bodies -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.CalleeJoinsReady

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {program : CheckedProgram} {primitives : CertiLean.Runtime.Primitives}
  {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
  {directContext : Direct.Context} {function : Clight.Function} {counted : Bool}

/-- A `CalleeJoinsReady` body creates no partial application and has no function-local
partial-application obligation: its `let`s are scalar literals and full applications, and its
other nodes are join declarations, jumps, increments, returns, `unreach` and `cases` blocks of
such codes. For every ready body. -/
theorem partialApplicationsReady {free : Bool} {env : JoinEnv} {code : Code .impure}
    (ready :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        code) :
    (∀ {model : ClightSemantics.Model} {context : Direct.Context}
        {clightContext : ToClight.Context},
        Nonempty (PartialApplicationReadiness.CodeReady model context clightContext code)) ∧
      ∀ {context : Direct.Context} {clightContext : ToClight.Context}
        {caller : Clight.Function},
        Nonempty
          (PartialApplicationLocalReadiness.CodeReady context clightContext caller code) := by
  induction ready with
  | «return» => exact ⟨⟨.return⟩, ⟨.return⟩⟩
  | unreachable => exact ⟨⟨.unreachable⟩, ⟨.unreachable⟩⟩
  | jmp => exact ⟨⟨.jump⟩, ⟨.jump⟩⟩
  | jp _ _ _ body next =>
      exact ⟨Nonempty.elim body.1 fun body =>
          Nonempty.elim next.1 fun next => ⟨.joinPoint body next⟩,
        Nonempty.elim body.2 fun body =>
          Nonempty.elim next.2 fun next => ⟨.joinPoint body next⟩⟩
  | call call _ _ _ _ _ next | externCall call _ _ _ _ _ _ next =>
      exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [call.value_eq]; exact ()) rest⟩,
        Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [call.value_eq]; exact ()) rest⟩⟩
  | scalarLiteral valueShape _ _ next =>
      exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩,
        Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩⟩
  | inc _ _ _ next =>
      exact ⟨Nonempty.elim next.1 fun rest => ⟨.increment rest⟩,
        Nonempty.elim next.2 fun rest => ⟨.increment rest⟩⟩
  | scalarIf _ _ _ arms =>
      exact ⟨Nonempty.elim (CasesLineReady.altsPartialApplicationsReady fun alternative member =>
            (arms alternative member).1) fun alternatives => ⟨.cases alternatives⟩,
        Nonempty.elim (CasesLineReady.altsLocalPartialApplicationsReady fun alternative member =>
            (arms alternative member).2) fun alternatives => ⟨.cases alternatives⟩⟩

variable {step : LetDecl .impure → Bool} {currentFunction : Name}
  {currentParameters : List (Param .impure)}

mutual

/-- A code that `checkAt step directContext counted free joins` accepts makes no self call of
`currentFunction`, when every `let` that `step` accepts is a full application of another function
(`stepShape`), as every `let` that `JoinCallStep.check` accepts is (`JoinCallStep.fap`). For every
code, `let` check and join list. -/
theorem checkAt_selfCallsReady
    (stepShape : ∀ declaration, step declaration = true →
      ∃ name arguments, declaration.value = .fap name arguments ∧ name ≠ currentFunction) :
    ∀ (free : Bool) (joins : List (FunDecl .impure)) (code : Code .impure),
      checkAt step directContext counted free joins code = true →
        Readiness.CodeSelfCallsReady currentFunction currentParameters code
  | _, _, .return _, _ => .return
  | _, _, .unreach _, _ => .unreachable
  | _, _, .jmp _ _, _ => .jump
  | _, joins, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked => by
      simp only [checkAt, Bool.and_eq_true] at checked
      exact .joinPoint (checkAt_selfCallsReady stepShape _ joins value checked.1.2)
        (checkAt_selfCallsReady stepShape false
          (⟨fvarId, binderName, params, type, value⟩ :: joins) next checked.2)
  | free, joins, .let declaration next, checked => by
      simp only [checkAt, Bool.and_eq_true, Bool.or_eq_true] at checked
      obtain ⟨literal | called, rest⟩ := checked
      · obtain ⟨_, valueShape, _⟩ := JoinBodyReady.scalarLiteralValue_sound literal
        exact .letDecl (by rw [valueShape]; trivial)
          (checkAt_selfCallsReady stepShape free joins next rest)
      · obtain ⟨_, _, valueShape, different⟩ := stepShape _ called
        exact .letDecl (by rw [valueShape]; exact fun same => absurd same different)
          (checkAt_selfCallsReady stepShape free joins next rest)
  | free, joins, .inc _ _ _ _ next _, checked => by
      simp only [checkAt, Bool.and_eq_true] at checked
      exact .increment (checkAt_selfCallsReady stepShape free joins next checked.2)
  | _, joins, .cases ⟨_, _, _, ⟨alternatives⟩⟩, checked => by
      simp only [checkAt, Bool.and_eq_true] at checked
      exact .cases fun alternative member => CasesLineReady.altSelfCallsReady
        (checkAltsAt_selfCallsReady stepShape joins alternatives checked.2 alternative member)
  | _, _, .fun _ _ _, checked => by simp [checkAt] at checked
  | _, _, .oset _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .uset _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .sset _ _ _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .setTag _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .dec _ _ _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .del _ _ _, checked => by simp [checkAt] at checked

/-- Every alternative that `checkAltsAt step directContext counted joins` accepts makes no self
call of `currentFunction`, under `stepShape` of `checkAt_selfCallsReady`. -/
theorem checkAltsAt_selfCallsReady
    (stepShape : ∀ declaration, step declaration = true →
      ∃ name arguments, declaration.value = .fap name arguments ∧ name ≠ currentFunction) :
    ∀ (joins : List (FunDecl .impure)) (alternatives : List (Alt .impure)),
      checkAltsAt step directContext counted joins alternatives = true →
        ∀ alternative ∈ alternatives,
          Readiness.CodeSelfCallsReady currentFunction currentParameters alternative.getCode
  | _, [], _, _, member => nomatch member
  | joins, .alt _ _ code _ :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_selfCallsReady stepShape true joins code checked.1
      · exact checkAltsAt_selfCallsReady stepShape joins alternatives checked.2 selected member
  | joins, .ctorAlt _ code _ :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_selfCallsReady stepShape true joins code checked.1
      · exact checkAltsAt_selfCallsReady stepShape joins alternatives checked.2 selected member
  | joins, .default code :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_selfCallsReady stepShape true joins code checked.1
      · exact checkAltsAt_selfCallsReady stepShape joins alternatives checked.2 selected member

end

/-- A code that `check step directContext counted` accepts makes no self call of
`currentFunction`, under `stepShape` of `checkAt_selfCallsReady`. -/
theorem selfCallsReady_of_check
    (stepShape : ∀ declaration, step declaration = true →
      ∃ name arguments, declaration.value = .fap name arguments ∧ name ≠ currentFunction)
    {code : Code .impure} (checked : check step directContext counted code = true) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code :=
  checkAt_selfCallsReady stepShape _ [] code checked

/-- `Closing.joinLexicalCheck` is sound for `CalleeJoinsReady` bodies: from a scope whose used
variables are in `seen`, which binds the variables of `bound` and declares the join points of
`joins` with their arities, a ready body that passes the check over `functionArity` is ready
(`CodeReady`) with the tags of `root` and the arities `functionArity`. For every ready body. -/
theorem codeReady_of_joinLexicalCheck {root : Code .impure} {functionArity : Name → Option Nat}
    {free : Bool} {env : JoinEnv} {code : Code .impure}
    (ready :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        code) :
    ∀ {scope : Scope} {seen bound : List FVarId} {joins : List (FVarId × Nat)},
      (∀ fvarId, scope.used fvarId → fvarId ∈ seen) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      (∀ join ∈ joins, scope.joins join.1 join.2) →
      Closing.joinLexicalCheck root functionArity seen bound joins code = true →
      CodeReady (bodyGlobals root functionArity) RuntimeLimits.lean64 scope code := by
  induction ready with
  | «return» fvarId =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Utf8.FVarId.contains_bytesBEq] at checked
      exact .return (variables _ (List.contains_iff_mem.mp checked))
  | unreachable => exact fun _ _ _ _ => .unreachable
  | jmp arguments _ =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Bool.and_eq_true] at checked
      exact .jump (Closing.joins_of_joinDeclared (holds := scope.joins) joinsHold checked.1)
        (argsReady_of_argumentsCheck variables checked.2)
  | @jp _ declaration _ _ _ _ _ bodyIH nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      obtain ⟨fvarId, binderName, parameters, type, value⟩ := declaration
      simp only [Closing.joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, parametersChecked⟩, bodyChecked⟩, nextChecked⟩ := checked
      obtain ⟨parametersFresh, parametersDistinct, -⟩ :=
        Closing.paramsReady_of_joinParamsCheck (scope := scope) (joinId := fvarId)
          (seen := fvarId :: seen)
          (fun other usedVariable => List.mem_cons_of_mem _ (used other usedVariable))
          List.mem_cons_self parametersChecked
      refine .joinPoint
        (fun usedJoin => Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedJoin)))
        parametersFresh parametersDistinct ?_ ?_
      · refine bodyIH ?_ ?_ ?_ bodyChecked
        · intro other usedVariable
          rcases Scope.addParams_used usedVariable with member | usedBefore
          · exact List.mem_append_left _ member
          · exact List.mem_append_right _ (used _ usedBefore)
        · intro other member
          rcases List.mem_append.mp member with member | member
          · exact Scope.addParams_variables (.inl member)
          · exact Scope.addParams_variables (.inr (variables _ member))
        · intro join member
          rw [Scope.addParams_joins]
          exact joinsHold join member
      · refine nextIH ?_ variables ?_ nextChecked
        · intro other usedVariable
          rcases usedVariable with rfl | usedBefore
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (used _ usedBefore)
        · intro join member
          rcases List.mem_cons.mp member with rfl | member
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (joinsHold join member)
  | call call _ _ _ _ _ nextIH | externCall call _ _ _ _ _ _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, -⟩, valueChecked⟩, nextChecked⟩ := checked
      rw [call.value_eq] at valueChecked
      simp only [Closing.joinStepValueCheck, Bool.and_eq_true, decide_eq_true_eq] at valueChecked
      refine .letDecl (by rw [call.value_eq]; exact
          ⟨valueChecked.1, argsReady_of_argumentsCheck variables valueChecked.2⟩)
        (fun usedFresh =>
          Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedFresh))) ?_
      refine nextIH ?_ ?_ joinsHold nextChecked
      · intro other usedVariable
        rcases usedVariable with rfl | usedBefore
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (used _ usedBefore)
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr (variables _ member)
  | scalarLiteral valueShape _ _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, typed⟩, -⟩, nextChecked⟩ := checked
      refine .letDecl (by rw [valueShape]; exact literalTypeReady_of_literalTyped valueShape typed)
        (fun usedFresh =>
          Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedFresh))) ?_
      refine nextIH ?_ ?_ joinsHold nextChecked
      · intro other usedVariable
        rcases usedVariable with rfl | usedBefore
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (used _ usedBefore)
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr (variables _ member)
  | inc _ _ _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Bool.and_eq_true, Utf8.FVarId.contains_bytesBEq]
        at checked
      exact .increment (variables _ (List.contains_iff_mem.mp checked.1))
        (nextIH used variables joinsHold checked.2)
  | scalarIf _ _ _ armsIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [Closing.joinLexicalCheck, Closing.joinLexicalCheckAlternatives, Bool.and_eq_true,
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨discriminantBound, casesChecked⟩, alternativesChecked⟩ := checked
      refine .cases (variables _ (List.contains_iff_mem.mp discriminantBound))
        (casesReady_of_casesCheck (casesCheck_of_casesCheckBody casesChecked)) ?_
      intro alternative member
      have alternativeChecked :=
        Closing.joinLexicalCheckAlternativeList_of_mem alternativesChecked _ member
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info code =>
          simp only [Closing.joinLexicalCheckAlternative, Bool.and_eq_true] at alternativeChecked
          exact .constructor (ctorReady_of_ctorCheck alternativeChecked.1)
            (armsIH _ member used variables joinsHold alternativeChecked.2)
      | default code =>
          simp only [Closing.joinLexicalCheckAlternative] at alternativeChecked
          exact .default (armsIH _ member used variables joinsHold alternativeChecked)

/-- A ready body that passes `Closing.joinLexicalCheck` over `functionArity` from its parameters
is ready (`CodeReady`) from the scope of its parameters. For every ready body. -/
theorem codeReady_of_joinLexicalCheck_parameters {root : Code .impure}
    {functionArity : Name → Option Nat} {free : Bool} {env : JoinEnv} {code : Code .impure}
    (ready :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        code)
    {parameters : List (Param .impure)}
    (checked :
      Closing.joinLexicalCheck root functionArity (parameters.map (·.fvarId))
        (parameters.map (·.fvarId)) [] code = true) :
    CodeReady (bodyGlobals root functionArity) RuntimeLimits.lean64
      (Scope.empty.addParams parameters) code :=
  codeReady_of_joinLexicalCheck ready (seen := parameters.map (·.fvarId))
    (bound := parameters.map (·.fvarId)) (joins := [])
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))
    (fun _ member => nomatch member)
    checked

end CertiLean.CompCert.V318.Concrete.Runtime.CalleeJoinsReady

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
The header `input.header` has the ownership certificate of `lean_inc`, `lean_inc_ref`,
`lean_inc_n` and `lean_inc_ref_n`: that of the header of `Config.lp64WithFacts input.inlineClosure`
(`EndToEnd.lp64OwnershipHeader`, `EndToEnd.inlineOwnershipHeader`), moved to its filtered header
(`withoutDefined`), which keeps the four names since the lowered definitions define no header
declaration outside `definableHeaderNames` (`input.definable`).
-/
theorem ownershipHeader (input : Input) :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context input.header) := by
  have keep := fun (name : String) (fresh : name ∉ definableHeaderNames) =>
    Program.HeaderBoundary.keeps_of_definesOnly LP64ClightContext.sourceIdentifiersInjective
      input.definable fresh
  have base : ∀ inlineClosure : Bool,
      Nonempty
        (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          (Config.lp64WithFacts inlineClosure).header)
    | false => lp64OwnershipHeader
    | true => inlineOwnershipHeader Config.lp64InlineClosureFacts.header_eq
  obtain ⟨certificate⟩ := base input.inlineClosure
  rw [← input.header_eq]
  exact ⟨certificate.withoutDefined (keep _ (by decide)) (keep _ (by decide))
    (keep _ (by decide)) (keep _ (by decide))⟩

/--
**The counted route of a body with join points from the facts of its callee, for all programs.**

For an input whose `CalleeEntryReady` holds, whose body makes no self call (`selfCallsReady`), has
no function-local partial-application obligation (`localsReady`) and is ready (`codeReady`) with
globals `bodyGlobals` that the emitter context covers (`globalsCovered`), whose declaration has at
most `closureMaxArgs` parameters (`unboxed`), none of the void type (`nonvoid`), and a list `links`
of extern names with Clight functions (`Header.ExternLink`): if the body is `CalleeJoinsReady`
under the empty join environment over the declaration alone as the module and the function map
`input.linkedFunctions links` and the top-half primitives with the partial applications at the
arities `globals`, for either value of `counted` and `free`, then the Clight function
`input.function` refines the body from every caller memory with `CountsReady 0`
(`EntryCountedRefines` at headroom 0 and `globals`). The calls of the body are primitive calls
(`Source.closedCall_prim`), and those of the linked names are counted runs at headroom 0 that keep
the counts of the caller (`Header.countedCallsRefine_externLinks`); the literals are those of the
top-half primitives (`prims_withPartialApply_literalRefinement`), and the increments, at headroom 0,
ask no room and use the reference-count layer of `EndToEnd.dispatcher input.program` and the
ownership header of the input (`ownershipHeader`); the body runs by
`CalleeJoinsReady.countedClightCallReturn` at the callee `CalleeEntryReady.joinedCallee` of these
facts.
-/
theorem CalleeEntryReady.joinsCountedRefines_facts (ready : input.CalleeEntryReady)
    (selfCallsReady :
      Readiness.CodeSelfCallsReady input.directContext.currentFunction
        input.directContext.currentParameters.toList input.code)
    (localsReady :
      PartialApplicationLocalReadiness.Environment input.directContext
        LP64ClightContext.context input.lowered.function JoinEnv.empty input.code)
    (bodyGlobals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals input.directContext bodyGlobals)
    (codeReady :
      CodeReady bodyGlobals RuntimeLimits.lean64
        (Scope.empty.addParams
          (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
        input.code)
    (unboxed :
      input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs)
    (nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted free : Bool}
    (joins :
      CalleeJoinsReady input.program (Source.Model.prims.withPartialApply globals)
        [input.declaration] (input.linkedFunctions links) input.directContext input.function
        counted free JoinEnv.empty input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  obtain ⟨header⟩ := input.headerCertificates.2
  have refined :
      CountedCallsRefine input.program (dispatcher input.program) dispatcherIds
        [input.declaration] (input.linkedFunctions links) 0
        (Source.Model.prims.withPartialApply globals).call :=
    Header.countedCallsRefine_externLinks input.programCertificate input.program rfl header
      (dispatcher input.program) dispatcherIds linked ready.undeclared
      (fun _ _ _ _ _ call => call) fun name _ _ _ _ primitive =>
        ite_eq_right fun same : name = input.declaration.name =>
          ready.notExtern (same ▸ Source.Model.Prim.mem_primNames primitive)
  let callee := ready.joinedCallee selfCallsReady localsReady bodyGlobals globalsCovered codeReady
    input.program (dispatcher input.program)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program (dispatcher input.program))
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
  intro arguments state entryState result bodyState typed bound execution
  rw [show nonvoidEntries input.declaration.params.toList arguments = arguments from
    nonvoidEntries_of_nonvoid nonvoid]
  exact (CalleeJoinsReady.countedClightCallReturn callee rfl
    (fun _ _ _ _ _ call => Source.closedCall_prim call) (certified := input.programCertificate)
    (primitives := Source.Model.prims.withPartialApply globals) refined (Nat.le_refl 0)
    (fun _ => rfl) ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (prims_withPartialApply_literalRefinement globals)
    (fun _ => ⟨(dataRuntimeIncludes_dispatcher input.program).refCount, input.ownershipHeader⟩)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr unboxed boxed.1) nonvoid)
    joins typed bound execution).callRun.entryCountedCallRun


/--
**A body with join points and calls refines from callers with the counts (claim level 1), for all
programs.**

For an input whose `CalleeEntryReady` holds, whose body `input.code` has the static facts
`JoinStepsBody extraCheck functionArity` (the join points, jumps, parameters and `let`s that
`CalleeEntryReady.joinStepsCallee` asks, with the `let`s of `extraCheck` full applications of
functions other than the current one, projections, unboxings or field reads by `extraShape`, and the
globals of `functionArity` covered by the emitter context), and a list `links` of extern names with
Clight functions (`Header.ExternLink`): if the body is `CalleeJoinsReady` under the empty join
environment over the declaration alone as the module and the function map `input.linkedFunctions
links` and the top-half primitives with the partial applications at the arities `globals`, for
either value of `counted` and `free`, then the Clight function `input.function` refines the body
from every caller memory with `CountsReady 0` (`EntryCountedRefines` at headroom 0 and `globals`):
`CalleeEntryReady.joinsCountedRefines_facts` at the facts of the body from `JoinBodyReady.check`
(`selfCallsReady_of_joinBodyReady`, `partialApplicationsReady_of_joinBodyReady`) and from
`joinLexicalCheck` (`codeReady_of_joinLexicalCheck_parameters`), those of
`CalleeEntryReady.joinStepsCallee`.
-/
theorem CalleeEntryReady.joinsCountedRefines_linked (ready : input.CalleeEntryReady)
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
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted free : Bool}
    (joins :
      CalleeJoinsReady input.program (Source.Model.prims.withPartialApply globals)
        [input.declaration] (input.linkedFunctions links) input.directContext input.function
        counted free JoinEnv.empty input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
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
  ready.joinsCountedRefines_facts (selfCallsReady_of_joinBodyReady bodyReady steps)
    (PartialApplicationLocalReadiness.Environment.empty
      (partialApplicationsReady_of_joinBodyReady bodyReady shapes).2)
    (bodyGlobals (joinTagRoot input.code) functionArity) covered
    ((filter_nonvoid_of_nonvoid body.nonvoid).symm ▸
      codeReady_of_joinLexicalCheck_parameters bodyReady shapes body.lexical)
    body.unboxed body.nonvoid links linked joins

/--
`CalleeEntryReady.joinsCountedRefines_linked` at a body that `CalleeJoinsReady.check` accepts, for
either value of `counted`, with the call `let`s that `JoinCallStep.check` accepts under a profile
`profile` at the top-half primitives with the partial applications at the arities `globals` and a
call table `module` over the function map `input.linkedFunctions links`
(`CalleeJoinsReady.of_check`, `JoinCallStep.check_sound`): the Clight function `input.function`
refines the body from every caller memory with `CountsReady 0` (`EntryCountedRefines` at headroom
0 and `globals`, claim level 1). For every such input, list of links, profile, call table and body.
-/
theorem CalleeEntryReady.joinsCountedRefines_check (ready : input.CalleeEntryReady)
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
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule input.program (input.linkedFunctions links)) {counted : Bool}
    (checked :
      CalleeJoinsReady.check
          (JoinCallStep.check profile module [input.declaration] input.directContext
            input.function)
          input.directContext counted input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.joinsCountedRefines_linked body extraSound extraShape covered links linked
    (CalleeJoinsReady.of_check (fun _ called => JoinCallStep.check_sound called) checked)

/--
`CalleeEntryReady.joinsCountedRefines_facts` at a body that `CalleeJoinsReady.check` accepts, for
either value of `counted`, with the call `let`s that `JoinCallStep.check` accepts under a profile
`profile` at the top-half primitives with the partial applications at the arities `globals` and a
call table `module` over the function map `input.linkedFunctions links`: such a body is
`CalleeJoinsReady` (`CalleeJoinsReady.of_check`), makes no self call
(`CalleeJoinsReady.selfCallsReady_of_check`, as a call `let` of `JoinCallStep` calls another
function, `JoinCallStep.fap`) and creates no partial application
(`CalleeJoinsReady.partialApplicationsReady`). So when the body is also ready (`codeReady`) with
globals `bodyGlobals` that the emitter context covers (`globalsCovered`) and the declaration has at
most `closureMaxArgs` parameters (`unboxed`), none of the void type (`nonvoid`), the Clight
function `input.function` refines the body from every caller memory with `CountsReady 0`
(`EntryCountedRefines` at headroom 0 and `globals`, claim level 1). Unlike
`CalleeEntryReady.joinsCountedRefines_check`, the body need not pass `JoinBodyReady.check`, so it
may increment (at `counted = true`). For every such input, list of links, profile, call table and
body.
-/
theorem CalleeEntryReady.joinsCountedRefines_ready (ready : input.CalleeEntryReady)
    (bodyGlobals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals input.directContext bodyGlobals)
    (codeReady :
      CodeReady bodyGlobals RuntimeLimits.lean64 (Scope.empty.addParams input.parameters)
        input.code)
    (unboxed :
      input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs)
    (nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule input.program (input.linkedFunctions links)) {counted : Bool}
    (checked :
      CalleeJoinsReady.check
          (JoinCallStep.check profile module [input.declaration] input.directContext
            input.function)
          input.directContext counted input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  have joins := CalleeJoinsReady.of_check (fun _ called => JoinCallStep.check_sound called) checked
  ready.joinsCountedRefines_facts
    (CalleeJoinsReady.selfCallsReady_of_check
      (fun _ called => (JoinCallStep.check_sound called).fap) checked)
    (PartialApplicationLocalReadiness.Environment.empty
      (CalleeJoinsReady.partialApplicationsReady joins).2)
    bodyGlobals globalsCovered ((filter_nonvoid_of_nonvoid nonvoid).symm ▸ codeReady) unboxed
    nonvoid links linked joins

/-- `joinsCountedRefines_ready` at a body that passes `Closing.joinLexicalCheck` over
`functionArity` from its parameters, with the globals of the constructor tags of the body
(`bodyGlobals (joinTagRoot input.code) functionArity`) covered by the emitter context: every
premise past the entry facts is a kernel check or a fact of the header. For every declaration. -/
theorem CalleeEntryReady.joinsCountedRefines_lexical (ready : input.CalleeEntryReady)
    {functionArity : Name → Option Nat}
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    (lexical :
      joinLexicalCheck (joinTagRoot input.code) functionArity (input.parameters.map (·.fvarId))
        (input.parameters.map (·.fvarId)) [] input.code = true)
    (unboxed :
      input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs)
    (nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule input.program (input.linkedFunctions links)) {counted : Bool}
    (checked :
      CalleeJoinsReady.check
          (JoinCallStep.check profile module [input.declaration] input.directContext
            input.function)
          input.directContext counted input.code = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.joinsCountedRefines_ready _ covered
    (CalleeJoinsReady.codeReady_of_joinLexicalCheck_parameters
      (CalleeJoinsReady.of_check (fun _ called => JoinCallStep.check_sound called) checked)
      lexical)
    unboxed nonvoid links linked profile module checked

variable (input) in
/-- The Boolean check of a body on the counted route with join points, which the kernel
evaluates: `CalleeJoinsReady.check` with the call `let`s of `JoinCallStep.check profile module` at
`counted = true`, `joinLexicalCheck` over `lineArity` from the parameters, `unboxedCheck` and
`nonvoidCheck`. -/
noncomputable def calleeJoinsBodyWith {globals : GlobalInfo} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {functions : Name → Option Clight.Function}
    (profile :
      BodyProfile input.program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule input.program functions) : Bool :=
  CalleeJoinsReady.check
      (JoinCallStep.check profile module [input.declaration] input.directContext input.function)
      input.directContext true input.code &&
    joinLexicalCheck (joinTagRoot input.code) (lineArity input.directContext)
      (input.parameters.map (·.fvarId)) (input.parameters.map (·.fvarId)) [] input.code &&
    input.unboxedCheck && input.nonvoidCheck

/-- `joinsCountedRefines_lexical` at a body that `calleeJoinsBodyWith` accepts, at the call
table of the declaration linked with header-table functions: the Clight function of the
declaration refines the body from every caller memory with `CountsReady 0`, with one kernel
evaluation past the entry facts. For every declaration, profile and call table. -/
theorem CalleeEntryReady.joinsCountedRefines_profile (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule input.program (input.linkedFunctions links))
    (checked : input.calleeJoinsBodyWith profile module = true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  simp only [calleeJoinsBodyWith, unboxedCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨joins, lexical⟩, unboxed⟩, nonvoid⟩ := checked
  exact ready.joinsCountedRefines_lexical (contextCoversGlobals_of_functionArity rfl) lexical
    (of_decide_eq_true unboxed) (nonvoid_of_nonvoidCheck nonvoid) links linked profile module joins

end Input

end Closing

end CertiLean.EndToEnd
