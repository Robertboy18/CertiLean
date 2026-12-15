/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Check
import CertiLean.Simulation.Concrete.Jump.Edge
import CertiLean.Simulation.Concrete.Jump.Returning

/-!
# Emitted origins of function parameters and of the variables declared at the head of a body

The facts about the emitted C function of a declaration that the structural jump environment of
`Jump/Nested.lean` takes from the emitter:

* `mapM_ok_mem`: an element that a successful `List.mapM` in `Except` maps to `y` contributes `y`
  to the result list;
* `ParameterVariableData.nonempty`: dependent data aligned with a parameter list exists when it
  exists for every parameter;
* `DeclaredJoinOnSpine.declareVariables_mem`: the variable declarations that the emitter puts at
  the head of a body declare every parameter of a join declared on its emission spine;
* `EmittedFunctionSectionMember.parameterOrigin`: a non-void parameter of a declaration with a
  non-boxed entry is a parameter of the emitted C definition (`emitFunctionDefinition_parameters`);
* `CodeJoinFree.check`, `CodeJoinFree.check_sound`: a structural Bool check that a body declares
  no join, in any continuation or `cases` alternative, and its soundness;
* `JoinHistory.declares_of_lookup`: a join that the join environment of a history maps an
  identifier to is declared by the history;
* `declareVariables_let_inversion`, `declareVariables_jp_inversion`: the variable declarations of
  a `let` that is not a tail call, and of a join declaration, from those of the continuation.

All results hold for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## Emitted origins of parameters and of declared variables -/

/-- An element `x` that a successful `List.mapM` in `Except` maps to `y` contributes `y` to the
result list. -/
theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} {x : α} {y : β}
    (selected : f x = .ok y) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → x ∈ xs → y ∈ ys
  | [], _, _, member => nomatch member
  | head :: tail, ys, emission, member => by
      cases headEmission : f head with
      | error error =>
          rw [List.mapM_cons, headEmission] at emission
          cases emission
      | ok headValue =>
          cases tailEmission : tail.mapM f with
          | error error =>
              rw [List.mapM_cons, headEmission, tailEmission] at emission
              cases emission
          | ok tailValues =>
              simp only [List.mapM_cons, headEmission, tailEmission, Bind.bind, Except.bind,
                Pure.pure, Except.pure] at emission
              injection emission with ys_eq
              subst ys_eq
              rcases List.mem_cons.mp member with rfl | tailMember
              · rw [selected] at headEmission
                injection headEmission with value_eq
                subst value_eq
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (mapM_ok_mem selected tailEmission tailMember)

/-- Dependent data aligned with a parameter list exists when it exists for every parameter. -/
theorem ParameterVariableData.nonempty {VariableData : FVarId → Type} :
    ∀ {parameters : List (Param .impure)},
      (∀ parameter ∈ parameters, Nonempty (VariableData parameter.fvarId)) →
        Nonempty (ParameterVariableData VariableData parameters)
  | [], _ => ⟨.nil⟩
  | parameter :: _, data => by
      obtain ⟨head⟩ := data parameter (List.mem_cons_self ..)
      obtain ⟨tail⟩ :=
        ParameterVariableData.nonempty fun other member =>
          data other (List.mem_cons_of_mem _ member)
      exact ⟨.cons head tail⟩

/-- The variable declarations that the emitter puts at the head of `code` declare every
parameter of a join declared on the emission spine of `code`, at its emitted type. -/
theorem DeclaredJoinOnSpine.declareVariables_mem {context : Direct.Context}
    {target : FunDecl .impure} {code : Code .impure}
    (spine : DeclaredJoinOnSpine context target code) :
    ∀ {declarations : List Surface.Statement},
      Direct.declareVariables context code = .ok declarations →
        ∀ {parameter : Param .impure} {surfaceType : Surface.CType},
          parameter ∈ target.params.toList →
            Direct.ofImpureType parameter.type = .ok surfaceType →
              .declare .automatic surfaceType (Direct.binderName parameter.binderName) none ∈
                declarations := by
  induction spine with
  | head next =>
      intro declarations emission parameter surfaceType member typeEmission
      cases parameterEmission :
          target.params.toList.mapM (fun parameter => do
            return Surface.Statement.declare .automatic
              (← Direct.ofImpureType parameter.type)
              (Direct.binderName parameter.binderName) none) with
      | error error =>
          simp only [Direct.declareVariables, parameterEmission] at emission
          cases emission
      | ok parameterStatements =>
          cases restEmission : Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
              cases emission
          | ok rest =>
              simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
              injection emission with declarations_eq
              subst declarations_eq
              have selected :
                  (fun parameter : Param .impure => do
                      return Surface.Statement.declare .automatic
                        (← Direct.ofImpureType parameter.type)
                        (Direct.binderName parameter.binderName) none) parameter =
                    .ok (.declare .automatic surfaceType
                      (Direct.binderName parameter.binderName) none) := by
                dsimp only
                rw [typeEmission]
                rfl
              exact
                List.mem_append_left _
                  (mapM_ok_mem
                    (f := fun parameter : Param .impure => do
                      return Surface.Statement.declare .automatic
                        (← Direct.ofImpureType parameter.type)
                        (Direct.binderName parameter.binderName) none)
                    selected parameterEmission member)
  | joinNext declaration next _ ih =>
      intro declarations emission parameter surfaceType member typeEmission
      cases parameterEmission :
          declaration.params.toList.mapM (fun parameter => do
            return Surface.Statement.declare .automatic
              (← Direct.ofImpureType parameter.type)
              (Direct.binderName parameter.binderName) none) with
      | error error =>
          simp only [Direct.declareVariables, parameterEmission] at emission
          cases emission
      | ok parameterStatements =>
          cases restEmission : Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
              cases emission
          | ok rest =>
              simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
              injection emission with declarations_eq
              subst declarations_eq
              exact List.mem_append_right _ (ih restEmission member typeEmission)
  | letNext declaration next notTail _ ih =>
      intro declarations emission parameter surfaceType member typeEmission
      cases tailCall : Direct.isTailCall context (.let declaration next) with
      | true =>
          exact absurd tailCall notTail
      | false =>
          cases letTypeEmission : Direct.ofImpureType declaration.type with
          | error error =>
              simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
                letTypeEmission] at emission
              cases emission
          | ok letType =>
              cases restEmission : Direct.declareVariables context next with
              | error error =>
                  simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
                    letTypeEmission, restEmission] at emission
                  cases emission
              | ok rest =>
                  simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
                    letTypeEmission, restEmission] at emission
                  injection emission with declarations_eq
                  subst declarations_eq
                  exact List.mem_cons_of_mem _ (ih restEmission member typeEmission)
  | objectSetNext _ _ _ _ _ ih | usizeSetNext _ _ _ _ _ ih
  | scalarSetNext _ _ _ _ _ _ _ ih | setTagNext _ _ _ _ ih | incrementNext _ _ _ _ _ _ ih
  | decrementNext _ _ _ _ _ _ _ ih | deleteNext _ _ _ ih =>
      intro declarations emission parameter surfaceType member typeEmission
      simp only [Direct.declareVariables] at emission
      exact ih emission member typeEmission

namespace EmittedFunctionSectionMember

variable {model : ClightSemantics.Model} {resolved : Resolve.FunctionSection}
  {runtimeBoundary : Resolve.RuntimeBoundary} {directContext : Direct.Context}
  {code : Code .impure} {lowered : ToClight.LoweredFunction}
  {continuation : ClightSemantics.Continuation model}
  {emitted :
    EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
      continuation}
  {declaration : Decl .impure}

/--
**The emitted origin of a function parameter.** For the emitted function `emitted` of the
declaration `declaration` of a function section (`member`) whose entry is not boxed
(`notBoxed`), a parameter of `declaration` of a non-void type whose local the emitter resolves
to its emitted C parameter name and type (`ready`) is a parameter of the emitted C definition:
`emitFunctionDefinition_parameters` gives the emitted parameters as the `parameterToSurface`
images of the non-void parameters.
-/
theorem parameterOrigin
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    {parameter : Param .impure}
    (parameterMember : parameter ∈ declaration.params.toList)
    (nonvoid : parameter.type.isVoid = false)
    (ready : NameReadiness.ParameterResolverReady directContext parameter) :
    Nonempty (EmittedFunctionLocalOrigin directContext emitted parameter.fvarId) := by
  obtain ⟨surfaceType, parameterEmission, localEmission⟩ := ready
  have paramsNotEmpty : declaration.params.isEmpty = false := by
    cases emptyParameters : declaration.params.isEmpty with
    | false => rfl
    | true =>
        have parameters_eq : declaration.params = #[] := Array.isEmpty_iff.mp emptyParameters
        simp [parameters_eq] at parameterMember
  have definitionParameters :=
    emitFunctionDefinition_parameters member.requireFunction_eq member.active member.value_eq
      member.emission
  dsimp only at definitionParameters
  have ordinaryParameters :
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid).mapM
          Direct.parameterToSurface =
        .ok emitted.definition.parameters := by
    simpa [ConstructorCorrespondence.emitDefinitionParameters, paramsNotEmpty, notBoxed] using
      definitionParameters
  let surfaceParameter : Surface.Parameter :=
    { type := surfaceType, name := some (Direct.binderName parameter.binderName) }
  have surfaceParameterEmission :
      Direct.parameterToSurface parameter = .ok surfaceParameter := by
    have typeEmission := Direct.parameterExpression_type parameterEmission
    unfold Direct.parameterToSurface
    rw [typeEmission]
    rfl
  have filteredMember :
      parameter ∈ declaration.params.toList.filter fun parameter => !parameter.type.isVoid :=
    List.mem_filter.mpr ⟨parameterMember, by simp [nonvoid]⟩
  exact
    ⟨.parameter _ surfaceType localEmission surfaceParameter
      (mapM_ok_mem surfaceParameterEmission ordinaryParameters filteredMember) rfl rfl⟩

end EmittedFunctionSectionMember

/-! ## A checker for join-free code -/

mutual

/-- `CodeJoinFree.check code`: `code` declares no join, in any continuation or `cases`
alternative. -/
def CodeJoinFree.check : Code .impure → Bool
  | .let _ next => CodeJoinFree.check next
  | .fun _ _ _ => false
  | .jp _ _ => false
  | .jmp _ _ => true
  | .cases caseInfo => CodeJoinFree.checkCases caseInfo
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ next _ => CodeJoinFree.check next
  | .uset _ _ _ next _ => CodeJoinFree.check next
  | .sset _ _ _ _ _ next _ => CodeJoinFree.check next
  | .setTag _ _ next _ => CodeJoinFree.check next
  | .inc _ _ _ _ next _ => CodeJoinFree.check next
  | .dec _ _ _ _ _ next _ => CodeJoinFree.check next
  | .del _ next _ => CodeJoinFree.check next

/-- `CodeJoinFree.checkCases caseInfo`: every alternative of `caseInfo` is join-free. -/
def CodeJoinFree.checkCases : Cases .impure → Bool
  | .mk _ _ _ alts => CodeJoinFree.checkAlts alts

/-- `CodeJoinFree.checkAlts alts`: every alternative of the array `alts` is join-free. -/
def CodeJoinFree.checkAlts : Array (Alt .impure) → Bool
  | .mk alts => CodeJoinFree.checkAltList alts

/-- `CodeJoinFree.checkAltList alts`: every alternative of the list `alts` is join-free. -/
def CodeJoinFree.checkAltList : List (Alt .impure) → Bool
  | [] => true
  | alt :: alts => CodeJoinFree.checkAlt alt && CodeJoinFree.checkAltList alts

/-- `CodeJoinFree.checkAlt alt`: the code of the alternative `alt` is join-free. -/
def CodeJoinFree.checkAlt : Alt .impure → Bool
  | .alt _ _ code _ => CodeJoinFree.check code
  | .ctorAlt _ code _ => CodeJoinFree.check code
  | .default code => CodeJoinFree.check code

end

mutual

/-- Soundness of `CodeJoinFree.check`. -/
theorem CodeJoinFree.check_sound :
    ∀ (code : Code .impure), CodeJoinFree.check code = true → CodeJoinFree code
  | .let _ next, checked => .letDecl (CodeJoinFree.check_sound next checked)
  | .fun _ _ _, checked => by simp [CodeJoinFree.check] at checked
  | .jp _ _, checked => by simp [CodeJoinFree.check] at checked
  | .jmp _ _, _ => .jump
  | .cases caseInfo, checked => .cases (CodeJoinFree.checkCases_sound caseInfo checked)
  | .return _, _ => .returnValue
  | .unreach _, _ => .unreachable
  | .oset _ _ _ next _, checked => .objectSet (CodeJoinFree.check_sound next checked)
  | .uset _ _ _ next _, checked => .usizeSet (CodeJoinFree.check_sound next checked)
  | .sset _ _ _ _ _ next _, checked => .scalarSet (CodeJoinFree.check_sound next checked)
  | .setTag _ _ next _, checked => .setTag (CodeJoinFree.check_sound next checked)
  | .inc _ _ _ _ next _, checked => .increment (CodeJoinFree.check_sound next checked)
  | .dec _ _ _ _ _ next _, checked => .decrement (CodeJoinFree.check_sound next checked)
  | .del _ next _, checked => .delete (CodeJoinFree.check_sound next checked)

/-- Soundness of `CodeJoinFree.checkCases`. -/
theorem CodeJoinFree.checkCases_sound :
    ∀ (caseInfo : Cases .impure), CodeJoinFree.checkCases caseInfo = true →
      ∀ alt ∈ caseInfo.alts.toList, CodeJoinFree alt.getCode
  | .mk _ _ _ alts, checked => CodeJoinFree.checkAlts_sound alts checked

/-- Soundness of `CodeJoinFree.checkAlts`. -/
theorem CodeJoinFree.checkAlts_sound :
    ∀ (alts : Array (Alt .impure)), CodeJoinFree.checkAlts alts = true →
      ∀ alt ∈ alts.toList, CodeJoinFree alt.getCode
  | .mk alts, checked => CodeJoinFree.checkAltList_sound alts checked

/-- Soundness of `CodeJoinFree.checkAltList`. -/
theorem CodeJoinFree.checkAltList_sound :
    ∀ (alts : List (Alt .impure)), CodeJoinFree.checkAltList alts = true →
      ∀ alt ∈ alts, CodeJoinFree alt.getCode
  | [], _, _, member => nomatch member
  | alt :: alts, checked, selected, member => by
      simp only [CodeJoinFree.checkAltList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with selected_eq | member
      · rw [selected_eq]
        exact CodeJoinFree.checkAlt_sound alt checked.1
      · exact CodeJoinFree.checkAltList_sound alts checked.2 selected member

/-- Soundness of `CodeJoinFree.checkAlt`. -/
theorem CodeJoinFree.checkAlt_sound :
    ∀ (alt : Alt .impure), CodeJoinFree.checkAlt alt = true → CodeJoinFree alt.getCode
  | .alt _ _ code _, checked => CodeJoinFree.check_sound code checked
  | .ctorAlt _ code _, checked => CodeJoinFree.check_sound code checked
  | .default code, checked => CodeJoinFree.check_sound code checked

end

/-- A join that the join environment of a history `history` maps an identifier to is declared by
`history`: only join steps extend the join environment. -/
theorem JoinHistory.declares_of_lookup {globals : GlobalInfo} {limits : RuntimeLimits} :
    ∀ {scope : Scope} {joins : JoinEnv}
      (history : JoinHistory globals limits scope joins)
      {fvarId : FVarId} {declaration : FunDecl .impure},
      joins fvarId = some declaration →
        ∃ capture : Σ scope joins, JoinHistory globals limits scope joins,
          history.Declares capture declaration
  | _, _, .empty, _, _, found => by
      simp [JoinEnv.empty] at found
  | _, _, .addVariable history _, _, _, found =>
      JoinHistory.declares_of_lookup history found
  | _, _, .addJoin history newDeclaration _ _, fvarId, declaration, found => by
      dsimp only [JoinEnv.insert] at found
      by_cases same : (fvarId == newDeclaration.fvarId) = true
      · rw [ite_eq_left same] at found
        cases found
        exact ⟨⟨_, _, history⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rw [ite_eq_right same] at found
        obtain ⟨capture, declares⟩ := JoinHistory.declares_of_lookup history found
        exact ⟨capture, Or.inr declares⟩

/-- The variable declarations of a let declaration that is not a tail call are the declaration of
its variable at its emitted type, before the variable declarations of its continuation. -/
theorem declareVariables_let_inversion {context : Direct.Context}
    {declaration : LetDecl .impure} {next : Code .impure}
    {declarations : List Surface.Statement}
    (notTail : ¬Direct.isTailCall context (.let declaration next))
    (emission : Direct.declareVariables context (.let declaration next) = .ok declarations) :
    ∃ letType rest,
      Direct.ofImpureType declaration.type = .ok letType ∧
        Direct.declareVariables context next = .ok rest ∧
          declarations =
            .declare .automatic letType (Direct.binderName declaration.binderName) none ::
              rest := by
  cases tailCall : Direct.isTailCall context (.let declaration next) with
  | true =>
      exact absurd tailCall notTail
  | false =>
      cases letTypeEmission : Direct.ofImpureType declaration.type with
      | error error =>
          simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
            letTypeEmission] at emission
          cases emission
      | ok letType =>
          cases restEmission : Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
                letTypeEmission, restEmission] at emission
              cases emission
          | ok rest =>
              simp only [Direct.declareVariables, tailCall, Bool.false_eq_true, ↓reduceIte,
                letTypeEmission, restEmission] at emission
              injection emission with declarations_eq
              subst declarations_eq
              exact ⟨letType, rest, rfl, rfl, rfl⟩

/-- The variable declarations of a join declaration contain the variable declarations of its
continuation. -/
theorem declareVariables_jp_inversion {context : Direct.Context}
    {declaration : FunDecl .impure} {next : Code .impure}
    {declarations : List Surface.Statement}
    (emission : Direct.declareVariables context (.jp declaration next) = .ok declarations) :
    ∃ rest, Direct.declareVariables context next = .ok rest ∧
      ∀ statement ∈ rest, statement ∈ declarations := by
  cases parameterEmission :
      declaration.params.toList.mapM (fun parameter => do
        return Surface.Statement.declare .automatic
          (← Direct.ofImpureType parameter.type)
          (Direct.binderName parameter.binderName) none) with
  | error error =>
      simp only [Direct.declareVariables, parameterEmission] at emission
      cases emission
  | ok parameterStatements =>
      cases restEmission : Direct.declareVariables context next with
      | error error =>
          simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
          cases emission
      | ok rest =>
          simp only [Direct.declareVariables, parameterEmission, restEmission] at emission
          injection emission with declarations_eq
          subst declarations_eq
          exact ⟨rest, rfl, fun _ member => List.mem_append_right _ member⟩

end CertiLean.CompCert.V318.Concrete.Runtime

