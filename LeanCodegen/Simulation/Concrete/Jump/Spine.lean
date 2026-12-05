/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Jump.Edge

/-!
# The structural jump environment of the joins of a lexical spine

`JumpStructuralEnvironment` (`Jump/Edge.lean`) asks, for every join selected at
a jump of one generated function, for the structural setup of the jump: the label of the join,
the placement of its lowered body and the generated locals of its captured history. For an
emitted function `emitted` of a certified function section (`EmittedFunctionSectionMember`),
`AllocationJumpStructuralSetup.ofSectionMember` builds that setup from three compiler
facts about the selected join: the join is declared on the emission spine of the body
(`DeclaredJoinOnSpine`, which `EmittedFunctionStartPlacement.declaredJoinCorePlacement` turns
into the core placement of its label), the locals of its captured history and its parameters
have emitted origins, and so do the parameters of the joins visible at its declaration.

* `EmittedFunctionSpineJoinOrigins emitted root`: those three facts for every join that the
  lexical history at a point of the spine at `root` declares;
* `EmittedFunctionJoinParameterOrigins.empty`: the parameter origins of the joins visible in the
  empty join environment, of which there are none;
* `EmittedFunctionSpineJoinOrigins.ofSingleJoin`: the spine join origins of a function whose body
  is one join declaration with a join-free body and continuation, from the emitted origins of
  the function parameters and the join parameters alone;
* `EmittedFunctionSectionMember.parameterOrigin`: a non-void parameter of a declaration with a
  non-boxed entry is a parameter of the emitted C definition (`emitFunctionDefinition_parameters`);
* `EmittedFunctionSectionMember.joinParameterOrigin`: a parameter of a join on the emission spine
  is declared at the head of the emitted body (`DeclaredJoinOnSpine.declareVariables_mem`);
* `DeclaredJoinOnSpine.parametersResolverReady`: the resolver agreement of the parameters of a
  spine join, from the emitted-name readiness `CodeCNamesReady` of the body;
* `EmittedFunctionSpineJoinOrigins.ofCertifiedSingleJoin`: the spine join origins of a certified
  function whose body is one join declaration, with every origin derived from the function
  section certificate under the checks that the entry is not boxed and the parameters are not
  void;
* `CodeJoinsOnSpine.check`, `CodeJoinsOnSpine.check_sound`: a structural Bool check of
  `CodeJoinsOnSpine`, with `CodeJoinFree.check` for the join-free parts, and its soundness;
* `CodeJoinsOnSpine`, `LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine`: if every join of the
  root body lies on its emission spine, every join declared along the lexical spine is declared
  on the emission spine (`DeclaredJoinOnSpine`), for any number of joins;
* `JoinHistory.declares_of_lookup`,
  `EmittedFunctionSectionMember.joinParameterOrigins_of_joinsOnSpine`: the parameters of the
  joins visible at a spine point are declared at the head of the emitted body;
* `EmittedFunctionSectionMember.variableOrigins_of_joinsOnSpine`: the locals of the history at a
  spine join are function parameters or let variables declared at the head of the emitted body;
* `EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine`: the spine join origins of a
  certified function whose joins are on the emission spine, for any number of joins, under the
  checks that the entry is not boxed and the parameters are not void;
* `JumpStructuralEnvironment.ofSpineJoinOrigins`: the structural jump
  environment of the generated function at the root `root`, from the function section
  certificate, the section member and `EmittedFunctionSpineJoinOrigins`.

So the structural environment of a generated function reduces to the emission-spine position
and the emitted origins of its joins.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
`EmittedFunctionSpineJoinOrigins emitted root`: every join `declaration` that the lexical history
`history` at a point `current` of the spine at `root` declares, with the captured history
`capture`, is declared on the emission spine of the body `code` of `emitted`
(`DeclaredJoinOnSpine`); the locals of `capture` and the parameters of `declaration` have emitted
origins in `emitted` (a C parameter, an outer declaration or a declaration of the body); and so
do the parameters of the joins visible in the scope and join environment of `capture`.
-/
structure EmittedFunctionSpineJoinOrigins
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation)
    (root : LexicalRoot) : Prop where
  /-- The spine position and the emitted origins of every join declared along the spine. -/
  declares :
    ∀ {globals : GlobalInfo} {limits : RuntimeLimits} {scope : Scope} {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins} {current : Code .impure}
      {capture : Σ scope joins, JoinHistory globals limits scope joins}
      {declaration : FunDecl .impure},
      LexicalSpine (some root) history current →
        history.Declares capture declaration →
          DeclaredJoinOnSpine directContext declaration code ∧
            Nonempty
              (VariableHistory (EmittedFunctionLocalOrigin directContext emitted)
                (capture.2.2.addParams declaration.params.toList)) ∧
            Nonempty
              (EmittedFunctionJoinParameterOrigins directContext emitted capture.1 capture.2.1)

/--
The parameters of the joins visible in the empty join environment have emitted origins in
every emitted function `emitted`, at every scope: no join is visible.
-/
def EmittedFunctionJoinParameterOrigins.empty
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    (scope : Scope) :
    EmittedFunctionJoinParameterOrigins directContext emitted scope JoinEnv.empty :=
  fun _ found => by cases found

/--
**The spine join origins of a function whose body is one join declaration.** If the body of the
root `root`, which is the code of the emitted function `emitted`, is the declaration of the join
`declaration` before `next`, and neither `next` nor the join body declares a join, then the only
join declared along the spine is `declaration`, captured with the parameters of `root`
(`LexicalSpine.declares_eq_of_singleJoin`). It heads the emitted body
(`DeclaredJoinOnSpine.head`), no join is visible at its declaration, and `captureOrigins` gives
the emitted origins of the function parameters and of the parameters of `declaration`.
-/
theorem EmittedFunctionSpineJoinOrigins.ofSingleJoin
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    (emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation)
    {declaration : FunDecl .impure}
    {next : Code .impure}
    (body_eq : root.body = .jp declaration next)
    (nextJoinFree : CodeJoinFree next)
    (valueJoinFree : CodeJoinFree declaration.value)
    (captureOrigins :
      ∀ {globals : GlobalInfo} {limits : RuntimeLimits},
        VariableHistory (EmittedFunctionLocalOrigin directContext emitted)
          (((JoinHistory.empty (globals := globals) (limits := limits)).addParams
              root.parameters).addParams declaration.params.toList)) :
    EmittedFunctionSpineJoinOrigins emitted root where
  declares spine declared := by
    obtain ⟨rfl, rfl⟩ :=
      LexicalSpine.declares_eq_of_singleJoin body_eq nextJoinFree valueJoinFree spine declared
    refine ⟨?_, ⟨captureOrigins⟩, ⟨EmittedFunctionJoinParameterOrigins.empty emitted _⟩⟩
    rw [body_eq]
    exact .head next

/-! ## Emitted origins from the function section certificate -/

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

/-- The parameters of a join declared on the emission spine of `code` have the resolver
agreement that the emitted-name readiness `CodeCNamesReady` of `code` records at its
declaration. -/
theorem DeclaredJoinOnSpine.parametersResolverReady {context : Direct.Context}
    {target : FunDecl .impure} {code : Code .impure}
    (spine : DeclaredJoinOnSpine context target code)
    (ready : NameReadiness.CodeCNamesReady context code) :
    NameReadiness.JoinParametersResolverReady context target.params.toList := by
  induction spine with
  | head =>
      cases ready
      assumption
  | joinNext _ _ _ ih | letNext _ _ _ _ ih | objectSetNext _ _ _ _ _ ih
  | usizeSetNext _ _ _ _ _ ih | scalarSetNext _ _ _ _ _ _ _ ih | setTagNext _ _ _ _ ih
  | incrementNext _ _ _ _ _ _ ih | decrementNext _ _ _ _ _ _ _ ih | deleteNext _ _ _ ih =>
      cases ready
      exact ih (by assumption)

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

/-- A successful emission of `code` declares its variables successfully. -/
theorem declareVariables_ok_of_emitCode {context : Direct.Context} {code : Code .impure}
    {body : Surface.Statement} (emission : Direct.emitCode context code = .ok body) :
    ∃ declarations, Direct.declareVariables context code = .ok declarations := by
  simp only [Direct.emitCode] at emission
  cases declarationsEmission : Direct.declareVariables context code with
  | error error =>
      rw [declarationsEmission] at emission
      cases emission
  | ok declarations =>
      exact ⟨declarations, rfl⟩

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

/--
**The emitted origin of a spine join parameter.** A parameter of a join `target` declared on the
emission spine of the body `code` of `emitted`, whose local the emitter resolves to its emitted
name and type (`ready`), is declared by the variable declarations that the emitter puts at the
head of `code` (`DeclaredJoinOnSpine.declareVariables_mem`).
-/
theorem joinParameterOrigin
    {target : FunDecl .impure}
    (spine : DeclaredJoinOnSpine directContext target code)
    {parameter : Param .impure}
    (parameterMember : parameter ∈ target.params.toList)
    (ready : NameReadiness.ParameterResolverReady directContext parameter) :
    Nonempty (EmittedFunctionLocalOrigin directContext emitted parameter.fvarId) := by
  obtain ⟨surfaceType, parameterEmission, localEmission⟩ := ready
  obtain ⟨declarations, declarationsEmission⟩ :=
    declareVariables_ok_of_emitCode emitted.bodyEmission
  exact
    ⟨.codeDeclaration _ surfaceType localEmission declarations declarationsEmission
      (DeclaredJoinOnSpine.declareVariables_mem spine declarationsEmission parameterMember
        (Direct.parameterExpression_type parameterEmission))⟩

end EmittedFunctionSectionMember

/-! ## Joins only on the emission spine -/

/--
`CodeJoinsOnSpine context code`: every join declaration of `code` lies on the emission spine that
`Direct.declareVariables` traverses: the spine goes through join declarations, let declarations
that are not tail calls and the impure update instructions, and every join body, every `cases`
alternative and the code after the spine is join-free (`CodeJoinFree`).
-/
inductive CodeJoinsOnSpine (context : Direct.Context) : Code .impure → Prop where
  | joinFree {code : Code .impure} :
      CodeJoinFree code → CodeJoinsOnSpine context code
  | joinPoint {declaration : FunDecl .impure} {next : Code .impure} :
      CodeJoinFree declaration.value → CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.jp declaration next)
  | letDecl {declaration : LetDecl .impure} {next : Code .impure} :
      ¬Direct.isTailCall context (.let declaration next) → CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.let declaration next)
  | objectSet {objectId : FVarId} {index : Nat} {value : Arg .impure} {next : Code .impure} :
      CodeJoinsOnSpine context next → CodeJoinsOnSpine context (.oset objectId index value next)
  | usizeSet {objectId valueId : FVarId} {index : Nat} {next : Code .impure} :
      CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.uset objectId index valueId next)
  | scalarSet {objectId valueId : FVarId} {wordIndex offset : Nat} {type : Expr}
      {next : Code .impure} :
      CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.sset objectId wordIndex offset valueId type next)
  | setTag {objectId : FVarId} {tag : Nat} {next : Code .impure} :
      CodeJoinsOnSpine context next → CodeJoinsOnSpine context (.setTag objectId tag next)
  | increment {objectId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} :
      CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.inc objectId count check persistent next)
  | decrement {objectId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} :
      CodeJoinsOnSpine context next →
        CodeJoinsOnSpine context (.dec objectId count check persistent objects next)
  | delete {objectId : FVarId} {next : Code .impure} :
      CodeJoinsOnSpine context next → CodeJoinsOnSpine context (.del objectId next)

/-! ## A checker for joins on the emission spine -/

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

/--
`CodeJoinsOnSpine.check context code`: a structural check of `CodeJoinsOnSpine context code`.
It follows join declarations, let declarations that are not tail calls and the impure update
instructions, and checks with `CodeJoinFree.check` the join bodies and the code where the spine
ends.
-/
def CodeJoinsOnSpine.check (context : Direct.Context) : Code .impure → Bool
  | .let declaration next =>
      (!Direct.isTailCall context (.let declaration next) && CodeJoinsOnSpine.check context next) ||
        CodeJoinFree.check next
  | .jp declaration next =>
      CodeJoinFree.check declaration.value && CodeJoinsOnSpine.check context next
  | .oset _ _ _ next _ => CodeJoinsOnSpine.check context next
  | .uset _ _ _ next _ => CodeJoinsOnSpine.check context next
  | .sset _ _ _ _ _ next _ => CodeJoinsOnSpine.check context next
  | .setTag _ _ next _ => CodeJoinsOnSpine.check context next
  | .inc _ _ _ _ next _ => CodeJoinsOnSpine.check context next
  | .dec _ _ _ _ _ next _ => CodeJoinsOnSpine.check context next
  | .del _ next _ => CodeJoinsOnSpine.check context next
  | .fun declaration next h => CodeJoinFree.check (.fun declaration next h)
  | .jmp fvarId arguments => CodeJoinFree.check (.jmp fvarId arguments)
  | .cases caseInfo => CodeJoinFree.check (.cases caseInfo)
  | .return fvarId => CodeJoinFree.check (.return fvarId)
  | .unreach type => CodeJoinFree.check (.unreach type)

/-- **Soundness of `CodeJoinsOnSpine.check`.** -/
theorem CodeJoinsOnSpine.check_sound (context : Direct.Context) :
    ∀ (code : Code .impure), CodeJoinsOnSpine.check context code = true →
      CodeJoinsOnSpine context code
  | .let declaration next, checked => by
      simp only [CodeJoinsOnSpine.check, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        at checked
      rcases checked with ⟨notTail, checked⟩ | checked
      · exact
          .letDecl (by simp [notTail]) (CodeJoinsOnSpine.check_sound context next checked)
      · exact .joinFree (.letDecl (CodeJoinFree.check_sound next checked))
  | .jp declaration next, checked => by
      simp only [CodeJoinsOnSpine.check, Bool.and_eq_true] at checked
      exact
        .joinPoint (CodeJoinFree.check_sound _ checked.1)
          (CodeJoinsOnSpine.check_sound context next checked.2)
  | .oset _ _ _ next _, checked => .objectSet (CodeJoinsOnSpine.check_sound context next checked)
  | .uset _ _ _ next _, checked => .usizeSet (CodeJoinsOnSpine.check_sound context next checked)
  | .sset _ _ _ _ _ next _, checked =>
      .scalarSet (CodeJoinsOnSpine.check_sound context next checked)
  | .setTag _ _ next _, checked => .setTag (CodeJoinsOnSpine.check_sound context next checked)
  | .inc _ _ _ _ next _, checked =>
      .increment (CodeJoinsOnSpine.check_sound context next checked)
  | .dec _ _ _ _ _ next _, checked =>
      .decrement (CodeJoinsOnSpine.check_sound context next checked)
  | .del _ next _, checked => .delete (CodeJoinsOnSpine.check_sound context next checked)
  | .fun _ _ _, checked => .joinFree (CodeJoinFree.check_sound _ checked)
  | .jmp _ _, checked => .joinFree (CodeJoinFree.check_sound _ checked)
  | .cases _, checked => .joinFree (CodeJoinFree.check_sound _ checked)
  | .return _, checked => .joinFree (CodeJoinFree.check_sound _ checked)
  | .unreach _, checked => .joinFree (CodeJoinFree.check_sound _ checked)

/--
**Every join declared along the lexical spine is on the emission spine** (the multi-join form of
`LexicalSpine.declares_eq_of_singleJoin`). If every join declaration of the root body lies on
its emission spine (`CodeJoinsOnSpine`), then every join that the history at a point of the
lexical spine at `root` declares is declared on the emission spine of the root body
(`DeclaredJoinOnSpine`), for any number of joins.
-/
theorem LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine
    {context : Direct.Context}
    {root : LexicalRoot}
    (joinsOnSpine : CodeJoinsOnSpine context root.body)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {code : Code .impure}
    (spine : LexicalSpine (some root) history code)
    {capture : Σ scope joins, JoinHistory globals limits scope joins}
    {declared : FunDecl .impure}
    (declares : history.Declares capture declared) :
    DeclaredJoinOnSpine context declared root.body := by
  have invariant :
      ∀ {anchor : Option LexicalRoot}
        {scope : Scope}
        {joins : JoinEnv}
        {history : JoinHistory globals limits scope joins}
        {code : Code .impure},
        LexicalSpine anchor history code →
          anchor = some root →
            (∀ {capture : Σ scope joins, JoinHistory globals limits scope joins}
                {declared : FunDecl .impure},
                history.Declares capture declared →
                  DeclaredJoinOnSpine context declared root.body) ∧
              ((CodeJoinsOnSpine context code ∧
                  ∀ {target : FunDecl .impure},
                    DeclaredJoinOnSpine context target code →
                      DeclaredJoinOnSpine context target root.body) ∨
                CodeJoinFree code) := by
    intro anchor scope joins history code spine
    induction spine with
    | unanchored =>
        intro anchor_eq
        cases anchor_eq
    | root root' =>
        intro anchor_eq
        cases anchor_eq
        exact
          ⟨fun declares =>
            False.elim (JoinHistory.not_declares_empty_addParams _ declares),
            Or.inl ⟨joinsOnSpine, fun membership => membership⟩⟩
    | letNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | letDecl joinFree => exact Or.inr joinFree
          | letDecl notTail onSpine =>
              exact Or.inl ⟨onSpine, fun membership => monotone (.letNext _ _ notTail membership)⟩
        · cases joinFree with
          | letDecl joinFree => exact Or.inr joinFree
    | joinPointNext _ _ _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => cases joinFree
          | joinPoint _ onSpine =>
              refine
                ⟨?_, Or.inl ⟨onSpine, fun membership => monotone (.joinNext _ _ membership)⟩⟩
              intro capture declared declares
              rcases declares with ⟨_, declared_eq⟩ | declares
              · rw [← declared_eq]
                exact monotone (.head _)
              · exact declaresOnSpine declares
        · cases joinFree
    | joinPointBody _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine
          ⟨fun declares =>
            declaresOnSpine (JoinHistory.declares_addParams _ _ declares), ?_⟩
        rcases located with ⟨onSpine, _⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => cases joinFree
          | joinPoint valueJoinFree _ => exact Or.inr valueJoinFree
        · cases joinFree
    | casesSelected _ selection inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, Or.inr ?_⟩
        rcases located with ⟨onSpine, _⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => exact joinFree.selected selection
        · exact joinFree.selected selection
    | objectSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | objectSet joinFree => exact Or.inr joinFree
          | objectSet onSpine =>
              exact Or.inl ⟨onSpine, fun membership => monotone (.objectSetNext _ _ _ _ membership)⟩
        · cases joinFree with
          | objectSet joinFree => exact Or.inr joinFree
    | usizeSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | usizeSet joinFree => exact Or.inr joinFree
          | usizeSet onSpine =>
              exact Or.inl ⟨onSpine, fun membership => monotone (.usizeSetNext _ _ _ _ membership)⟩
        · cases joinFree with
          | usizeSet joinFree => exact Or.inr joinFree
    | scalarSetNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | scalarSet joinFree => exact Or.inr joinFree
          | scalarSet onSpine =>
              exact
                Or.inl
                  ⟨onSpine, fun membership => monotone (.scalarSetNext _ _ _ _ _ _ membership)⟩
        · cases joinFree with
          | scalarSet joinFree => exact Or.inr joinFree
    | setTagNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | setTag joinFree => exact Or.inr joinFree
          | setTag onSpine =>
              exact Or.inl ⟨onSpine, fun membership => monotone (.setTagNext _ _ _ membership)⟩
        · cases joinFree with
          | setTag joinFree => exact Or.inr joinFree
    | incrementNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | increment joinFree => exact Or.inr joinFree
          | increment onSpine =>
              exact
                Or.inl
                  ⟨onSpine, fun membership => monotone (.incrementNext _ _ _ _ _ membership)⟩
        · cases joinFree with
          | increment joinFree => exact Or.inr joinFree
    | decrementNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | decrement joinFree => exact Or.inr joinFree
          | decrement onSpine =>
              exact
                Or.inl
                  ⟨onSpine, fun membership => monotone (.decrementNext _ _ _ _ _ _ membership)⟩
        · cases joinFree with
          | decrement joinFree => exact Or.inr joinFree
    | deleteNext _ inductionHypothesis =>
        intro anchor_eq
        obtain ⟨declaresOnSpine, located⟩ := inductionHypothesis anchor_eq
        refine ⟨fun declares => declaresOnSpine declares, ?_⟩
        rcases located with ⟨onSpine, monotone⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | delete joinFree => exact Or.inr joinFree
          | delete onSpine =>
              exact Or.inl ⟨onSpine, fun membership => monotone (.deleteNext _ _ membership)⟩
        · cases joinFree with
          | delete joinFree => exact Or.inr joinFree
  exact (invariant spine rfl).1 declares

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

/--
**The emitted origins of the parameters of the visible joins at a spine point.** For the emitted
function `emitted` of the declaration of a certified function section (`certificate`,
`member`) whose body has its joins only on the emission spine (`joinsOnSpine`), every parameter
of a join visible at a point of the lexical spine at `root` is declared at the head of the
emitted body: the join is declared by the history
(`JoinHistory.declares_of_lookup`), hence on the emission spine
(`LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine`), and its parameters are resolver-ready by
the certificate (`codeCNamesReady`, `DeclaredJoinOnSpine.parametersResolverReady`).
-/
theorem EmittedFunctionSectionMember.joinParameterOrigins_of_joinsOnSpine
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (joinsOnSpine : CodeJoinsOnSpine directContext root.body)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {current : Code .impure}
    (spine : LexicalSpine (some root) history current) :
    Nonempty (EmittedFunctionJoinParameterOrigins directContext emitted scope joins) := by
  have codeReady : NameReadiness.CodeCNamesReady directContext root.body := by
    rw [member.context_eq]
    exact certificate.codeCNamesReady member.declarationMember member.value_eq
  refine ⟨fun _ found parameter parameterMember => Classical.choice ?_⟩
  obtain ⟨_, declares⟩ := JoinHistory.declares_of_lookup history found
  have onSpine := LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine joinsOnSpine spine declares
  exact
    EmittedFunctionSectionMember.joinParameterOrigin onSpine parameterMember
      ((DeclaredJoinOnSpine.parametersResolverReady onSpine codeReady).parameter parameterMember)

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

/--
**The emitted origins of the locals at a join declaration of the spine.** For the emitted
function `emitted` of the declaration `declaration` of a certified function section
(`certificate`, `member`) whose entry is not boxed (`notBoxed`), whose parameters are the
parameters of the root (`parameters_eq`) with non-void types (`nonvoid`), and whose body has its
joins only on the emission spine (`joinsOnSpine`), every local of the history at a join
declaration of the lexical spine at `root` has an emitted origin: the function parameters are C
parameters (`EmittedFunctionSectionMember.parameterOrigin`), and the variables of the let
declarations before it, which are not tail calls, are declared at the head of the emitted body
(`declareVariables_let_inversion`), with the resolver agreements of the certificate
(`functionParametersCNamesReady`, `codeCNamesReady`).
-/
theorem EmittedFunctionSectionMember.variableOrigins_of_joinsOnSpine
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq : root.parameters = declaration.params.toList)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false)
    (joinsOnSpine : CodeJoinsOnSpine directContext root.body)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history : JoinHistory globals limits scope joins}
    {declared : FunDecl .impure}
    {next : Code .impure}
    (spine : LexicalSpine (some root) history (.jp declared next)) :
    Nonempty
      (VariableHistory (EmittedFunctionLocalOrigin directContext emitted) history) := by
  have functionReady :
      NameReadiness.JoinParametersResolverReady directContext declaration.params.toList := by
    rw [member.context_eq]
    exact certificate.functionParametersCNamesReady member.declarationMember
  have codeReady : NameReadiness.CodeCNamesReady directContext root.body := by
    rw [member.context_eq]
    exact certificate.codeCNamesReady member.declarationMember member.value_eq
  obtain ⟨declarations, declarationsEmission⟩ :=
    declareVariables_ok_of_emitCode emitted.bodyEmission
  have functionData :
      Nonempty
        (ParameterVariableData (EmittedFunctionLocalOrigin directContext emitted)
          root.parameters) := by
    refine ParameterVariableData.nonempty fun parameter parameterMember => ?_
    rw [parameters_eq] at parameterMember
    exact member.parameterOrigin notBoxed parameterMember (nonvoid parameter parameterMember)
      (functionReady.parameter parameterMember)
  have invariant :
      ∀ {anchor : Option LexicalRoot}
        {scope : Scope}
        {joins : JoinEnv}
        {history : JoinHistory globals limits scope joins}
        {code : Code .impure},
        LexicalSpine anchor history code →
          anchor = some root →
            (CodeJoinsOnSpine directContext code ∧
                NameReadiness.CodeCNamesReady directContext code ∧
                (∃ statements, Direct.declareVariables directContext code = .ok statements ∧
                  ∀ statement ∈ statements, statement ∈ declarations) ∧
                Nonempty
                  (VariableHistory (EmittedFunctionLocalOrigin directContext emitted)
                    history)) ∨
              CodeJoinFree code := by
    intro anchor scope joins history code spine
    induction spine with
    | unanchored =>
        intro anchor_eq
        cases anchor_eq
    | root root' =>
        intro anchor_eq
        cases anchor_eq
        exact
          Or.inl
            ⟨joinsOnSpine, codeReady,
              ⟨declarations, declarationsEmission, fun _ statementMember => statementMember⟩,
              ⟨VariableHistory.empty.addParams (Classical.choice functionData)⟩⟩
    | letNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, ⟨variables⟩⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | letDecl joinFree => exact Or.inr joinFree
          | letDecl notTail onSpine =>
              cases ready with
              | letDecl resolverReady nextReady =>
                  obtain ⟨letType, rest, letTypeEmission, restEmission, rfl⟩ :=
                    declareVariables_let_inversion notTail emission
                  obtain ⟨surfaceType, typeEmission, localEmission⟩ := resolverReady
                  rw [letTypeEmission] at typeEmission
                  cases typeEmission
                  exact
                    Or.inl
                      ⟨onSpine, nextReady,
                        ⟨rest, restEmission,
                          fun _ statementMember =>
                            subset _ (List.mem_cons.mpr (Or.inr statementMember))⟩,
                        ⟨variables.addVariable _
                          (.codeDeclaration _ letType localEmission declarations
                            declarationsEmission
                            (subset _ (List.mem_cons.mpr (Or.inl rfl))))⟩⟩
        · cases joinFree with
          | letDecl joinFree => exact Or.inr joinFree
    | joinPointNext bodyReady fresh _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, ⟨variables⟩⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => cases joinFree
          | joinPoint _ onSpine =>
              cases ready with
              | joinPoint _ _ nextReady =>
                  obtain ⟨rest, restEmission, restSubset⟩ :=
                    declareVariables_jp_inversion emission
                  exact
                    Or.inl
                      ⟨onSpine, nextReady,
                        ⟨rest, restEmission,
                          fun _ statementMember => subset _ (restSubset _ statementMember)⟩,
                        ⟨variables.addJoin _ bodyReady fresh⟩⟩
        · cases joinFree
    | joinPointBody _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with ⟨onSpine, _, _, _⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => cases joinFree
          | joinPoint valueJoinFree _ => exact Or.inr valueJoinFree
        · cases joinFree
    | casesSelected _ selection inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with ⟨onSpine, _, _, _⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree => exact Or.inr (joinFree.selected selection)
        · exact Or.inr (joinFree.selected selection)
    | objectSetNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | objectSet joinFree => exact Or.inr joinFree
          | objectSet onSpine =>
              cases ready with
              | objectSet nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | objectSet joinFree => exact Or.inr joinFree
    | usizeSetNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | usizeSet joinFree => exact Or.inr joinFree
          | usizeSet onSpine =>
              cases ready with
              | usizeSet nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | usizeSet joinFree => exact Or.inr joinFree
    | scalarSetNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | scalarSet joinFree => exact Or.inr joinFree
          | scalarSet onSpine =>
              cases ready with
              | scalarSet nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | scalarSet joinFree => exact Or.inr joinFree
    | setTagNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | setTag joinFree => exact Or.inr joinFree
          | setTag onSpine =>
              cases ready with
              | setTag nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | setTag joinFree => exact Or.inr joinFree
    | incrementNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | increment joinFree => exact Or.inr joinFree
          | increment onSpine =>
              cases ready with
              | increment nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | increment joinFree => exact Or.inr joinFree
    | decrementNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | decrement joinFree => exact Or.inr joinFree
          | decrement onSpine =>
              cases ready with
              | decrement nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | decrement joinFree => exact Or.inr joinFree
    | deleteNext _ inductionHypothesis =>
        intro anchor_eq
        rcases inductionHypothesis anchor_eq with
          ⟨onSpine, ready, ⟨statements, emission, subset⟩, variables⟩ | joinFree
        · cases onSpine with
          | joinFree joinFree =>
              cases joinFree with
              | delete joinFree => exact Or.inr joinFree
          | delete onSpine =>
              cases ready with
              | delete nextReady =>
                  simp only [Direct.declareVariables] at emission
                  exact Or.inl ⟨onSpine, nextReady, ⟨statements, emission, subset⟩, variables⟩
        · cases joinFree with
          | delete joinFree => exact Or.inr joinFree
  rcases invariant spine rfl with ⟨_, _, _, variables⟩ | joinFree
  · exact variables
  · cases joinFree

/--
**The spine join origins of a certified function whose joins are on the emission spine.** For
the emitted function `emitted` of the declaration `declaration` of a certified function section
(`certificate`, `member`) whose entry is not boxed (`notBoxed`), whose parameters are the
parameters of the root (`parameters_eq`) with non-void types (`nonvoid`), and whose body has its
joins only on the emission spine (`joinsOnSpine`), the spine join origins hold for any number of
joins: every declared join is on the emission spine
(`LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine`), the locals of its captured history have
emitted origins (`EmittedFunctionSectionMember.variableOrigins_of_joinsOnSpine`), its parameters
are declared at the head of the body (`EmittedFunctionSectionMember.joinParameterOrigin`), and so
are the parameters of the joins visible at its declaration
(`EmittedFunctionSectionMember.joinParameterOrigins_of_joinsOnSpine`).
-/
theorem EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq : root.parameters = declaration.params.toList)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false)
    (joinsOnSpine : CodeJoinsOnSpine directContext root.body) :
    EmittedFunctionSpineJoinOrigins emitted root where
  declares spine declares := by
    have codeReady : NameReadiness.CodeCNamesReady directContext root.body := by
      rw [member.context_eq]
      exact certificate.codeCNamesReady member.declarationMember member.value_eq
    have onSpine := LexicalSpine.declaredJoinOnSpine_of_joinsOnSpine joinsOnSpine spine declares
    obtain ⟨_, captureSpine⟩ := spine.declares declares
    obtain ⟨variables⟩ :=
      EmittedFunctionSectionMember.variableOrigins_of_joinsOnSpine certificate member notBoxed
        parameters_eq nonvoid joinsOnSpine captureSpine
    have joinData :=
      ParameterVariableData.nonempty
        (VariableData := EmittedFunctionLocalOrigin directContext emitted)
        fun parameter parameterMember =>
          EmittedFunctionSectionMember.joinParameterOrigin onSpine parameterMember
            ((DeclaredJoinOnSpine.parametersResolverReady onSpine codeReady).parameter
              parameterMember)
    exact
      ⟨onSpine, ⟨variables.addParams (Classical.choice joinData)⟩,
        EmittedFunctionSectionMember.joinParameterOrigins_of_joinsOnSpine certificate member
          joinsOnSpine captureSpine⟩

/--
**The spine join origins of a certified function whose body is one join declaration.** For the
emitted function `emitted` of the declaration `declaration` of a certified function section
(`certificate`, `member`) whose entry is not boxed (`notBoxed`) and whose parameters are the
parameters of the root (`parameters_eq`) and have non-void types (`nonvoid`), if the root body
is the declaration of the join `target` before `next` and neither `next` nor the join body
declares a join, the spine join origins hold: the only join is on the emission spine
(`CodeJoinsOnSpine.joinPoint`), so `EmittedFunctionSpineJoinOrigins.ofCertifiedJoinsOnSpine`
applies.
-/
theorem EmittedFunctionSpineJoinOrigins.ofCertifiedSingleJoin
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq : root.parameters = declaration.params.toList)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false)
    {target : FunDecl .impure}
    {next : Code .impure}
    (body_eq : root.body = .jp target next)
    (nextJoinFree : CodeJoinFree next)
    (valueJoinFree : CodeJoinFree target.value) :
    EmittedFunctionSpineJoinOrigins emitted root :=
  .ofCertifiedJoinsOnSpine certificate member notBoxed parameters_eq nonvoid
    (body_eq ▸ .joinPoint valueJoinFree (.joinFree nextJoinFree))

namespace JumpStructuralEnvironment

/--
**The structural jump environment of a generated function from the origins of its spine
joins.** For the emitted function `emitted` of the declaration `declaration` of a certified
function section (`certificate`, `member`), whose spine joins at the root `root` have emitted
origins (`origins`), every jump selected at a lexical entry anchored at `root` has its structural
setup: the core placement of the selected join comes from its emission-spine position
(`EmittedFunctionStartPlacement.declaredJoinCorePlacement`), and the setup from
`AllocationJumpStructuralSetup.ofSectionMember`.
-/
theorem ofSpineJoinOrigins
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        functionContinuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    {root : LexicalRoot}
    (origins : EmittedFunctionSpineJoinOrigins emitted root) :
    JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation (some root) where
  setup := by
    intro initialLoweringState executionContinuation _ _ _ _ _ _ fvarId _ target _ _ _
      lexicalEntry selected
    obtain ⟨spine, ⟨captureOrigins⟩, ⟨joinOrigins⟩⟩ :=
      origins.declares lexicalEntry.spine selected.declared
    obtain ⟨core⟩ := emitted.declaredJoinCorePlacement spine
    exact
      ⟨AllocationJumpStructuralSetup.ofSectionMember certificate member core captureOrigins
        joinOrigins⟩

end JumpStructuralEnvironment

end LeanCodegen.CompCert.V318.Concrete.Runtime
