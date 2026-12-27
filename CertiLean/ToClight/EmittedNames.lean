/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct.SwitchArms
public import CertiLean.ToClight.Names

/-!
# Generated local-name separation for ownership calls

This module proves that the Lean-to-C emitter only introduces
automatic declarations whose source names differ from the selected ownership
runtime operation. The generic Surface-C-to-Clight lifting remains isolated in
`OwnershipIncrementNames`.
-/

@[expose] public section

namespace CertiLean.EmitC.OwnershipIncrementGeneratedNames

open Lean
open Lean.Compiler.LCNF
open OwnershipIncrementNames

/--
A successful monadic statement map is declaration-free when every emitted
element is declaration-free.
-/
theorem mapM_declarationFree
    {emit : α → Except Direct.Error Surface.Statement}
    (inputs : List α)
    (free :
      ∀ input statement,
        emit input = .ok statement →
          ToClight.DeclarationFreeStatement statement)
    {statements : List Surface.Statement}
    (emitted : inputs.mapM emit = .ok statements) :
    ToClight.DeclarationFreeStatements statements :=
  Readiness.mapM_ok_induction (motive := fun _ statements => ToClight.DeclarationFreeStatements statements) .nil
    (fun input statement _ _ emission tailFree => .cons (free input statement emission) tailFree) emitted

/-- Constructor-field stores contain no automatic declarations. -/
theorem ctorSetStatements_declarationFree
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List Surface.Expr}
    {statements : List Surface.Statement}
    (emitted :
      Direct.ctorSetStatements context target arguments =
        .ok statements) :
    ToClight.DeclarationFreeStatements statements := by
  refine mapM_declarationFree
    (emit := fun (argument, index) => do
      return Surface.Statement.expression
        (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes
          [target, ← Direct.natLiteral context index, argument]))
    arguments.zipIdx ?_ ?_
  · intro input statement statementEmission
    rcases input with ⟨argument, index⟩
    lowering_cases statementEmission with literal
    subst statementEmission
    exact .expression _
  · simpa only [Direct.ctorSetStatements] using emitted

/-- Constructor-field release statements contain no automatic declarations. -/
theorem constructorReleases_declarationFree
    {context : Direct.Context}
    {object : Surface.Expr}
    {indices : List Nat}
    {statements : List Surface.Statement}
    (emitted :
      indices.mapM (fun index => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype
            "lean_ctor_release" .void Direct.ctorReleaseParameterTypes
            [object, ← Direct.natLiteral context index])) =
        .ok statements) :
    ToClight.DeclarationFreeStatements statements := by
  refine mapM_declarationFree indices ?_ emitted
  intro index statement statementEmission
  lowering_cases statementEmission with literal
  subst statementEmission
  exact .expression _

/-- Closure-environment stores contain no automatic declarations. -/
theorem closureSetStatements_declarationFree
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (emitted :
      arguments.mapM (fun (argument, index) => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype "lean_closure_set" .void
            Direct.objectSetParameterTypes
            [target, ← Direct.natLiteral context index, argument])) =
        .ok statements) :
    ToClight.DeclarationFreeStatements statements := by
  refine mapM_declarationFree arguments ?_ emitted
  intro input statement statementEmission
  rcases input with ⟨argument, index⟩
  lowering_cases statementEmission with literal
  subst statementEmission
  exact .expression _

/--
Every ordinary impure let-value emitter avoids the selected source name, given
separation from the one fixed large-closure argument-array name.
-/
theorem emitLet_declaredNamesAvoid
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {selectedName : String}
    {statements : List Surface.Statement}
    (argumentArray_ne : "_aargs" ≠ selectedName)
    (emitted :
      Direct.emitLet context declaration = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  simp only [Direct.emitLet] at emitted
  repeat' first
    | split at emitted
    | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
        Direct.emitPartialApplication,
        Direct.emitClosureApplication,
        Direct.emitLiteral, Direct.assignment]
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map, Except.map] at emitted
    repeat' first
      | split at emitted
      | simp_all
  all_goals
    subst statements
    first
    | exact .cons (.assign _ _) .nil
    | exact .cons (.assign _ _)
        (declarationFreeStatements_declaredNamesAvoid
          (ctorSetStatements_declarationFree (by assumption)))
    | exact .cons (.assign _ _)
        (declarationFreeStatements_declaredNamesAvoid
          (closureSetStatements_declarationFree (by assumption)))
    | have releasesSafe :
          DeclaredNamesAvoidStatements selectedName _ :=
        declarationFreeStatements_declaredNamesAvoid
          (constructorReleases_declarationFree (by assumption))
      exact .cons
        (.ifThenElse _ _
          (.block
            (releasesSafe.append
              (.cons (.assign _ _) .nil)))
          (.block
            (.cons (.expression _)
              (.cons (.assign _ _) .nil))))
        .nil
    | have tailSafe :
          DeclaredNamesAvoidStatements selectedName _ :=
        declarationFreeStatements_declaredNamesAvoid
          (ctorSetStatements_declarationFree (by assumption))
      exact .cons
        (declarationFreeStatement_declaredNamesAvoid (by
          repeat' constructor))
        tailSafe
    | exact .cons
        (.block
          (.cons
            (.declareAutomatic _ "_aargs" _ argumentArray_ne)
            (.cons (.assign _ _) .nil)))
        .nil

/--
A successful monadic filter-map preserves declaration-name separation when
every retained statement does.
-/
theorem filterMapM_declaredNamesAvoid
    {emit : α → Except Direct.Error (Option Surface.Statement)}
    {selectedName : String}
    (inputs : List α)
    (safe :
      ∀ input statement,
        emit input = .ok (some statement) →
          DeclaredNamesAvoidStatement selectedName statement)
    {statements : List Surface.Statement}
    (emitted : inputs.filterMapM emit = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements :=
  Readiness.filterMapM_ok_induction
    (motive := fun _ statements => DeclaredNamesAvoidStatements selectedName statements) .nil
    (fun _ _ _ _ tailSafe => tailSafe)
    (fun input statement _ _ emission tailSafe => .cons (safe input statement emission) tailSafe) emitted

open CertiLean.EmitC.ConstructorCorrespondence
  (TailCallTriple IndexedTailCallTriple emitTailAssignment emitTailDeclaration emitTailCopy
    emitTailAssignment_some emitTailDeclaration_some emitTailCopy_some)

/-- Direct self-tail assignments contain no automatic declarations. -/
theorem emitTailAssignment_declarationFree
    (triple : TailCallTriple)
    (statement : Surface.Statement)
    (emitted :
      emitTailAssignment triple = .ok (some statement)) :
    ToClight.DeclarationFreeStatement statement := by
  obtain ⟨_, _, _, rfl⟩ := emitTailAssignment_some emitted
  exact .assign _ _

/-- Buffered self-tail declarations use only the indexed temporary name. -/
theorem emitTailDeclaration_declaredNamesAvoid
    {selectedName : String}
    (temporary_ne :
      ∀ (index : Nat), "_tmp_" ++ toString index ≠ selectedName)
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (emitted :
      emitTailDeclaration triple = .ok (some statement)) :
    DeclaredNamesAvoidStatement selectedName statement := by
  obtain ⟨_, _, _, rfl⟩ := emitTailDeclaration_some emitted
  exact .declareAutomatic _ _ _ (temporary_ne _)

/-- Copies out of buffered self-tail temporaries declare no locals. -/
theorem emitTailCopy_declarationFree
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (emitted :
      emitTailCopy triple = .ok (some statement)) :
    ToClight.DeclarationFreeStatement statement := by
  obtain ⟨_, _, _, _, _, rfl⟩ := emitTailCopy_some emitted
  exact .assign _ _

/--
A successful self-tail-call emission only declares indexed `_tmp_` locals and
therefore avoids any selected name separated from that family.
-/
theorem emitTailCall_declaredNamesAvoid
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {selectedName : String}
    {statements : List Surface.Statement}
    (temporary_ne :
      ∀ (index : Nat), "_tmp_" ++ toString index ≠ selectedName)
    (emitted :
      Direct.emitTailCall context declaration = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  obtain ⟨_, _, _, _, _, _, triples, _, _, _, _, _, _, _, _, _, assignmentEmission,
    prefixEmission, rfl⟩ := SemanticBridge.emitTailCall_decompose emitted
  cases prefixEmission with
  | direct =>
      exact
        (filterMapM_declaredNamesAvoid triples
          (fun triple statement statementEmission =>
            declarationFreeStatement_declaredNamesAvoid
              (emitTailAssignment_declarationFree triple statement statementEmission))
          assignmentEmission).append
        (.cons (.gotoStatement "_start") .nil)
  | buffered declarations copies _ declarationEmission copyEmission =>
      exact .cons
        (.block
          ((filterMapM_declaredNamesAvoid triples.zipIdx
              (emitTailDeclaration_declaredNamesAvoid temporary_ne)
              declarationEmission).append
            (filterMapM_declaredNamesAvoid triples.zipIdx
              (fun triple statement statementEmission =>
                declarationFreeStatement_declaredNamesAvoid
                  (emitTailCopy_declarationFree triple statement statementEmission))
              copyEmission)))
        (.cons (.gotoStatement "_start") .nil)

/-- Join-parameter declarations use only generated binder names. -/
theorem parameterDeclarations_declaredNamesAvoid
    {selectedName : String}
    (binder_ne :
      ∀ name, Direct.binderName name ≠ selectedName)
    (parameters : List (Param .impure))
    {statements : List Surface.Statement}
    (emitted :
      parameters.mapM (fun parameter => do
        return Surface.Statement.declare .automatic
          (← Direct.ofImpureType parameter.type)
          (Direct.binderName parameter.binderName) none) =
        .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements :=
  Readiness.mapM_ok_induction
    (motive := fun _ statements => DeclaredNamesAvoidStatements selectedName statements) .nil
    (fun parameter statement _ _ emission tailSafe => by
      lowering_cases emission with type
      subst emission
      exact .cons (.declareAutomatic _ _ _ (binder_ne parameter.binderName)) tailSafe) emitted

/--
The variable-allocation pass declares only generated binder names.
-/
theorem declareVariables_declaredNamesAvoid
    {context : Direct.Context}
    {code : Code .impure}
    {selectedName : String}
    {statements : List Surface.Statement}
    (binder_ne :
      ∀ name, Direct.binderName name ≠ selectedName)
    (emitted :
      Direct.declareVariables context code = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  match code with
  | .let declaration next =>
      cases tailCall : Direct.isTailCall context (.let declaration next) with
      | true =>
          simp only [Direct.declareVariables, tailCall, ite_eq_left] at emitted
          injection emitted with statements_eq
          subst statements
          exact .nil
      | false =>
          lowering_cases emitted [Direct.declareVariables, tailCall] with type rest
          subst emitted
          exact .cons (.declareAutomatic _ _ _ (binder_ne declaration.binderName))
            (declareVariables_declaredNamesAvoid binder_ne hrest)
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      lowering_cases emitted [Direct.declareVariables] with parameterStatements rest
      subst emitted
      exact (parameterDeclarations_declaredNamesAvoid binder_ne declaration.params.toList
        hparameterStatements).append (declareVariables_declaredNamesAvoid binder_ne hrest)
  | .jmp _ _
  | .cases _
  | .return _
  | .unreach _ =>
      simp only [Direct.declareVariables] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | .oset _ _ _ next _
  | .uset _ _ _ next _
  | .sset _ _ _ _ _ next _
  | .setTag _ _ next _
  | .inc _ _ _ _ next _
  | .dec _ _ _ _ _ next _
  | .del _ next _ =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission

termination_by 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

/-- Reference-count increment emission contains no declaration. -/
theorem emitIncrement_declarationFree
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {statement : Surface.Statement}
    (emitted :
      Direct.emitIncrement context fvarId count check =
        .ok statement) :
    ToClight.DeclarationFreeStatement statement := by
  simp only [Direct.emitIncrement] at emitted
  repeat' first
    | split at emitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at emitted
    repeat' first
      | split at emitted
      | simp_all
  all_goals
    subst statement
    exact .expression _

/-- Reference-count decrement emission contains no declaration. -/
theorem emitDecrement_declarationFree
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {statement : Surface.Statement}
    (emitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    ToClight.DeclarationFreeStatement statement := by
  simp only [Direct.emitDecrement] at emitted
  repeat' first
    | split at emitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at emitted
    repeat' first
      | split at emitted
      | simp_all
  all_goals
    subst statement
    exact .expression _

/-- Scalar-field update emission contains no declaration. -/
theorem emitScalarUpdate_declarationFree
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {statement : Surface.Statement}
    (emitted :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok statement) :
    ToClight.DeclarationFreeStatement statement := by
  simp only [Direct.emitScalarUpdate] at emitted
  repeat' first
    | split at emitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at emitted
    repeat' first
      | split at emitted
      | simp_all
  all_goals
    subst statement
    exact .expression _

/-- Assignments generated before a join jump contain no declarations. -/
theorem jumpAssignments_declarationFree
    {assignments : List (Param .impure × Surface.Expr)}
    {statements : List Surface.Statement}
    (emitted :
      assignments.mapM (fun assignment => do
        return Surface.Statement.assign
          (← Direct.parameterExpression assignment.1)
          assignment.2) =
        .ok statements) :
    ToClight.DeclarationFreeStatements statements :=
  mapM_declarationFree assignments (fun assignment statement h => by
    lowering_cases h with parameter
    subst h
    exact .assign _ _) emitted

/-- The three generated local-name families used by code emission. -/
structure GeneratedNameSeparation (selectedName : String) : Prop where
  binder_ne :
    ∀ name, Direct.binderName name ≠ selectedName
  argumentArray_ne :
    "_aargs" ≠ selectedName
  temporary_ne :
    ∀ (index : Nat), "_tmp_" ++ toString index ≠ selectedName

mutual

  /-- Every emitted switch arm avoids the selected automatic-variable name. -/
  theorem emitSwitchArms_declaredNamesAvoid
      {context : Direct.Context}
      {replaceFinal : Bool}
      {alternatives : List (Alt .impure)}
      {selectedName : String}
      {arms : List (Option Nat × List Surface.Statement)}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitSwitchArms context replaceFinal alternatives =
          .ok arms) :
      DeclaredNamesAvoidArms selectedName arms := by
    match alternatives with
    | [] =>
        simp only [Direct.emitSwitchArms] at emitted
        injection emitted with arms_eq
        subst arms
        exact .nil
    | .ctorAlt info code :: alternatives =>
        obtain ⟨body, rest, bodyEmission, restEmission, rfl⟩ :=
          Direct.emitSwitchArms_ctorAlt_ok emitted
        exact .cons _ (.cons (emitCode_declaredNamesAvoid separation bodyEmission) .nil)
          (emitSwitchArms_declaredNamesAvoid separation restEmission)
    | .default code :: alternatives =>
        obtain ⟨body, rest, bodyEmission, restEmission, rfl⟩ :=
          Direct.emitSwitchArms_default_ok emitted
        exact .cons none (.cons (emitCode_declaredNamesAvoid separation bodyEmission) .nil)
          (emitSwitchArms_declaredNamesAvoid separation restEmission)

  termination_by 6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Conditional-or-switch case emission avoids the selected local name. -/
  theorem emitCaseAlternatives_declaredNamesAvoid
      {context : Direct.Context}
      {tag : Surface.Expr}
      {alternatives : List (Alt .impure)}
      {selectedName : String}
      {statement : Surface.Statement}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitCaseAlternatives context tag alternatives =
          .ok statement) :
      DeclaredNamesAvoidStatement selectedName statement := by
    have switchCase
        (switchEmission :
          (do
            let arms ←
              Direct.emitSwitchArms context
                (Direct.switchReplacesFinal alternatives)
                alternatives
            return Surface.Statement.switch tag arms) =
            .ok statement) :
        DeclaredNamesAvoidStatement selectedName statement := by
      lowering_cases switchEmission with arms
      subst switchEmission
      exact .switch tag (emitSwitchArms_declaredNamesAvoid separation harms)
    match alternatives with
    | []
    | [.ctorAlt _ _]
    | [.default _]
    | .default _ :: _ :: []
    | _ :: _ :: _ :: _ =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: []
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        lowering_cases emitted [Direct.emitCaseAlternatives] with thenBranch elseBranch literal
        subst emitted
        have thenSafe :=
          emitCode_declaredNamesAvoid separation hthenBranch
        have elseSafe :=
          emitCode_declaredNamesAvoid separation helseBranch
        exact .ifThenElse _ _ thenSafe elseSafe

  termination_by 6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Case emission avoids the selected local name. -/
  theorem emitCases_declaredNamesAvoid
      {context : Direct.Context}
      {cases : Cases .impure}
      {selectedName : String}
      {statement : Surface.Statement}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitCases context cases = .ok statement) :
      DeclaredNamesAvoidStatement selectedName statement := by
    match cases with
    | .mk typeName resultType discriminant ⟨alternatives⟩ =>
        lowering_cases emitted [Direct.emitCases] with tag
        exact emitCaseAlternatives_declaredNamesAvoid separation emitted

  termination_by 6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Basic-block emission avoids the selected automatic-variable name. -/
  theorem emitBasicBlock_declaredNamesAvoid
      {context : Direct.Context}
      {code : Code .impure}
      {selectedName : String}
      {statements : List Surface.Statement}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitBasicBlock context code = .ok statements) :
      DeclaredNamesAvoidStatements selectedName statements := by
    match code with
    | .let declaration next =>
        cases tailCall :
            Direct.isTailCall context (.let declaration next) with
        | true =>
            lowering_cases emitted [Direct.emitBasicBlock, tailCall]
            exact emitTailCall_declaredNamesAvoid separation.temporary_ne emitted
        | false =>
            lowering_cases emitted [Direct.emitBasicBlock, tailCall] with letStatements nextStatements
            subst emitted
            exact (emitLet_declaredNamesAvoid separation.argumentArray_ne hletStatements).append
              (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .fun declaration next purity =>
        cases purity
    | .jp declaration next =>
        have nextEmission :
            Direct.emitBasicBlock context next = .ok statements := by
          simpa only [Direct.emitBasicBlock] using emitted
        exact emitBasicBlock_declaredNamesAvoid
          separation nextEmission
    | .inc fvarId count check persistent next purity =>
        cases persistent with
        | true =>
            have nextEmission :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using emitted
            exact emitBasicBlock_declaredNamesAvoid
              separation nextEmission
        | false =>
            lowering_cases emitted [Direct.emitBasicBlock] with increment nextStatements
            subst emitted
            exact .cons
              (declarationFreeStatement_declaredNamesAvoid (emitIncrement_declarationFree hincrement))
              (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .dec fvarId count check persistent objects next purity =>
        cases persistent with
        | true =>
            have nextEmission :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using emitted
            exact emitBasicBlock_declaredNamesAvoid
              separation nextEmission
        | false =>
            lowering_cases emitted [Direct.emitBasicBlock] with decrement nextStatements
            subst emitted
            exact .cons
              (declarationFreeStatement_declaredNamesAvoid (emitDecrement_declarationFree hdecrement))
              (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .del fvarId next purity =>
        lowering_cases emitted [Direct.emitBasicBlock] with _ nextStatements
        subst emitted
        exact .cons (.expression _) (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .setTag fvarId tag next purity =>
        lowering_cases emitted [Direct.emitBasicBlock] with _ _ nextStatements
        subst emitted
        exact .cons (.expression _) (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .oset _ _ _ _ _
    | .uset _ _ _ _ _ =>
        lowering_cases emitted [Direct.emitBasicBlock] with _ _ _ nextStatements
        subst emitted
        exact .cons (.expression _) (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .sset objectId wordIndex offset valueId type next purity =>
        lowering_cases emitted [Direct.emitBasicBlock] with update nextStatements
        subst emitted
        exact .cons
          (declarationFreeStatement_declaredNamesAvoid (emitScalarUpdate_declarationFree hupdate))
          (emitBasicBlock_declaredNamesAvoid separation hnextStatements)
    | .cases caseData =>
        lowering_cases emitted [Direct.emitBasicBlock] with caseStatement
        subst emitted
        exact .cons (emitCases_declaredNamesAvoid separation hcaseStatement) .nil
    | .return fvarId =>
        lowering_cases emitted [Direct.emitBasicBlock] with _
        subst emitted
        exact .cons (.returnSome _) .nil
    | .jmp fvarId arguments =>
        obtain ⟨join, _, _, -, -, -, hassignments, rfl⟩ := Direct.emitBasicBlock_jmp_ok emitted
        exact (declarationFreeStatements_declaredNamesAvoid
          (jumpAssignments_declarationFree hassignments)).append
            (.cons (.gotoStatement (Direct.binderName join.binderName)) .nil)
    | .unreach type =>
        simp only [Direct.emitBasicBlock] at emitted
        injection emitted with statements_eq
        subst statements
        exact .cons (.expression _) .nil

  termination_by 6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Join-point bodies and continuations avoid the selected local name. -/
  theorem emitJoinPoints_declaredNamesAvoid
      {context : Direct.Context}
      {code : Code .impure}
      {selectedName : String}
      {statements : List Surface.Statement}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitJoinPoints context code = .ok statements) :
      DeclaredNamesAvoidStatements selectedName statements := by
    match code with
    | .jp (.mk type name params value bodyCode) next =>
        lowering_cases emitted [Direct.emitJoinPoints] with body rest
        subst emitted
        exact .cons
          (.label (Direct.binderName name) (.cons (emitCode_declaredNamesAvoid separation hbody) .nil))
          (emitJoinPoints_declaredNamesAvoid separation hrest)
    | .let _ next
    | .oset _ _ _ next _
    | .uset _ _ _ next _
    | .sset _ _ _ _ _ next _
    | .setTag _ _ next _
    | .inc _ _ _ _ next _
    | .dec _ _ _ _ _ next _
    | .del _ next _ =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .fun declaration next purity =>
        cases purity
    | .jmp _ _
    | .cases _
    | .return _
    | .unreach _ =>
        simp only [Direct.emitJoinPoints] at emitted
        injection emitted with statements_eq
        subst statements
        exact .nil

  termination_by 6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Code emission avoids the selected local name. -/
  theorem emitCode_declaredNamesAvoid
      {context : Direct.Context}
      {code : Code .impure}
      {selectedName : String}
      {statement : Surface.Statement}
      (separation : GeneratedNameSeparation selectedName)
      (emitted :
        Direct.emitCode context code = .ok statement) :
      DeclaredNamesAvoidStatement selectedName statement := by
    lowering_cases emitted [Direct.emitCode] with declarations basic joins
    subst emitted
    exact .codeBlock
      (((declareVariables_declaredNamesAvoid separation.binder_ne hdeclarations).append
          (emitBasicBlock_declaredNamesAvoid separation hbasic)).append
        (emitJoinPoints_declaredNamesAvoid separation hjoins))

  termination_by 6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end CertiLean.EmitC.OwnershipIncrementGeneratedNames
