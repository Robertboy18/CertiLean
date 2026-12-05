/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Names

/-!
# Generated local-name separation for ownership calls

This module proves that the Lean-to-C emitter only introduces
automatic declarations whose source names differ from the selected ownership
runtime operation. The generic Surface-C-to-Clight lifting remains isolated in
`OwnershipIncrementNames`.
-/

namespace LeanCodegen.EmitC.OwnershipIncrementGeneratedNames

open Lean
open Lean.Compiler.LCNF
open OwnershipIncrementNames

/--
A successful monadic statement map is declaration-free when every emitted
element is declaration-free.
-/
theorem mapM_declarationFree
    {emit : α → Direct.EmitResult Surface.Statement}
    (inputs : List α)
    (free :
      ∀ input statement,
        emit input = .ok statement →
          ToClight.DeclarationFreeStatement statement)
    {statements : List Surface.Statement}
    (emitted : inputs.mapM emit = .ok statements) :
    ToClight.DeclarationFreeStatements statements := by
  induction inputs generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | cons input inputs inductionHypothesis =>
      cases headEmission : emit input with
      | error error =>
          simp only [List.mapM_cons, headEmission] at emitted
          cases emitted
      | ok statement =>
          cases tailEmission : inputs.mapM emit with
          | error error =>
              simp only [List.mapM_cons, headEmission, tailEmission]
                at emitted
              cases emitted
          | ok tail =>
              have headFree := free input statement headEmission
              have tailFree := inductionHypothesis tailEmission
              simp only [List.mapM_cons, headEmission, tailEmission]
                at emitted
              injection emitted with statements_eq
              subst statements
              exact .cons headFree tailFree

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
    cases literalEmission : Direct.natLiteral context index with
    | error error =>
        simp only [literalEmission] at statementEmission
        cases statementEmission
    | ok literal =>
        simp only [literalEmission] at statementEmission
        injection statementEmission with statement_eq
        subst statement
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
  cases literalEmission : Direct.natLiteral context index with
  | error error =>
      simp only [literalEmission] at statementEmission
      cases statementEmission
  | ok literal =>
      simp only [literalEmission] at statementEmission
      injection statementEmission with statement_eq
      subst statement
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
  cases literalEmission : Direct.natLiteral context index with
  | error error =>
      simp only [literalEmission] at statementEmission
      cases statementEmission
  | ok literal =>
      simp only [literalEmission] at statementEmission
      injection statementEmission with statement_eq
      subst statement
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
    {emit : α → Direct.EmitResult (Option Surface.Statement)}
    {selectedName : String}
    (inputs : List α)
    (safe :
      ∀ input statement,
        emit input = .ok (some statement) →
          DeclaredNamesAvoidStatement selectedName statement)
    {statements : List Surface.Statement}
    (emitted : inputs.filterMapM emit = .ok statements) :
    DeclaredNamesAvoidStatements selectedName statements := by
  induction inputs generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | cons input inputs inductionHypothesis =>
      cases headEmission : emit input with
      | error error =>
          simp only [List.filterMapM_cons, headEmission] at emitted
          cases emitted
      | ok optionalStatement =>
          cases optionalStatement with
          | none =>
              have tailEmission :
                  inputs.filterMapM emit = .ok statements := by
                simpa only [List.filterMapM_cons, headEmission,
                  Bind.bind, Except.bind, Pure.pure,
                  Except.pure] using emitted
              exact inductionHypothesis tailEmission
          | some statement =>
              cases tailEmission : inputs.filterMapM emit with
              | error error =>
                  simp only [List.filterMapM_cons, headEmission,
                    tailEmission] at emitted
                  cases emitted
              | ok tail =>
                  have headSafe := safe input statement headEmission
                  have tailSafe := inductionHypothesis tailEmission
                  simp only [List.filterMapM_cons, headEmission,
                    tailEmission] at emitted
                  injection emitted with statements_eq
                  subst statements
                  exact .cons headSafe tailSafe

open LeanCodegen.EmitC.ConstructorCorrespondence
  (TailCallTriple IndexedTailCallTriple emitTailAssignment emitTailDeclaration emitTailCopy)

/-- Direct self-tail assignments contain no automatic declarations. -/
theorem emitTailAssignment_declarationFree
    (triple : TailCallTriple)
    (statement : Surface.Statement)
    (emitted :
      emitTailAssignment triple = .ok (some statement)) :
    ToClight.DeclarationFreeStatement statement := by
  rcases triple with ⟨⟨parameter, argument⟩, surfaceArgument⟩
  cases same :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailAssignment, same, ite_true] at emitted
      cases emitted
  | false =>
      cases parameterEmission :
          Direct.parameterExpression parameter with
      | error error =>
          simp only [emitTailAssignment, same, Bool.false_eq_true,
            ↓reduceIte, parameterEmission] at emitted
          cases emitted
      | ok expression =>
          simp only [emitTailAssignment, same, Bool.false_eq_true,
            ↓reduceIte, parameterEmission] at emitted
          injection emitted with optional_eq
          injection optional_eq with statement_eq
          subst statement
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
  rcases triple with
    ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
  cases same :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailDeclaration, same, ite_true] at emitted
      cases emitted
  | false =>
      cases typeEmission : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailDeclaration, same,
            Bool.false_eq_true, ↓reduceIte, typeEmission] at emitted
          cases emitted
      | ok type =>
          simp only [emitTailDeclaration, same,
            Bool.false_eq_true, ↓reduceIte, typeEmission] at emitted
          injection emitted with optional_eq
          injection optional_eq with statement_eq
          subst statement
          exact .declareAutomatic _ _ _ (temporary_ne index)

/-- Copies out of buffered self-tail temporaries declare no locals. -/
theorem emitTailCopy_declarationFree
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (emitted :
      emitTailCopy triple = .ok (some statement)) :
    ToClight.DeclarationFreeStatement statement := by
  rcases triple with
    ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
  cases same :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailCopy, same, ite_true] at emitted
      cases emitted
  | false =>
      cases typeEmission : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailCopy, same, Bool.false_eq_true,
            ↓reduceIte, typeEmission] at emitted
          cases emitted
      | ok type =>
          cases parameterEmission :
              Direct.parameterExpression parameter with
          | error error =>
              simp only [emitTailCopy, same, Bool.false_eq_true,
                ↓reduceIte, typeEmission, parameterEmission] at emitted
              cases emitted
          | ok expression =>
              simp only [emitTailCopy, same, Bool.false_eq_true,
                ↓reduceIte, typeEmission, parameterEmission] at emitted
              injection emitted with optional_eq
              injection optional_eq with statement_eq
              subst statement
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
    DeclaredNamesAvoidStatements selectedName statements := by
  induction parameters generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | cons parameter parameters inductionHypothesis =>
      cases typeEmission : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, typeEmission] at emitted
          cases emitted
      | ok type =>
          cases restEmission :
              parameters.mapM (fun parameter => do
                return Surface.Statement.declare .automatic
                  (← Direct.ofImpureType parameter.type)
                  (Direct.binderName parameter.binderName) none) with
          | error error =>
              simp only [List.mapM_cons, typeEmission, restEmission]
                at emitted
              cases emitted
          | ok rest =>
              have restSafe := inductionHypothesis restEmission
              simp only [List.mapM_cons, typeEmission, restEmission]
                at emitted
              injection emitted with statements_eq
              subst statements
              exact .cons
                (.declareAutomatic _ _ _ (binder_ne parameter.binderName))
                restSafe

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
          cases typeEmission : Direct.ofImpureType declaration.type with
          | error error =>
              simp only [Direct.declareVariables, tailCall,
                Bool.false_eq_true, ↓reduceIte, typeEmission] at emitted
              cases emitted
          | ok type =>
              cases restEmission :
                  Direct.declareVariables context next with
              | error error =>
                  simp only [Direct.declareVariables, tailCall,
                    Bool.false_eq_true, ↓reduceIte, typeEmission,
                    restEmission] at emitted
                  cases emitted
              | ok rest =>
                  have restSafe :=
                    declareVariables_declaredNamesAvoid
                      binder_ne restEmission
                  simp only [Direct.declareVariables, tailCall,
                    Bool.false_eq_true, ↓reduceIte, typeEmission,
                    restEmission] at emitted
                  injection emitted with statements_eq
                  subst statements
                  exact .cons
                    (.declareAutomatic _ _ _
                      (binder_ne declaration.binderName))
                    restSafe
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      cases parameterEmission :
          declaration.params.toList.mapM (fun parameter => do
            return Surface.Statement.declare .automatic
              (← Direct.ofImpureType parameter.type)
              (Direct.binderName parameter.binderName) none) with
      | error error =>
          simp only [Direct.declareVariables, parameterEmission] at emitted
          cases emitted
      | ok parameterStatements =>
          cases restEmission :
              Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, parameterEmission,
                restEmission] at emitted
              cases emitted
          | ok rest =>
              have parametersSafe :=
                parameterDeclarations_declaredNamesAvoid
                  binder_ne declaration.params.toList parameterEmission
              have restSafe :=
                declareVariables_declaredNamesAvoid binder_ne restEmission
              simp only [Direct.declareVariables, parameterEmission,
                restEmission] at emitted
              injection emitted with statements_eq
              subst statements
              exact parametersSafe.append restSafe
  | .jmp fvarId arguments =>
      simp only [Direct.declareVariables] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | .cases caseData =>
      simp only [Direct.declareVariables] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | .return fvarId =>
      simp only [Direct.declareVariables] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | .unreach type =>
      simp only [Direct.declareVariables] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | .oset objectId index argument next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .uset objectId index valueId next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .sset objectId wordIndex offset valueId type next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .setTag fvarId tag next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .inc fvarId count check persistent next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .dec fvarId count check persistent objects next purity =>
      have nextEmission :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using emitted
      exact declareVariables_declaredNamesAvoid binder_ne nextEmission
  | .del fvarId next purity =>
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
    ToClight.DeclarationFreeStatements statements := by
  induction assignments generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at emitted
      injection emitted with statements_eq
      subst statements
      exact .nil
  | cons assignment assignments inductionHypothesis =>
      cases parameterEmission :
          Direct.parameterExpression assignment.1 with
      | error error =>
          simp only [List.mapM_cons, parameterEmission] at emitted
          cases emitted
      | ok parameter =>
          cases restEmission :
              assignments.mapM (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) with
          | error error =>
              simp only [List.mapM_cons, parameterEmission,
                restEmission] at emitted
              cases emitted
          | ok rest =>
              have restFree := inductionHypothesis restEmission
              simp only [List.mapM_cons, parameterEmission,
                restEmission] at emitted
              injection emitted with statements_eq
              subst statements
              exact .cons (.assign _ _) restFree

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
    | [.ctorAlt info code] =>
        cases bodyEmission : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted
            cases emitted
        | ok body =>
            have bodySafe :=
              emitCode_declaredNamesAvoid separation bodyEmission
            cases replaceFinal <;>
              simp only [Direct.emitSwitchArms, bodyEmission] at emitted <;>
              injection emitted with arms_eq <;>
              subst arms
            · exact .cons (some info.cidx)
                (.cons bodySafe .nil) .nil
            · exact .cons none (.cons bodySafe .nil) .nil
    | [.default code] =>
        cases bodyEmission : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted
            cases emitted
        | ok body =>
            have bodySafe :=
              emitCode_declaredNamesAvoid separation bodyEmission
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted
            injection emitted with arms_eq
            subst arms
            exact .cons none (.cons bodySafe .nil) .nil
    | .ctorAlt info code :: next :: alternatives =>
        cases bodyEmission : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted
            cases emitted
        | ok body =>
            cases restEmission :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, bodyEmission,
                  restEmission] at emitted
                cases emitted
            | ok rest =>
                have bodySafe :=
                  emitCode_declaredNamesAvoid separation bodyEmission
                have restSafe :=
                  emitSwitchArms_declaredNamesAvoid
                    separation restEmission
                simp only [Direct.emitSwitchArms, bodyEmission,
                  restEmission] at emitted
                injection emitted with arms_eq
                subst arms
                exact .cons (some info.cidx)
                  (.cons bodySafe .nil) restSafe
    | .default code :: next :: alternatives =>
        cases bodyEmission : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, bodyEmission] at emitted
            cases emitted
        | ok body =>
            cases restEmission :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, bodyEmission,
                  restEmission] at emitted
                cases emitted
            | ok rest =>
                have bodySafe :=
                  emitCode_declaredNamesAvoid separation bodyEmission
                have restSafe :=
                  emitSwitchArms_declaredNamesAvoid
                    separation restEmission
                simp only [Direct.emitSwitchArms, bodyEmission,
                  restEmission] at emitted
                injection emitted with arms_eq
                subst arms
                exact .cons none (.cons bodySafe .nil) restSafe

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
      cases armsEmission :
          Direct.emitSwitchArms context
            (Direct.switchReplacesFinal alternatives)
            alternatives with
      | error error =>
          rw [armsEmission] at switchEmission
          cases switchEmission
      | ok arms =>
          have armsSafe :=
            emitSwitchArms_declaredNamesAvoid
              separation armsEmission
          rw [armsEmission] at switchEmission
          injection switchEmission with statement_eq
          subst statement
          exact .switch tag armsSafe
    match alternatives with
    | [] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)
    | [.ctorAlt info code] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)
    | [.default code] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] =>
        cases thenEmission : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, thenEmission] at emitted
            cases emitted
        | ok thenBranch =>
            cases elseEmission : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, thenEmission,
                  elseEmission] at emitted
                cases emitted
            | ok elseBranch =>
                cases literalEmission :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, thenEmission,
                      elseEmission, literalEmission] at emitted
                    cases emitted
                | ok literal =>
                    have thenSafe :=
                      emitCode_declaredNamesAvoid separation thenEmission
                    have elseSafe :=
                      emitCode_declaredNamesAvoid separation elseEmission
                    simp only [Direct.emitCaseAlternatives, thenEmission,
                      elseEmission, literalEmission] at emitted
                    injection emitted with statement_eq
                    subst statement
                    exact .ifThenElse _ _ thenSafe elseSafe
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        cases thenEmission : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, thenEmission] at emitted
            cases emitted
        | ok thenBranch =>
            cases elseEmission : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, thenEmission,
                  elseEmission] at emitted
                cases emitted
            | ok elseBranch =>
                cases literalEmission :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, thenEmission,
                      elseEmission, literalEmission] at emitted
                    cases emitted
                | ok literal =>
                    have thenSafe :=
                      emitCode_declaredNamesAvoid separation thenEmission
                    have elseSafe :=
                      emitCode_declaredNamesAvoid separation elseEmission
                    simp only [Direct.emitCaseAlternatives, thenEmission,
                      elseEmission, literalEmission] at emitted
                    injection emitted with statement_eq
                    subst statement
                    exact .ifThenElse _ _ thenSafe elseSafe
    | .default firstCode :: second :: [] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)
    | first :: second :: third :: remaining =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using emitted)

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
        cases tagEmission : Direct.emitTag context discriminant with
        | error error =>
            simp only [Direct.emitCases, tagEmission] at emitted
            cases emitted
        | ok tag =>
            simp only [Direct.emitCases, tagEmission] at emitted
            exact emitCaseAlternatives_declaredNamesAvoid
              separation emitted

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
            cases tailEmission :
                Direct.emitTailCall context declaration with
            | error error =>
                simp only [Direct.emitBasicBlock, tailCall,
                  tailEmission] at emitted
                cases emitted
            | ok tailStatements =>
                have tailSafe :=
                  emitTailCall_declaredNamesAvoid
                    separation.temporary_ne tailEmission
                simp only [Direct.emitBasicBlock, tailCall,
                  tailEmission] at emitted
                injection emitted with statements_eq
                subst statements
                exact tailSafe
        | false =>
            cases letEmission : Direct.emitLet context declaration with
            | error error =>
                simp only [Direct.emitBasicBlock, tailCall,
                  Bool.false_eq_true, ↓reduceIte, letEmission] at emitted
                cases emitted
            | ok letStatements =>
                cases nextEmission :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, tailCall,
                      Bool.false_eq_true, ↓reduceIte, letEmission,
                      nextEmission] at emitted
                    cases emitted
                | ok nextStatements =>
                    have letSafe :=
                      emitLet_declaredNamesAvoid
                        separation.argumentArray_ne letEmission
                    have nextSafe :=
                      emitBasicBlock_declaredNamesAvoid
                        separation nextEmission
                    simp only [Direct.emitBasicBlock, tailCall,
                      Bool.false_eq_true, ↓reduceIte, letEmission,
                      nextEmission] at emitted
                    injection emitted with statements_eq
                    subst statements
                    exact letSafe.append nextSafe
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
            cases incrementEmission :
                Direct.emitIncrement context fvarId count check with
            | error error =>
                simp only [Direct.emitBasicBlock, incrementEmission]
                  at emitted
                cases emitted
            | ok increment =>
                cases nextEmission :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, incrementEmission,
                      nextEmission] at emitted
                    cases emitted
                | ok nextStatements =>
                    have incrementSafe :
                        DeclaredNamesAvoidStatement
                          selectedName increment :=
                      declarationFreeStatement_declaredNamesAvoid
                        (emitIncrement_declarationFree incrementEmission)
                    have nextSafe :=
                      emitBasicBlock_declaredNamesAvoid
                        separation nextEmission
                    simp only [Direct.emitBasicBlock, incrementEmission,
                      nextEmission] at emitted
                    injection emitted with statements_eq
                    subst statements
                    exact .cons incrementSafe nextSafe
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
            cases decrementEmission :
                Direct.emitDecrement
                  context fvarId count check objects with
            | error error =>
                simp only [Direct.emitBasicBlock, decrementEmission]
                  at emitted
                cases emitted
            | ok decrement =>
                cases nextEmission :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, decrementEmission,
                      nextEmission] at emitted
                    cases emitted
                | ok nextStatements =>
                    have decrementSafe :
                        DeclaredNamesAvoidStatement
                          selectedName decrement :=
                      declarationFreeStatement_declaredNamesAvoid
                        (emitDecrement_declarationFree decrementEmission)
                    have nextSafe :=
                      emitBasicBlock_declaredNamesAvoid
                        separation nextEmission
                    simp only [Direct.emitBasicBlock, decrementEmission,
                      nextEmission] at emitted
                    injection emitted with statements_eq
                    subst statements
                    exact .cons decrementSafe nextSafe
    | .del fvarId next purity =>
        cases localEmission : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, localEmission] at emitted
            cases emitted
        | ok value =>
            cases nextEmission :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, localEmission,
                  nextEmission] at emitted
                cases emitted
            | ok nextStatements =>
                have nextSafe :=
                  emitBasicBlock_declaredNamesAvoid separation nextEmission
                simp only [Direct.emitBasicBlock, localEmission,
                  nextEmission] at emitted
                injection emitted with statements_eq
                subst statements
                exact .cons (.expression _) nextSafe
    | .setTag fvarId tag next purity =>
        cases localEmission : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, localEmission] at emitted
            cases emitted
        | ok value =>
            cases tagEmission : Direct.natLiteral context tag with
            | error error =>
                simp only [Direct.emitBasicBlock, localEmission,
                  tagEmission] at emitted
                cases emitted
            | ok tagExpression =>
                cases nextEmission :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, localEmission,
                      tagEmission, nextEmission] at emitted
                    cases emitted
                | ok nextStatements =>
                    have nextSafe :=
                      emitBasicBlock_declaredNamesAvoid
                        separation nextEmission
                    simp only [Direct.emitBasicBlock, localEmission,
                      tagEmission, nextEmission] at emitted
                    injection emitted with statements_eq
                    subst statements
                    exact .cons (.expression _) nextSafe
    | .oset objectId index argument next purity =>
        cases objectEmission : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, objectEmission] at emitted
            cases emitted
        | ok object =>
            cases valueEmission : Direct.emitArg context argument with
            | error error =>
                simp only [Direct.emitBasicBlock, objectEmission,
                  valueEmission] at emitted
                cases emitted
            | ok value =>
                cases indexEmission : Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, objectEmission,
                      valueEmission, indexEmission] at emitted
                    cases emitted
                | ok indexExpression =>
                    cases nextEmission :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, objectEmission,
                          valueEmission, indexEmission, nextEmission]
                          at emitted
                        cases emitted
                    | ok nextStatements =>
                        have nextSafe :=
                          emitBasicBlock_declaredNamesAvoid
                            separation nextEmission
                        simp only [Direct.emitBasicBlock, objectEmission,
                          valueEmission, indexEmission, nextEmission]
                          at emitted
                        injection emitted with statements_eq
                        subst statements
                        exact .cons (.expression _) nextSafe
    | .uset objectId index valueId next purity =>
        cases objectEmission : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, objectEmission] at emitted
            cases emitted
        | ok object =>
            cases valueEmission : context.local valueId with
            | error error =>
                simp only [Direct.emitBasicBlock, objectEmission,
                  valueEmission] at emitted
                cases emitted
            | ok value =>
                cases indexEmission : Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, objectEmission,
                      valueEmission, indexEmission] at emitted
                    cases emitted
                | ok indexExpression =>
                    cases nextEmission :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, objectEmission,
                          valueEmission, indexEmission, nextEmission]
                          at emitted
                        cases emitted
                    | ok nextStatements =>
                        have nextSafe :=
                          emitBasicBlock_declaredNamesAvoid
                            separation nextEmission
                        simp only [Direct.emitBasicBlock, objectEmission,
                          valueEmission, indexEmission, nextEmission]
                          at emitted
                        injection emitted with statements_eq
                        subst statements
                        exact .cons (.expression _) nextSafe
    | .sset objectId wordIndex offset valueId type next purity =>
        cases updateEmission :
            Direct.emitScalarUpdate
              context objectId wordIndex offset valueId type with
        | error error =>
            simp only [Direct.emitBasicBlock, updateEmission] at emitted
            cases emitted
        | ok update =>
            cases nextEmission :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, updateEmission,
                  nextEmission] at emitted
                cases emitted
            | ok nextStatements =>
                have updateSafe :
                    DeclaredNamesAvoidStatement selectedName update :=
                  declarationFreeStatement_declaredNamesAvoid
                    (emitScalarUpdate_declarationFree updateEmission)
                have nextSafe :=
                  emitBasicBlock_declaredNamesAvoid separation nextEmission
                simp only [Direct.emitBasicBlock, updateEmission,
                  nextEmission] at emitted
                injection emitted with statements_eq
                subst statements
                exact .cons updateSafe nextSafe
    | .cases caseData =>
        cases casesEmission : Direct.emitCases context caseData with
        | error error =>
            simp only [Direct.emitBasicBlock, casesEmission] at emitted
            cases emitted
        | ok caseStatement =>
            have caseSafe :=
              emitCases_declaredNamesAvoid separation casesEmission
            simp only [Direct.emitBasicBlock, casesEmission] at emitted
            injection emitted with statements_eq
            subst statements
            exact .cons caseSafe .nil
    | .return fvarId =>
        cases localEmission : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, localEmission] at emitted
            cases emitted
        | ok value =>
            simp only [Direct.emitBasicBlock, localEmission] at emitted
            injection emitted with statements_eq
            subst statements
            exact .cons (.returnSome _) .nil
    | .jmp fvarId arguments =>
        cases joinLookup : context.joinInfo fvarId with
        | none =>
            simp only [Direct.emitBasicBlock, joinLookup] at emitted
            cases emitted
        | some join =>
            cases arity :
                arguments.size != join.params.size with
            | true =>
                simp only [Direct.emitBasicBlock, joinLookup, arity,
                  ite_true] at emitted
                cases emitted
            | false =>
                cases valuesEmission : Direct.emitArgs context arguments with
                | error error =>
                    simp only [Direct.emitBasicBlock, joinLookup, arity,
                      Bool.false_eq_true, ↓reduceIte, valuesEmission]
                      at emitted
                    cases emitted
                | ok values =>
                    cases assignmentEmission :
                        (join.params.toList.zip values).mapM
                          (fun assignment => do
                            return Surface.Statement.assign
                              (← Direct.parameterExpression assignment.1)
                              assignment.2) with
                    | error error =>
                        simp only [Direct.emitBasicBlock, joinLookup,
                          arity, Bool.false_eq_true, ↓reduceIte,
                          valuesEmission, Bind.bind, Except.bind] at emitted
                        erw [assignmentEmission] at emitted
                        cases emitted
                    | ok assignments =>
                        have assignmentsSafe :
                            DeclaredNamesAvoidStatements
                              selectedName assignments :=
                          declarationFreeStatements_declaredNamesAvoid
                            (jumpAssignments_declarationFree
                              assignmentEmission)
                        simp only [Direct.emitBasicBlock, joinLookup,
                          arity, Bool.false_eq_true, ↓reduceIte,
                          valuesEmission, Bind.bind, Except.bind] at emitted
                        erw [assignmentEmission] at emitted
                        injection emitted with statements_eq
                        subst statements
                        exact assignmentsSafe.append
                          (.cons
                            (.gotoStatement
                              (Direct.binderName join.binderName))
                            .nil)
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
        cases bodyEmission : Direct.emitCode context bodyCode with
        | error error =>
            simp only [Direct.emitJoinPoints, bodyEmission] at emitted
            cases emitted
        | ok body =>
            cases restEmission :
                Direct.emitJoinPoints context next with
            | error error =>
                simp only [Direct.emitJoinPoints, bodyEmission,
                  restEmission] at emitted
                cases emitted
            | ok rest =>
                have bodySafe :=
                  emitCode_declaredNamesAvoid separation bodyEmission
                have restSafe :=
                  emitJoinPoints_declaredNamesAvoid
                    separation restEmission
                simp only [Direct.emitJoinPoints, bodyEmission,
                  restEmission] at emitted
                injection emitted with statements_eq
                subst statements
                exact .cons
                  (.label (Direct.binderName name)
                    (.cons bodySafe .nil))
                  restSafe
    | .let declaration next =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .fun declaration next purity =>
        cases purity
    | .jmp fvarId arguments =>
        simp only [Direct.emitJoinPoints] at emitted
        injection emitted with statements_eq
        subst statements
        exact .nil
    | .cases caseData =>
        simp only [Direct.emitJoinPoints] at emitted
        injection emitted with statements_eq
        subst statements
        exact .nil
    | .return fvarId =>
        simp only [Direct.emitJoinPoints] at emitted
        injection emitted with statements_eq
        subst statements
        exact .nil
    | .unreach type =>
        simp only [Direct.emitJoinPoints] at emitted
        injection emitted with statements_eq
        subst statements
        exact .nil
    | .oset objectId index argument next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .uset objectId index valueId next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .sset objectId wordIndex offset valueId type next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .setTag fvarId tag next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .inc fvarId count check persistent next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .dec fvarId count check persistent objects next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission
    | .del fvarId next purity =>
        have nextEmission :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using emitted
        exact emitJoinPoints_declaredNamesAvoid separation nextEmission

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
    cases declarationEmission :
        Direct.declareVariables context code with
    | error error =>
        simp only [Direct.emitCode, declarationEmission] at emitted
        cases emitted
    | ok declarations =>
        cases basicEmission :
            Direct.emitBasicBlock context code with
        | error error =>
            simp only [Direct.emitCode, declarationEmission,
              basicEmission] at emitted
            cases emitted
        | ok basic =>
            cases joinEmission :
                Direct.emitJoinPoints context code with
            | error error =>
                simp only [Direct.emitCode, declarationEmission,
                  basicEmission, joinEmission] at emitted
                cases emitted
            | ok joins =>
                have declarationsSafe :=
                  declareVariables_declaredNamesAvoid
                    separation.binder_ne declarationEmission
                have basicSafe :=
                  emitBasicBlock_declaredNamesAvoid
                    separation basicEmission
                have joinsSafe :=
                  emitJoinPoints_declaredNamesAvoid
                    separation joinEmission
                simp only [Direct.emitCode, declarationEmission,
                  basicEmission, joinEmission] at emitted
                injection emitted with statement_eq
                subst statement
                exact .codeBlock
                  ((declarationsSafe.append basicSafe).append joinsSafe)

  termination_by 6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end LeanCodegen.EmitC.OwnershipIncrementGeneratedNames
