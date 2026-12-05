/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Ready.Basic
import LeanCodegen.EmitC.Resolve
import LeanCodegen.ToClight.Labels
import LeanCodegen.EmitC.TailCall

/-!
# Generated-label readiness

Control-flow labels come only from LCNF binder names. This module gives the exact
label inventory of a declaration as the emitter walks it, proves that a reserved
label distinct from every binder name is fresh, and checks the labels of every
declaration retained after Lean's internalization pass.
-/

/-!
## Generated-label readiness

This module connects the label inventory of real impure LCNF to
the labels declared by `Direct.emitCode`. The inventory follows the emitter's
control flow exactly: a recognized tail call ends basic-block emission, case
alternative bodies contribute their complete emitted labels, and join-point
bodies are emitted after the enclosing basic block.
-/

namespace LeanCodegen.EmitC.GeneratedLabelReadiness

open Lean
open Lean.Compiler.LCNF

mutual

  /--
  Labels emitted by a source-order list of case alternatives.
  -/
  def Alternatives.emittedLabels
      (context : Direct.Context) :
      List (Alt .impure) → List String
    | [] =>
        []
    | .ctorAlt _ code :: alternatives
    | .default code :: alternatives =>
        Code.emittedLabels context code ++
          Alternatives.emittedLabels context alternatives

  termination_by alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Labels emitted while constructing the executable basic block of a
  code node.
  -/
  def Code.basicBlockLabels
      (context : Direct.Context) :
      Code .impure → List String
    | .jp (k := next) .. =>
        Code.basicBlockLabels context next
    | code@(.let _ next) =>
        if Direct.isTailCall context code then
          []
        else
          Code.basicBlockLabels context next
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. =>
        Code.basicBlockLabels context next
    | .cases (.mk _ _ _ ⟨alternatives⟩) =>
        Alternatives.emittedLabels context alternatives
    | .return ..
    | .jmp ..
    | .unreach .. =>
        []

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Labels emitted by the join-point suffix of a code node.
  -/
  def Code.joinPointLabels
      (context : Direct.Context) :
      Code .impure → List String
    | .jp (.mk _ name _ _ bodyCode) next =>
        Direct.binderName name ::
          (Code.emittedLabels context bodyCode ++
            Code.joinPointLabels context next)
    | .let (k := next) ..
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. =>
        Code.joinPointLabels context next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. =>
        []

  termination_by code =>
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Source-order label inventory emitted for code. -/
  def Code.emittedLabels
      (context : Direct.Context)
      (code : Code .impure) : List String :=
    Code.basicBlockLabels context code ++
      Code.joinPointLabels context code

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/--
The complete label inventory generated from one code value contains
no duplicate C labels.

This is the exact post-internalization freshness property required by generated
`goto` execution. It is stated over the context-sensitive inventory,
so recognized self-tail calls and every nested case/join body are covered.
-/
def Code.GeneratedLabelsUnique
    (context : Direct.Context)
    (code : Code .impure) : Prop :=
  (Code.emittedLabels context code).Nodup

/-- Surface-C label inventories distribute over statement-list append. -/
theorem surfaceDeclaredLabels_append
    (left right : List Surface.Statement) :
    Surface.Statements.declaredLabels (left ++ right) =
      Surface.Statements.declaredLabels left ++
        Surface.Statements.declaredLabels right := by
  induction left with
  | nil =>
      rfl
  | cons statement statements inductionHypothesis =>
      simp only [List.cons_append, Surface.Statements.declaredLabels,
        inductionHypothesis, List.append_assoc]

/--
The declarations allocated for join parameters contain no C labels.
-/
theorem parameterDeclarations_declaredLabels
    {parameters : List (Param .impure)}
    {statements : List Surface.Statement}
    (hemitted :
      parameters.mapM (fun parameter => do
        return Surface.Statement.declare .automatic
          (← Direct.ofImpureType parameter.type)
          (Direct.binderName parameter.binderName) none) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  induction parameters generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | cons parameter parameters inductionHypothesis =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [List.mapM_cons, htype] at hemitted
          cases hemitted
      | ok type =>
          cases hrest :
              parameters.mapM (fun parameter => do
                return Surface.Statement.declare .automatic
                  (← Direct.ofImpureType parameter.type)
                  (Direct.binderName parameter.binderName) none) with
          | error error =>
              simp only [List.mapM_cons, htype, hrest] at hemitted
              cases hemitted
          | ok rest =>
              have hrestLabels :=
                inductionHypothesis hrest
              simp only [List.mapM_cons, htype, hrest] at hemitted
              injection hemitted with hequal
              subst statements
              simp [Surface.Statements.declaredLabels,
                Surface.Statement.declaredLabels, hrestLabels]

/-- Variable-allocation declarations contain no C labels. -/
theorem declareVariables_declaredLabels
    {context : Direct.Context}
    {code : Code .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.declareVariables context code = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  match code with
  | .let declaration next =>
      cases htail :
          Direct.isTailCall context (.let declaration next) with
      | true =>
          simp only [Direct.declareVariables, htail, ite_eq_left]
            at hemitted
          injection hemitted with hequal
          subst statements
          rfl
      | false =>
          cases htype : Direct.ofImpureType declaration.type with
          | error error =>
              simp only [Direct.declareVariables, htail,
                Bool.false_eq_true, ↓reduceIte, htype] at hemitted
              cases hemitted
          | ok type =>
              cases hrest :
                  Direct.declareVariables context next with
              | error error =>
                  simp only [Direct.declareVariables, htail,
                    Bool.false_eq_true, ↓reduceIte, htype, hrest]
                    at hemitted
                  cases hemitted
              | ok rest =>
                  have hrestLabels :=
                    declareVariables_declaredLabels hrest
                  simp only [Direct.declareVariables, htail,
                    Bool.false_eq_true, ↓reduceIte, htype, hrest]
                    at hemitted
                  injection hemitted with hequal
                  subst statements
                  simp [Surface.Statements.declaredLabels,
                    Surface.Statement.declaredLabels, hrestLabels]
  | .fun declaration next purity =>
      cases purity
  | .jp declaration next =>
      cases hparameters :
          declaration.params.toList.mapM (fun parameter => do
            return Surface.Statement.declare .automatic
              (← Direct.ofImpureType parameter.type)
              (Direct.binderName parameter.binderName) none) with
      | error error =>
          simp only [Direct.declareVariables, hparameters]
            at hemitted
          cases hemitted
      | ok parameterStatements =>
          cases hrest :
              Direct.declareVariables context next with
          | error error =>
              simp only [Direct.declareVariables, hparameters, hrest]
                at hemitted
              cases hemitted
          | ok rest =>
              have hparameterLabels :=
                parameterDeclarations_declaredLabels hparameters
              have hrestLabels :=
                declareVariables_declaredLabels hrest
              simp only [Direct.declareVariables, hparameters, hrest]
                at hemitted
              injection hemitted with hequal
              subst statements
              rw [surfaceDeclaredLabels_append,
                hparameterLabels, hrestLabels]
              rfl
  | .jmp fvarId arguments =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | .cases caseData =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | .return fvarId =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | .unreach type =>
      simp only [Direct.declareVariables] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | .oset objectId index argument next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .uset objectId index valueId next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .sset objectId wordIndex offset valueId type next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .setTag fvarId tag next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .inc fvarId count check persistent next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .dec fvarId count check persistent objects next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext
  | .del fvarId next purity =>
      have hnext :
          Direct.declareVariables context next = .ok statements := by
        simpa only [Direct.declareVariables] using hemitted
      exact declareVariables_declaredLabels hnext

termination_by 6 * sizeOf code
decreasing_by all_goals decreasing_tactic

/--
A successful `filterMapM` has an empty label inventory when every retained
statement has an empty label inventory.
-/
theorem filterMapM_declaredLabels
    {emit : α → Direct.EmitResult (Option Surface.Statement)}
    (inputs : List α)
    (hempty :
      ∀ input statement,
        emit input = .ok (some statement) →
          statement.declaredLabels = [])
    {statements : List Surface.Statement}
    (hemitted : inputs.filterMapM emit = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  induction inputs generalizing statements with
  | nil =>
      simp only [List.filterMapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | cons input inputs inductionHypothesis =>
      cases hhead : emit input with
      | error error =>
          simp only [List.filterMapM_cons, hhead] at hemitted
          cases hemitted
      | ok optionalStatement =>
          cases optionalStatement with
          | none =>
              have htail :
                  inputs.filterMapM emit = .ok statements := by
                simpa only [List.filterMapM_cons, hhead,
                  Bind.bind, Except.bind, Pure.pure,
                  Except.pure] using hemitted
              exact inductionHypothesis htail
          | some statement =>
              cases htail : inputs.filterMapM emit with
              | error error =>
                  simp only [List.filterMapM_cons, hhead, htail]
                    at hemitted
                  cases hemitted
              | ok tail =>
                  have hstatement := hempty input statement hhead
                  have htailLabels :=
                    inductionHypothesis htail
                  simp only [List.filterMapM_cons, hhead, htail]
                    at hemitted
                  injection hemitted with hequal
                  subst statements
                  simp [Surface.Statements.declaredLabels,
                    hstatement, htailLabels]

open LeanCodegen.EmitC.ConstructorCorrespondence
  (TailCallTriple IndexedTailCallTriple emitTailAssignment emitTailDeclaration emitTailCopy)

/-- If `emitTailAssignment triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailAssignment_declaredLabels
    (triple : TailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailAssignment triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  rcases triple with ⟨⟨parameter, argument⟩, surfaceArgument⟩
  cases hsame :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailAssignment, hsame, ite_true] at hemitted
      cases hemitted
  | false =>
      cases hparameter :
          Direct.parameterExpression parameter with
      | error error =>
          simp only [emitTailAssignment, hsame, Bool.false_eq_true,
            ↓reduceIte, hparameter] at hemitted
          cases hemitted
      | ok expression =>
          simp only [emitTailAssignment, hsame, Bool.false_eq_true,
            ↓reduceIte, hparameter] at hemitted
          injection hemitted with hequal
          injection hequal with hstatement
          subst statement
          rfl

/-- If `emitTailDeclaration triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailDeclaration_declaredLabels
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailDeclaration triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  rcases triple with
    ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
  cases hsame :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailDeclaration, hsame, ite_true] at hemitted
      cases hemitted
  | false =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailDeclaration, hsame,
            Bool.false_eq_true, ↓reduceIte, htype] at hemitted
          cases hemitted
      | ok type =>
          simp only [emitTailDeclaration, hsame,
            Bool.false_eq_true, ↓reduceIte, htype] at hemitted
          injection hemitted with hequal
          injection hequal with hstatement
          subst statement
          rfl

/-- If `emitTailCopy triple` succeeds with `some statement`, then `statement` declares no labels. -/
theorem emitTailCopy_declaredLabels
    (triple : IndexedTailCallTriple)
    (statement : Surface.Statement)
    (hemitted :
      emitTailCopy triple = .ok (some statement)) :
    statement.declaredLabels = [] := by
  rcases triple with
    ⟨⟨⟨parameter, argument⟩, surfaceArgument⟩, index⟩
  cases hsame :
      Direct.parameterEqualsArgument parameter argument with
  | true =>
      simp only [emitTailCopy, hsame, ite_true] at hemitted
      cases hemitted
  | false =>
      cases htype : Direct.ofImpureType parameter.type with
      | error error =>
          simp only [emitTailCopy, hsame, Bool.false_eq_true,
            ↓reduceIte, htype] at hemitted
          cases hemitted
      | ok type =>
          cases hparameter :
              Direct.parameterExpression parameter with
          | error error =>
              simp only [emitTailCopy, hsame,
                Bool.false_eq_true, ↓reduceIte, htype, hparameter]
                at hemitted
              cases hemitted
          | ok expression =>
              simp only [emitTailCopy, hsame,
                Bool.false_eq_true, ↓reduceIte, htype, hparameter]
                at hemitted
              injection hemitted with hequal
              injection hequal with hstatement
              subst statement
              rfl

/-- A successful buffered self-tail-call emission declares no labels. -/
theorem emitTailCall_declaredLabels
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  obtain ⟨_, _, _, _, _, _, triples, _, _, _, _, _, _, _, _, _, assignmentsEmission,
    prefixEmission, rfl⟩ := SemanticBridge.emitTailCall_decompose hemitted
  rw [surfaceDeclaredLabels_append]
  cases prefixEmission with
  | direct =>
      rw [filterMapM_declaredLabels triples emitTailAssignment_declaredLabels
        assignmentsEmission]
      rfl
  | buffered declarations copies _ declarationsEmission copiesEmission =>
      simp [Surface.Statements.declaredLabels, Surface.Statement.declaredLabels,
        surfaceDeclaredLabels_append,
        filterMapM_declaredLabels triples.zipIdx emitTailDeclaration_declaredLabels
          declarationsEmission,
        filterMapM_declaredLabels triples.zipIdx emitTailCopy_declaredLabels copiesEmission]

/--
A successful monadic statement map is label-free when every emitted element
is label-free.
-/
theorem mapM_declaredLabels
    {emit : α → Direct.EmitResult Surface.Statement}
    (inputs : List α)
    (hempty :
      ∀ input statement,
        emit input = .ok statement →
          statement.declaredLabels = [])
    {statements : List Surface.Statement}
    (hemitted : inputs.mapM emit = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  induction inputs generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | cons input inputs inductionHypothesis =>
      cases hhead : emit input with
      | error error =>
          simp only [List.mapM_cons, hhead] at hemitted
          cases hemitted
      | ok statement =>
          cases htail : inputs.mapM emit with
          | error error =>
              simp only [List.mapM_cons, hhead, htail] at hemitted
              cases hemitted
          | ok tail =>
              have hstatement := hempty input statement hhead
              have htailLabels := inductionHypothesis htail
              simp only [List.mapM_cons, hhead, htail] at hemitted
              injection hemitted with hequal
              subst statements
              simp [Surface.Statements.declaredLabels,
                hstatement, htailLabels]

/-- Constructor-field stores introduce no labels. -/
theorem ctorSetStatements_declaredLabels
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List Surface.Expr}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.ctorSetStatements context target arguments =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels
    (emit := fun (argument, index) => do
      return Surface.Statement.expression
        (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
          Direct.objectSetParameterTypes
          [target, ← Direct.natLiteral context index, argument]))
    arguments.zipIdx ?_ ?_
  · intro input statement hstatement
    rcases input with ⟨argument, index⟩
    cases hliteral : Direct.natLiteral context index with
    | error error =>
        simp only [hliteral] at hstatement
        cases hstatement
    | ok literal =>
        simp only [hliteral] at hstatement
        injection hstatement with hequal
        subst statement
        rfl
  · simpa only [Direct.ctorSetStatements] using hemitted

/-- Constructor-field release statements introduce no labels. -/
theorem constructorReleases_declaredLabels
    {context : Direct.Context}
    {object : Surface.Expr}
    {indices : List Nat}
    {statements : List Surface.Statement}
    (hemitted :
      indices.mapM (fun index => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype
            "lean_ctor_release" .void Direct.ctorReleaseParameterTypes
            [object, ← Direct.natLiteral context index])) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels indices ?_ hemitted
  intro index statement hstatement
  cases hliteral : Direct.natLiteral context index with
  | error error =>
      simp only [hliteral] at hstatement
      cases hstatement
  | ok literal =>
      simp only [hliteral] at hstatement
      injection hstatement with hequal
      subst statement
      rfl

/-- Closure-environment stores introduce no labels. -/
theorem closureSetStatements_declaredLabels
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (hemitted :
      arguments.mapM (fun (argument, index) => do
        return Surface.Statement.expression
          (Direct.runtimeCallWithPrototype "lean_closure_set" .void
            Direct.objectSetParameterTypes
            [target, ← Direct.natLiteral context index, argument])) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  refine mapM_declaredLabels arguments ?_ hemitted
  intro input statement hstatement
  rcases input with ⟨argument, index⟩
  cases hliteral : Direct.natLiteral context index with
  | error error =>
      simp only [hliteral] at hstatement
      cases hstatement
  | ok literal =>
      simp only [hliteral] at hstatement
      injection hstatement with hequal
      subst statement
      rfl

/-- Ordinary let-value emission introduces no C labels. -/
theorem emitLet_declaredLabels
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  simp only [Direct.emitLet] at hemitted
  repeat' first
    | split at hemitted
    | simp_all [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq, EmitC.Utf8.Expr.bytesIsErased_eq,
        Direct.emitPartialApplication,
        Direct.emitClosureApplication,
        Direct.emitLiteral, Direct.assignment]
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statements
    simp only [Surface.Statements.declaredLabels,
      Surface.Statement.declaredLabels,
      surfaceDeclaredLabels_append, List.append_nil,
      List.nil_append] <;>
      first
      | exact ctorSetStatements_declaredLabels (by assumption)
      | exact constructorReleases_declaredLabels (by assumption)
      | exact closureSetStatements_declaredLabels (by assumption)
      | rfl

/-- Reference-count increment emission introduces no C labels. -/
theorem emitIncrement_declaredLabels
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitIncrement context fvarId count check =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitIncrement] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Reference-count decrement emission introduces no C labels. -/
theorem emitDecrement_declaredLabels
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitDecrement] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Scalar-field update emission introduces no C labels. -/
theorem emitScalarUpdate_declaredLabels
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok statement) :
    statement.declaredLabels = [] := by
  simp only [Direct.emitScalarUpdate] at hemitted
  repeat' first
    | split at hemitted
    | simp_all
  all_goals
    simp only [Bind.bind, Except.bind, Functor.map,
      Except.map] at hemitted
    repeat' first
      | split at hemitted
      | simp_all
  all_goals
    subst statement
    rfl

/-- Parameter assignments generated before a jump introduce no labels. -/
theorem jumpAssignments_declaredLabels
    {assignments : List (Param .impure × Surface.Expr)}
    {statements : List Surface.Statement}
    (hemitted :
      assignments.mapM (fun assignment => do
        return Surface.Statement.assign
          (← Direct.parameterExpression assignment.1)
          assignment.2) =
        .ok statements) :
    Surface.Statements.declaredLabels statements = [] := by
  induction assignments generalizing statements with
  | nil =>
      simp only [List.mapM_nil] at hemitted
      injection hemitted with hequal
      subst statements
      rfl
  | cons assignment assignments inductionHypothesis =>
      cases hparameter :
          Direct.parameterExpression assignment.1 with
      | error error =>
          simp only [List.mapM_cons, hparameter] at hemitted
          cases hemitted
      | ok parameter =>
          cases hrest :
              assignments.mapM (fun assignment => do
                return Surface.Statement.assign
                  (← Direct.parameterExpression assignment.1)
                  assignment.2) with
          | error error =>
              simp only [List.mapM_cons, hparameter, hrest]
                at hemitted
              cases hemitted
          | ok rest =>
              have hrestLabels :=
                inductionHypothesis hrest
              simp only [List.mapM_cons, hparameter, hrest]
                at hemitted
              injection hemitted with hequal
              subst statements
              simp [Surface.Statements.declaredLabels,
                Surface.Statement.declaredLabels, hrestLabels]

mutual

  /--
  Switch-arm emission preserves the complete alternative label
  inventory.
  -/
  theorem emitSwitchArms_declaredLabels
      {context : Direct.Context}
      {replaceFinal : Bool}
      {alternatives : List (Alt .impure)}
      {arms : List (Option Nat × List Surface.Statement)}
      (hemitted :
        Direct.emitSwitchArms context replaceFinal alternatives =
          .ok arms) :
      Surface.Arms.declaredLabels arms =
        Alternatives.emittedLabels context alternatives := by
    match alternatives with
    | [] =>
        simp only [Direct.emitSwitchArms] at hemitted
        injection hemitted with hequal
        subst arms
        simp [Surface.Arms.declaredLabels,
          Alternatives.emittedLabels]
    | [.ctorAlt info code] =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            have hbodyLabels :=
              emitCode_declaredLabels hbody
            cases replaceFinal <;>
              simp only [Direct.emitSwitchArms, hbody] at hemitted <;>
              injection hemitted with hequal <;>
              subst arms <;>
              simp [Surface.Arms.declaredLabels,
                Surface.Statements.declaredLabels,
                Alternatives.emittedLabels, hbodyLabels]
    | [.default code] =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            have hbodyLabels :=
              emitCode_declaredLabels hbody
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            injection hemitted with hequal
            subst arms
            simp [Surface.Arms.declaredLabels,
              Surface.Statements.declaredLabels,
              Alternatives.emittedLabels, hbodyLabels]
    | .ctorAlt info code :: next :: alternatives =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyLabels :=
                  emitCode_declaredLabels hbody
                have hrestLabels :=
                  emitSwitchArms_declaredLabels hrest
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst arms
                simp [Surface.Arms.declaredLabels,
                  Surface.Statements.declaredLabels,
                  Alternatives.emittedLabels, hbodyLabels,
                  hrestLabels]
    | .default code :: next :: alternatives =>
        cases hbody : Direct.emitCode context code with
        | error error =>
            simp only [Direct.emitSwitchArms, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitSwitchArms context replaceFinal
                  (next :: alternatives) with
            | error error =>
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyLabels :=
                  emitCode_declaredLabels hbody
                have hrestLabels :=
                  emitSwitchArms_declaredLabels hrest
                simp only [Direct.emitSwitchArms, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst arms
                simp [Surface.Arms.declaredLabels,
                  Surface.Statements.declaredLabels,
                  Alternatives.emittedLabels, hbodyLabels,
                  hrestLabels]

  termination_by
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  The selected conditional-or-switch representation preserves exactly the
  labels of its alternatives.
  -/
  theorem emitCaseAlternatives_declaredLabels
      {context : Direct.Context}
      {tag : Surface.Expr}
      {alternatives : List (Alt .impure)}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCaseAlternatives context tag alternatives =
          .ok statement) :
      statement.declaredLabels =
        Alternatives.emittedLabels context alternatives := by
    have switchCase
        (hswitch :
          (do
            let arms ←
              Direct.emitSwitchArms context
                (Direct.switchReplacesFinal alternatives)
                alternatives
            return Surface.Statement.switch tag arms) =
            .ok statement) :
        statement.declaredLabels =
          Alternatives.emittedLabels context alternatives := by
      cases harms :
          Direct.emitSwitchArms context
            (Direct.switchReplacesFinal alternatives)
            alternatives with
      | error error =>
          rw [harms] at hswitch
          cases hswitch
      | ok arms =>
          have harmsLabels :=
            emitSwitchArms_declaredLabels harms
          rw [harms] at hswitch
          injection hswitch with hequal
          subst statement
          simpa [Surface.Statement.declaredLabels] using harmsLabels
    match alternatives with
    | [] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)
    | [.ctorAlt info code] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)
    | [.default code] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] =>
        cases hthen : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, hthen] at hemitted
            cases hemitted
        | ok thenBranch =>
            cases helse : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, hthen, helse]
                  at hemitted
                cases hemitted
            | ok elseBranch =>
                cases hliteral :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    cases hemitted
                | ok literal =>
                    have hthenLabels :=
                      emitCode_declaredLabels hthen
                    have helseLabels :=
                      emitCode_declaredLabels helse
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    injection hemitted with hequal
                    subst statement
                    simp [Surface.Statement.declaredLabels,
                      Alternatives.emittedLabels, hthenLabels,
                      helseLabels]
    | .ctorAlt info thenCode :: .default elseCode :: [] =>
        cases hthen : Direct.emitCode context thenCode with
        | error error =>
            simp only [Direct.emitCaseAlternatives, hthen] at hemitted
            cases hemitted
        | ok thenBranch =>
            cases helse : Direct.emitCode context elseCode with
            | error error =>
                simp only [Direct.emitCaseAlternatives, hthen, helse]
                  at hemitted
                cases hemitted
            | ok elseBranch =>
                cases hliteral :
                    Direct.natLiteral context info.cidx with
                | error error =>
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    cases hemitted
                | ok literal =>
                    have hthenLabels :=
                      emitCode_declaredLabels hthen
                    have helseLabels :=
                      emitCode_declaredLabels helse
                    simp only [Direct.emitCaseAlternatives, hthen,
                      helse, hliteral] at hemitted
                    injection hemitted with hequal
                    subst statement
                    simp [Surface.Statement.declaredLabels,
                      Alternatives.emittedLabels, hthenLabels,
                      helseLabels]
    | .default firstCode :: second :: [] =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)
    | first :: second :: third :: remaining =>
        exact switchCase
          (by simpa only [Direct.emitCaseAlternatives] using hemitted)

  termination_by
    6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Case emission preserves the alternative label inventory. -/
  theorem emitCases_declaredLabels
      {context : Direct.Context}
      {cases : Cases .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCases context cases = .ok statement) :
      statement.declaredLabels =
        match cases with
        | .mk _ _ _ ⟨alternatives⟩ =>
            Alternatives.emittedLabels context alternatives := by
    match cases with
    | .mk typeName resultType discriminant ⟨alternatives⟩ =>
        cases htag : Direct.emitTag context discriminant with
        | error error =>
            simp only [Direct.emitCases, htag] at hemitted
            cases hemitted
        | ok tag =>
            simp only [Direct.emitCases, htag] at hemitted
            exact emitCaseAlternatives_declaredLabels hemitted

  termination_by
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Basic-block emission declares exactly the labels contributed by
  case bodies reached in that executable block.
  -/
  theorem emitBasicBlock_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitBasicBlock context code = .ok statements) :
      Surface.Statements.declaredLabels statements =
        Code.basicBlockLabels context code := by
    match code with
    | .let declaration next =>
        cases htail :
            Direct.isTailCall context (.let declaration next) with
        | true =>
            cases htailEmission :
                Direct.emitTailCall context declaration with
            | error error =>
                simp only [Direct.emitBasicBlock, htail,
                  htailEmission] at hemitted
                cases hemitted
            | ok tailStatements =>
                have htailLabels :=
                  emitTailCall_declaredLabels htailEmission
                simp only [Direct.emitBasicBlock, htail,
                  htailEmission] at hemitted
                injection hemitted with hequal
                subst statements
                simpa [Code.basicBlockLabels, htail] using
                  htailLabels
        | false =>
            cases hlet : Direct.emitLet context declaration with
            | error error =>
                simp only [Direct.emitBasicBlock, htail,
                  Bool.false_eq_true, ↓reduceIte, hlet] at hemitted
                cases hemitted
            | ok letStatements =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, htail,
                      Bool.false_eq_true, ↓reduceIte, hlet, hnext]
                      at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hletLabels :=
                      emitLet_declaredLabels hlet
                    have hnextLabels :=
                      emitBasicBlock_declaredLabels hnext
                    simp only [Direct.emitBasicBlock, htail,
                      Bool.false_eq_true, ↓reduceIte, hlet, hnext]
                      at hemitted
                    injection hemitted with hequal
                    subst statements
                    rw [surfaceDeclaredLabels_append, hletLabels,
                      hnextLabels]
                    simp [Code.basicBlockLabels, htail]
    | .fun declaration next purity =>
        cases purity
    | .jp declaration next =>
        have hnext :
            Direct.emitBasicBlock context next = .ok statements := by
          simpa only [Direct.emitBasicBlock] using hemitted
        simpa only [Code.basicBlockLabels] using
          emitBasicBlock_declaredLabels hnext
    | .inc fvarId count check persistent next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using
                hemitted
            simpa only [Code.basicBlockLabels] using
              emitBasicBlock_declaredLabels hnext
        | false =>
            cases hincrement :
                Direct.emitIncrement context fvarId count check with
            | error error =>
                simp only [Direct.emitBasicBlock, hincrement]
                  at hemitted
                cases hemitted
            | ok increment =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hincrement,
                      hnext] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hincrementLabels :=
                      emitIncrement_declaredLabels hincrement
                    have hnextLabels :=
                      emitBasicBlock_declaredLabels hnext
                    simp only [Direct.emitBasicBlock, hincrement,
                      hnext] at hemitted
                    injection hemitted with hequal
                    subst statements
                    simp [Surface.Statements.declaredLabels,
                      hincrementLabels, hnextLabels,
                      Code.basicBlockLabels]
    | .dec fvarId count check persistent objects next purity =>
        cases persistent with
        | true =>
            have hnext :
                Direct.emitBasicBlock context next =
                  .ok statements := by
              simpa only [Direct.emitBasicBlock, ite_true] using
                hemitted
            simpa only [Code.basicBlockLabels] using
              emitBasicBlock_declaredLabels hnext
        | false =>
            cases hdecrement :
                Direct.emitDecrement
                  context fvarId count check objects with
            | error error =>
                simp only [Direct.emitBasicBlock, hdecrement]
                  at hemitted
                cases hemitted
            | ok decrement =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hdecrement,
                      hnext] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hdecrementLabels :=
                      emitDecrement_declaredLabels hdecrement
                    have hnextLabels :=
                      emitBasicBlock_declaredLabels hnext
                    simp only [Direct.emitBasicBlock, hdecrement,
                      hnext] at hemitted
                    injection hemitted with hequal
                    subst statements
                    simp [Surface.Statements.declaredLabels,
                      hdecrementLabels, hnextLabels,
                      Code.basicBlockLabels]
    | .del fvarId next purity =>
        cases hlocal : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, hlocal] at hemitted
            cases hemitted
        | ok value =>
            cases hnext :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, hlocal, hnext]
                  at hemitted
                cases hemitted
            | ok nextStatements =>
                have hnextLabels :=
                  emitBasicBlock_declaredLabels hnext
                simp only [Direct.emitBasicBlock, hlocal, hnext]
                  at hemitted
                injection hemitted with hequal
                subst statements
                simp [Surface.Statements.declaredLabels,
                  Surface.Statement.declaredLabels, hnextLabels,
                  Code.basicBlockLabels]
    | .setTag fvarId tag next purity =>
        cases hlocal : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, hlocal] at hemitted
            cases hemitted
        | ok value =>
            cases htag : Direct.natLiteral context tag with
            | error error =>
                simp only [Direct.emitBasicBlock, hlocal, htag]
                  at hemitted
                cases hemitted
            | ok tagExpression =>
                cases hnext :
                    Direct.emitBasicBlock context next with
                | error error =>
                    simp only [Direct.emitBasicBlock, hlocal, htag,
                      hnext] at hemitted
                    cases hemitted
                | ok nextStatements =>
                    have hnextLabels :=
                      emitBasicBlock_declaredLabels hnext
                    simp only [Direct.emitBasicBlock, hlocal, htag,
                      hnext] at hemitted
                    injection hemitted with hequal
                    subst statements
                    simp [Surface.Statements.declaredLabels,
                      Surface.Statement.declaredLabels, hnextLabels,
                      Code.basicBlockLabels]
    | .oset objectId index argument next purity =>
        cases hobject : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, hobject] at hemitted
            cases hemitted
        | ok object =>
            cases hvalue : Direct.emitArg context argument with
            | error error =>
                simp only [Direct.emitBasicBlock, hobject, hvalue]
                  at hemitted
                cases hemitted
            | ok value =>
                cases hindex : Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, hobject,
                      hvalue, hindex] at hemitted
                    cases hemitted
                | ok indexExpression =>
                    cases hnext :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext] at hemitted
                        cases hemitted
                    | ok nextStatements =>
                        have hnextLabels :=
                          emitBasicBlock_declaredLabels hnext
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext] at hemitted
                        injection hemitted with hequal
                        subst statements
                        simp [Surface.Statements.declaredLabels,
                          Surface.Statement.declaredLabels,
                          hnextLabels, Code.basicBlockLabels]
    | .uset objectId index valueId next purity =>
        cases hobject : context.local objectId with
        | error error =>
            simp only [Direct.emitBasicBlock, hobject] at hemitted
            cases hemitted
        | ok object =>
            cases hvalue : context.local valueId with
            | error error =>
                simp only [Direct.emitBasicBlock, hobject, hvalue]
                  at hemitted
                cases hemitted
            | ok value =>
                cases hindex : Direct.natLiteral context index with
                | error error =>
                    simp only [Direct.emitBasicBlock, hobject,
                      hvalue, hindex] at hemitted
                    cases hemitted
                | ok indexExpression =>
                    cases hnext :
                        Direct.emitBasicBlock context next with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext] at hemitted
                        cases hemitted
                    | ok nextStatements =>
                        have hnextLabels :=
                          emitBasicBlock_declaredLabels hnext
                        simp only [Direct.emitBasicBlock, hobject,
                          hvalue, hindex, hnext] at hemitted
                        injection hemitted with hequal
                        subst statements
                        simp [Surface.Statements.declaredLabels,
                          Surface.Statement.declaredLabels,
                          hnextLabels, Code.basicBlockLabels]
    | .sset objectId wordIndex offset valueId type next purity =>
        cases hupdate :
            Direct.emitScalarUpdate
              context objectId wordIndex offset valueId type with
        | error error =>
            simp only [Direct.emitBasicBlock, hupdate] at hemitted
            cases hemitted
        | ok update =>
            cases hnext :
                Direct.emitBasicBlock context next with
            | error error =>
                simp only [Direct.emitBasicBlock, hupdate, hnext]
                  at hemitted
                cases hemitted
            | ok nextStatements =>
                have hupdateLabels :=
                  emitScalarUpdate_declaredLabels hupdate
                have hnextLabels :=
                  emitBasicBlock_declaredLabels hnext
                simp only [Direct.emitBasicBlock, hupdate, hnext]
                  at hemitted
                injection hemitted with hequal
                subst statements
                simp [Surface.Statements.declaredLabels,
                  hupdateLabels, hnextLabels,
                  Code.basicBlockLabels]
    | .cases (.mk typeName resultType discriminant
          ⟨alternatives⟩) =>
        cases hcases :
            Direct.emitCases context
              (.mk typeName resultType discriminant
                ⟨alternatives⟩) with
        | error error =>
            simp only [Direct.emitBasicBlock, hcases] at hemitted
            cases hemitted
        | ok caseStatement =>
            have hcaseLabels :=
              emitCases_declaredLabels hcases
            simp only [Direct.emitBasicBlock, hcases] at hemitted
            injection hemitted with hequal
            subst statements
            simpa [Surface.Statements.declaredLabels,
              Code.basicBlockLabels] using hcaseLabels
    | .return fvarId =>
        cases hlocal : context.local fvarId with
        | error error =>
            simp only [Direct.emitBasicBlock, hlocal] at hemitted
            cases hemitted
        | ok value =>
            simp only [Direct.emitBasicBlock, hlocal] at hemitted
            injection hemitted with hequal
            subst statements
            simp [Surface.Statements.declaredLabels,
              Surface.Statement.declaredLabels,
              Code.basicBlockLabels]
    | .jmp fvarId arguments =>
        cases hjoin : context.joinInfo fvarId with
        | none =>
            simp only [Direct.emitBasicBlock, hjoin] at hemitted
            cases hemitted
        | some join =>
            cases harity :
                arguments.size != join.params.size with
            | true =>
                simp only [Direct.emitBasicBlock, hjoin, harity,
                  ite_true] at hemitted
                cases hemitted
            | false =>
                cases hvalues : Direct.emitArgs context arguments with
                | error error =>
                    simp only [Direct.emitBasicBlock, hjoin, harity,
                      Bool.false_eq_true, ↓reduceIte, hvalues]
                      at hemitted
                    cases hemitted
                | ok values =>
                    cases hassignments :
                        (join.params.toList.zip values).mapM
                          (fun assignment => do
                            return Surface.Statement.assign
                              (← Direct.parameterExpression
                                assignment.1)
                              assignment.2) with
                    | error error =>
                        simp only [Direct.emitBasicBlock, hjoin,
                          harity, Bool.false_eq_true, ↓reduceIte,
                          hvalues, Bind.bind, Except.bind] at hemitted
                        erw [hassignments] at hemitted
                        cases hemitted
                    | ok assignments =>
                        have hassignmentLabels :=
                          jumpAssignments_declaredLabels hassignments
                        simp only [Direct.emitBasicBlock, hjoin,
                          harity, Bool.false_eq_true, ↓reduceIte,
                          hvalues, Bind.bind, Except.bind] at hemitted
                        erw [hassignments] at hemitted
                        injection hemitted with hequal
                        subst statements
                        rw [surfaceDeclaredLabels_append,
                          hassignmentLabels]
                        simp [Surface.Statements.declaredLabels,
                          Surface.Statement.declaredLabels,
                          Code.basicBlockLabels]
    | .unreach type =>
        simp only [Direct.emitBasicBlock] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Surface.Statement.declaredLabels,
          Code.basicBlockLabels]

  termination_by
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Join-point emission declares its binder label followed by the complete
  labels of the join body and continuation.
  -/
  theorem emitJoinPoints_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statements : List Surface.Statement}
      (hemitted :
        Direct.emitJoinPoints context code = .ok statements) :
      Surface.Statements.declaredLabels statements =
        Code.joinPointLabels context code := by
    match code with
    | .jp (.mk type name params value bodyCode) next =>
        cases hbody : Direct.emitCode context bodyCode with
        | error error =>
            simp only [Direct.emitJoinPoints, hbody] at hemitted
            cases hemitted
        | ok body =>
            cases hrest :
                Direct.emitJoinPoints context next with
            | error error =>
                simp only [Direct.emitJoinPoints, hbody, hrest]
                  at hemitted
                cases hemitted
            | ok rest =>
                have hbodyLabels :=
                  emitCode_declaredLabels hbody
                have hrestLabels :=
                  emitJoinPoints_declaredLabels hrest
                simp only [Direct.emitJoinPoints, hbody, hrest]
                  at hemitted
                injection hemitted with hequal
                subst statements
                simp [Surface.Statements.declaredLabels,
                  Surface.Statement.declaredLabels,
                  Code.joinPointLabels, hbodyLabels,
                  hrestLabels]
    | .let declaration next =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .fun declaration next purity =>
        cases purity
    | .jmp fvarId arguments =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Code.joinPointLabels]
    | .cases caseData =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Code.joinPointLabels]
    | .return fvarId =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Code.joinPointLabels]
    | .unreach type =>
        simp only [Direct.emitJoinPoints] at hemitted
        injection hemitted with hequal
        subst statements
        simp [Surface.Statements.declaredLabels,
          Code.joinPointLabels]
    | .oset objectId index argument next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .uset objectId index valueId next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .sset objectId wordIndex offset valueId type next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .setTag fvarId tag next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .inc fvarId count check persistent next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .dec fvarId count check persistent objects next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext
    | .del fvarId next purity =>
        have hnext :
            Direct.emitJoinPoints context next = .ok statements := by
          simpa only [Direct.emitJoinPoints] using hemitted
        simpa only [Code.joinPointLabels] using
          emitJoinPoints_declaredLabels hnext

  termination_by
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Full code emission declares exactly the source-order inventory
  selected by the emitter.
  -/
  theorem emitCode_declaredLabels
      {context : Direct.Context}
      {code : Code .impure}
      {statement : Surface.Statement}
      (hemitted :
        Direct.emitCode context code = .ok statement) :
      statement.declaredLabels =
        Code.emittedLabels context code := by
    cases hdeclarations :
        Direct.declareVariables context code with
    | error error =>
        simp only [Direct.emitCode, hdeclarations] at hemitted
        cases hemitted
    | ok declarationStatements =>
        cases hbasic :
            Direct.emitBasicBlock context code with
        | error error =>
            simp only [Direct.emitCode, hdeclarations, hbasic]
              at hemitted
            cases hemitted
        | ok basicStatements =>
            cases hjoins :
                Direct.emitJoinPoints context code with
            | error error =>
                simp only [Direct.emitCode, hdeclarations, hbasic,
                  hjoins] at hemitted
                cases hemitted
            | ok joinStatements =>
                have hdeclarationLabels :=
                  declareVariables_declaredLabels hdeclarations
                have hbasicLabels :=
                  emitBasicBlock_declaredLabels hbasic
                have hjoinLabels :=
                  emitJoinPoints_declaredLabels hjoins
                simp only [Direct.emitCode, hdeclarations, hbasic,
                  hjoins] at hemitted
                injection hemitted with hequal
                subst statement
                simp [Surface.Statement.declaredLabels,
                  surfaceDeclaredLabels_append,
                  hdeclarationLabels, hbasicLabels,
                  hjoinLabels, Code.emittedLabels]

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

end LeanCodegen.EmitC.GeneratedLabelReadiness

/-!
## Checked generated-label certificates

This module lifts the label inventory to the declarations
retained after Lean's internalization pass. Each code declaration
is checked in the same function-specific direct-emitter context installed by
`Direct.emitFunctionDefinition`.
-/

namespace LeanCodegen.EmitC.GeneratedLabelCertificate

open Lean
open Lean.Compiler.LCNF

/-- The exact direct-emitter context used for one function declaration. -/
def declarationContext
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Direct.Context :=
  FunctionContext.forDeclaration baseContext declaration

/--
Generated-label uniqueness for one internalized declaration. Extern
declarations emit no function body and therefore impose no label condition.
-/
def DeclarationLabelsUnique
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop :=
  match declaration.value with
  | .code code =>
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        (declarationContext baseContext declaration) code
  | .extern _ =>
      True

/-- Generated-label uniqueness for every declaration in source order. -/
def DeclarationsLabelsUnique
    (baseContext : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  Every (DeclarationLabelsUnique baseContext) declarations

/-- Failure of the generated-label check: `repeatedGeneratedLabel` names a declaration whose generated labels are not
unique. -/
inductive CheckError where
  | repeatedGeneratedLabel (declaration : Name)

section ByteComparisons

attribute [local instance high] LeanCodegen.EmitC.Utf8.decEq

/- The string comparisons of this check decide the C names by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/
private def generatedLabelsUniqueDecidable
    (context : Direct.Context)
    (code : Code .impure) :
    Decidable
      (GeneratedLabelReadiness.Code.GeneratedLabelsUnique
        context code) := by
  unfold GeneratedLabelReadiness.Code.GeneratedLabelsUnique
  infer_instance

end ByteComparisons

/-- Check one exact internalized declaration and retain the kernel proof. -/
def checkDeclaration
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError
      (PLift (DeclarationLabelsUnique baseContext declaration)) := by
  cases hvalue : declaration.value with
  | extern extern =>
      exact .ok ⟨by
        simp [DeclarationLabelsUnique, hvalue]⟩
  | code code =>
      let context := declarationContext baseContext declaration
      letI := generatedLabelsUniqueDecidable context code
      if unique :
          GeneratedLabelReadiness.Code.GeneratedLabelsUnique
            context code then
        exact .ok ⟨by
          simpa [DeclarationLabelsUnique, hvalue, context] using unique⟩
      else
        exact .error (.repeatedGeneratedLabel declaration.name)

/-- Check the complete exact internalized declaration list. -/
def checkDeclarations
    (baseContext : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift
          (DeclarationsLabelsUnique baseContext declarations)) :=
  Readiness.checkEvery (checkDeclaration baseContext)

/--
Generated-label uniqueness for the exact declarations and base context passed
to function-section emission.
-/
def FunctionSectionLabelsUnique
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsLabelsUnique
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Produce the complete resolved-function-section label certificate. -/
def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError
      (PLift (FunctionSectionLabelsUnique resolved runtime)) :=
  checkDeclarations
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- Select one declaration's proof from a complete section certificate. -/
theorem FunctionSectionLabelsUnique.declaration
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (unique :
      FunctionSectionLabelsUnique resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    DeclarationLabelsUnique
      (resolved.context runtime) declaration :=
  LeanCodegen.Every.of_mem unique member

/--
Select the exact generated-label proof for one code declaration, in the same
per-function context used by emission.
-/
theorem FunctionSectionLabelsUnique.code
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    {code : Code .impure}
    (unique :
      FunctionSectionLabelsUnique resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    GeneratedLabelReadiness.Code.GeneratedLabelsUnique
      (declarationContext (resolved.context runtime) declaration)
      code := by
  have declarationUnique := unique.declaration member
  simpa [DeclarationLabelsUnique, value] using declarationUnique

end LeanCodegen.EmitC.GeneratedLabelCertificate

/-!
## Freshness of reserved labels

Control-flow labels are generated exclusively from LCNF binder
names. This module proves, over the exact recursive label inventory used by
the emitter, that a reserved C label distinct from every generated binder
cannot occur in any nested case or join body.
-/

namespace LeanCodegen.EmitC.GeneratedLabelReadiness

open Lean
open Lean.Compiler.LCNF

mutual

  /--
  A reserved label distinct from every generated binder is absent from all
  labels emitted by a source-order list of case alternatives.
  -/
  theorem Alternatives.reserved_not_mem_emittedLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ alternatives : List (Alt .impure),
        reserved ∉ Alternatives.emittedLabels context alternatives
    | [] => by
        simp [Alternatives.emittedLabels]
    | .ctorAlt _ code :: alternatives
    | .default code :: alternatives => by
        simp only [Alternatives.emittedLabels, List.mem_append, not_or]
        exact
          ⟨Code.reserved_not_mem_emittedLabels
              context reserved reservedFresh code,
            Alternatives.reserved_not_mem_emittedLabels
              context reserved reservedFresh alternatives⟩

  termination_by alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  labels emitted in one executable basic block.
  -/
  theorem Code.reserved_not_mem_basicBlockLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ code : Code .impure,
        reserved ∉ Code.basicBlockLabels context code
    | .jp _ next => by
        simpa only [Code.basicBlockLabels] using
          Code.reserved_not_mem_basicBlockLabels
            context reserved reservedFresh next
    | code@(.let _ next) => by
        cases tail : Direct.isTailCall context code <;>
          simp [Code.basicBlockLabels,
            Code.reserved_not_mem_basicBlockLabels
              context reserved reservedFresh next]
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. => by
        simpa only [Code.basicBlockLabels] using
          Code.reserved_not_mem_basicBlockLabels
            context reserved reservedFresh next
    | .cases (.mk _ _ _ ⟨alternatives⟩) => by
        simpa only [Code.basicBlockLabels] using
          Alternatives.reserved_not_mem_emittedLabels
            context reserved reservedFresh alternatives
    | .return ..
    | .jmp ..
    | .unreach .. => by
        simp [Code.basicBlockLabels]

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  complete nested join-point suffix.
  -/
  theorem Code.reserved_not_mem_joinPointLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name) :
      ∀ code : Code .impure,
        reserved ∉ Code.joinPointLabels context code
    | .jp (.mk _ name _ _ bodyCode) next => by
        simp only [Code.joinPointLabels, List.mem_cons, List.mem_append,
          not_or]
        exact
          ⟨reservedFresh name,
            Code.reserved_not_mem_emittedLabels
              context reserved reservedFresh bodyCode,
            Code.reserved_not_mem_joinPointLabels
              context reserved reservedFresh next⟩
    | .let _ next
    | .inc (k := next) ..
    | .dec (k := next) ..
    | .del (k := next) ..
    | .setTag (k := next) ..
    | .oset (k := next) ..
    | .uset (k := next) ..
    | .sset (k := next) .. => by
        simpa only [Code.joinPointLabels] using
          Code.reserved_not_mem_joinPointLabels
            context reserved reservedFresh next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. => by
        simp [Code.joinPointLabels]

  termination_by code =>
    6 * sizeOf code + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  A reserved label distinct from every generated binder is absent from the
  complete generated label inventory.
  -/
  theorem Code.reserved_not_mem_emittedLabels
      (context : Direct.Context)
      (reserved : String)
      (reservedFresh :
        ∀ name, reserved ≠ Direct.binderName name)
      (code : Code .impure) :
      reserved ∉ Code.emittedLabels context code := by
    simp only [Code.emittedLabels, List.mem_append, not_or]
    exact
      ⟨Code.reserved_not_mem_basicBlockLabels
          context reserved reservedFresh code,
        Code.reserved_not_mem_joinPointLabels
          context reserved reservedFresh code⟩

  termination_by
    6 * sizeOf code + 5
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/-- The function-entry label is absent from generated code labels. -/
theorem Code.start_not_mem_emittedLabels
    (context : Direct.Context)
    (code : Code .impure) :
    "_start" ∉ Code.emittedLabels context code :=
  Code.reserved_not_mem_emittedLabels context "_start"
    (fun name => (Direct.binderName_ne_start name).symm) code

end LeanCodegen.EmitC.GeneratedLabelReadiness
