/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Eval
import LeanCodegen.ToClight.Expr

/-!
# Generated-label readiness

This module isolates the syntax-level label facts needed by generated goto
execution. It inventories declared labels in both emitted Surface C and the
pinned CompCert 3.18 Clight syntax. `Clight.Statement.LabelAbsent` is
exhaustive over Clight statements, and its main theorem converts structural
absence into the continuation-independent `findLabel = none` fact used by the
execution bridge.
-/

namespace LeanCodegen.EmitC.Surface

mutual

  /-- Labels declared by one emitted Surface-C statement, in source order. -/
  def Statement.declaredLabels : Statement → List String
    | .block body
    | .codeBlock body
    | .sequence body =>
        Statements.declaredLabels body
    | .ifThenElse _ _ thenBranch elseBranch =>
        thenBranch.declaredLabels ++ elseBranch.declaredLabels
    | .switch _ arms =>
        Arms.declaredLabels arms
    | .whileLoop _ body =>
        body.declaredLabels
    | .label name body =>
        name :: Statements.declaredLabels body
    | _ =>
        []

  /-- Labels declared by a source-order Surface-C statement list. -/
  def Statements.declaredLabels : List Statement → List String
    | [] =>
        []
    | statement :: statements =>
        statement.declaredLabels ++
          Statements.declaredLabels statements

  /-- Labels declared by Surface-C switch-arm bodies, in source order. -/
  def Arms.declaredLabels :
      List (Option Nat × List Statement) → List String
    | [] =>
        []
    | (_, body) :: arms =>
        Statements.declaredLabels body ++ Arms.declaredLabels arms

end

end LeanCodegen.EmitC.Surface

namespace LeanCodegen.CompCert.V318.Clight

mutual

  /-- Labels declared by one Clight statement, in source order. -/
  def Statement.declaredLabels : Statement → List Ident
    | .sequence first second =>
        first.declaredLabels ++ second.declaredLabels
    | .ifThenElse _ thenBranch elseBranch =>
        thenBranch.declaredLabels ++ elseBranch.declaredLabels
    | .loop body increment =>
        body.declaredLabels ++ increment.declaredLabels
    | .switch _ statements =>
        statements.declaredLabels
    | .label candidate body =>
        candidate :: body.declaredLabels
    | _ =>
        []

  /-- Labels declared by Clight switch cases, in source order. -/
  def LabeledStatements.declaredLabels :
      LabeledStatements → List Ident
    | .nil =>
        []
    | .cons _ body tail =>
        body.declaredLabels ++ tail.declaredLabels

  /-- A Clight statement contains no declaration of `label`. -/
  def Statement.LabelAbsent
      (label : Ident) : Statement → Prop
    | .sequence first second =>
        first.LabelAbsent label ∧ second.LabelAbsent label
    | .ifThenElse _ thenBranch elseBranch =>
        thenBranch.LabelAbsent label ∧ elseBranch.LabelAbsent label
    | .loop body increment =>
        body.LabelAbsent label ∧ increment.LabelAbsent label
    | .switch _ statements =>
        statements.LabelAbsent label
    | .label candidate body =>
        candidate ≠ label ∧ body.LabelAbsent label
    | _ =>
        True

  /-- Every statement in a Clight switch contains no declaration of `label`. -/
  def LabeledStatements.LabelAbsent
      (label : Ident) : LabeledStatements → Prop
    | .nil =>
        True
    | .cons _ body tail =>
        body.LabelAbsent label ∧ tail.LabelAbsent label

end

/-- Labels declared by a source-order Clight statement list. -/
def StatementList.declaredLabels :
    List Statement → List Ident
  | [] =>
      []
  | statement :: statements =>
      statement.declaredLabels ++
        StatementList.declaredLabels statements

/-- Every statement in a source-order list contains no declaration of `label`. -/
def StatementList.LabelAbsent
    (label : Ident) (statements : List Statement) : Prop :=
  ∀ statement ∈ statements, statement.LabelAbsent label

/-- Statement-list label inventories distribute over list append. -/
theorem StatementList.declaredLabels_append
    (left right : List Statement) :
    StatementList.declaredLabels (left ++ right) =
      StatementList.declaredLabels left ++
        StatementList.declaredLabels right := by
  induction left with
  | nil =>
      rfl
  | cons statement statements inductionHypothesis =>
      simp only [List.cons_append, StatementList.declaredLabels,
        inductionHypothesis, List.append_assoc]

mutual

  /-- Structural Clight label absence is equivalent to inventory exclusion. -/
  theorem Statement.labelAbsent_iff_not_mem_declaredLabels
      (label : Ident) (statement : Statement) :
      statement.LabelAbsent label ↔
        label ∉ statement.declaredLabels := by
    cases statement with
    | sequence first second =>
        simpa only [Statement.LabelAbsent, Statement.declaredLabels,
          List.mem_append, not_or] using
            and_congr
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label first)
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label second)
    | ifThenElse condition thenBranch elseBranch =>
        simpa only [Statement.LabelAbsent, Statement.declaredLabels,
          List.mem_append, not_or] using
            and_congr
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label thenBranch)
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label elseBranch)
    | loop body increment =>
        simpa only [Statement.LabelAbsent, Statement.declaredLabels,
          List.mem_append, not_or] using
            and_congr
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label body)
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label increment)
    | switch discriminant statements =>
        simpa only [Statement.LabelAbsent, Statement.declaredLabels] using
          LabeledStatements.labelAbsent_iff_not_mem_declaredLabels
            label statements
    | label candidate body =>
        simpa only [Statement.LabelAbsent, Statement.declaredLabels,
          List.mem_cons, not_or, ne_eq] using
            and_congr
              ne_comm
              (Statement.labelAbsent_iff_not_mem_declaredLabels
                label body)
    | _ =>
        simp [Statement.LabelAbsent, Statement.declaredLabels]

  /-- Switch-case label absence is equivalent to inventory exclusion. -/
  theorem LabeledStatements.labelAbsent_iff_not_mem_declaredLabels
      (label : Ident) (statements : LabeledStatements) :
      statements.LabelAbsent label ↔
        label ∉ statements.declaredLabels := by
    cases statements with
    | nil =>
        simp [LabeledStatements.LabelAbsent,
          LabeledStatements.declaredLabels]
    | cons value body tail =>
        simpa only [LabeledStatements.LabelAbsent,
          LabeledStatements.declaredLabels, List.mem_append, not_or] using
            and_congr
              (Statement.labelAbsent_iff_not_mem_declaredLabels label body)
              (LabeledStatements.labelAbsent_iff_not_mem_declaredLabels
                label tail)

end

/--
Pointwise Clight statement-list absence is equivalent to exclusion from the
source-order label inventory.
-/
theorem StatementList.labelAbsent_iff_not_mem_declaredLabels
    (label : Ident) (statements : List Statement) :
    StatementList.LabelAbsent label statements ↔
      label ∉ StatementList.declaredLabels statements := by
  induction statements with
  | nil =>
      simp [StatementList.LabelAbsent,
        StatementList.declaredLabels]
  | cons statement statements inductionHypothesis =>
      simp only [StatementList.LabelAbsent,
        StatementList.declaredLabels, List.mem_append, not_or,
        List.mem_cons, forall_eq_or_imp]
      exact
        and_congr
          (Statement.labelAbsent_iff_not_mem_declaredLabels
            label statement)
          inductionHypothesis

/-- `sourceSequence` preserves the concatenated declared-label inventory. -/
theorem Statement.declaredLabels_sourceSequence
    (left right : Statement) :
    (Statement.sourceSequence left right).declaredLabels =
      left.declaredLabels ++ right.declaredLabels := by
  cases left <;> cases right <;>
    simp [Statement.sourceSequence, Statement.declaredLabels]

/-- `sourceSeq` preserves the source-order declared-label inventory. -/
theorem Statement.declaredLabels_sourceSeq
    (statements : List Statement) :
    (Statement.sourceSeq statements).declaredLabels =
      StatementList.declaredLabels statements := by
  induction statements with
  | nil =>
      rfl
  | cons statement statements inductionHypothesis =>
      rw [Statement.sourceSeq,
        Statement.declaredLabels_sourceSequence,
        inductionHypothesis]
      rfl

/-- `makeSeqFrom` preserves the accumulated and appended label inventories. -/
theorem Statement.declaredLabels_makeSeqFrom
    (initial : Statement) (statements : List Statement) :
    (Statement.makeSeqFrom initial statements).declaredLabels =
      initial.declaredLabels ++
        StatementList.declaredLabels statements := by
  induction statements generalizing initial with
  | nil =>
      simp [Statement.makeSeqFrom, StatementList.declaredLabels]
  | cons statement statements inductionHypothesis =>
      rw [Statement.makeSeqFrom, inductionHypothesis]
      simp [Statement.declaredLabels, StatementList.declaredLabels,
        List.append_assoc]

/-- CompCert expression sequencing introduces no labels of its own. -/
theorem Statement.declaredLabels_makeSeq
    (statements : List Statement) :
    (Statement.makeSeq statements).declaredLabels =
      StatementList.declaredLabels statements := by
  rw [Statement.makeSeq,
    Statement.declaredLabels_makeSeqFrom]
  simp [Statement.declaredLabels]

end LeanCodegen.CompCert.V318.Clight

namespace LeanCodegen.EmitC.LabelReadiness

open LeanCodegen.CompCert.V318

/-- A checked-lowering computation always returns values satisfying `ready`. -/
def ToClight.Produces
    (computation : ToClight.LowerM α)
    (ready : α → Prop) : Prop :=
  ∀ initialState result finalState,
    computation.run initialState = .ok (result, finalState) →
      ready result

/-- If `value` satisfies `ready`, then `pure value` produces only values satisfying `ready`. -/
theorem ToClight.Produces.pure
    {ready : α → Prop}
    {value : α}
    (hready : ready value) :
    ToClight.Produces (pure value) ready := by
  intro initialState result finalState lowered
  simp at lowered
  cases lowered
  exact hready

/-- `throw error` produces only values satisfying any predicate `ready`, since it never succeeds. -/
theorem ToClight.Produces.throw
    {ready : α → Prop}
    (error : ToClight.Error) :
    ToClight.Produces (throw error : ToClight.LowerM α) ready := by
  intro initialState result finalState lowered
  change Except.error error = Except.ok (result, finalState) at lowered
  cases lowered

/-- Every computation produces the trivial proposition. -/
theorem ToClight.Produces.trivial
    (computation : ToClight.LowerM α) :
    ToClight.Produces computation (fun _ => True) := by
  intro initialState result finalState lowered
  trivial

/-- If `computation` produces values satisfying `headReady` and `next value` produces values satisfying `resultReady`
for each such value, then `computation >>= next` produces values satisfying `resultReady`. -/
theorem ToClight.Produces.bind
    {computation : ToClight.LowerM α}
    {next : α → ToClight.LowerM β}
    {headReady : α → Prop}
    {resultReady : β → Prop}
    (head :
      ToClight.Produces computation headReady)
    (tail :
      ∀ value, headReady value →
        ToClight.Produces (next value) resultReady) :
    ToClight.Produces (computation >>= next) resultReady := by
  intro initialState result finalState lowered
  rw [StateT.run_bind] at lowered
  cases hhead : computation.run initialState with
  | error error =>
      rw [hhead] at lowered
      cases lowered
  | ok pair =>
      obtain ⟨value, middleState⟩ := pair
      rw [hhead] at lowered
      exact
        tail value
          (head initialState value middleState hhead)
          middleState result finalState lowered

/-- A checked computation also produces every logical consequence of `ready`. -/
theorem ToClight.Produces.mono
    {computation : ToClight.LowerM α}
    {ready stronger : α → Prop}
    (produces :
      ToClight.Produces computation ready)
    (implication :
      ∀ value, ready value → stronger value) :
    ToClight.Produces computation stronger := by
  intro initialState result finalState lowered
  exact implication result
    (produces initialState result finalState lowered)

/-- Extracted Clight setup statements contain no declared labels. -/
def ToClight.SetupLabelFree
    (statements : List Clight.Statement) : Prop :=
  Clight.StatementList.declaredLabels statements = []

/-- The setup portion of a lowered expression contains no declared labels. -/
def ToClight.LoweredExpr.LabelFree
    (lowered : ToClight.LoweredExpr) : Prop :=
  ToClight.SetupLabelFree lowered.setup

/--
All three mutually recursive expression translators produce label-free setup
statements. Labels can only originate from Surface-C statement syntax.
-/
theorem ToClight.lowerExpr_producesLabelFree
    (context : ToClight.Context)
    (expression : Surface.Expr) :
    ToClight.Produces (ToClight.lowerExpr context expression)
      ToClight.LoweredExpr.LabelFree := by
  apply ToClight.lowerExpr.induct
    (context := context)
    (motive1 := fun expression =>
      ToClight.Produces (ToClight.lowerExpr context expression)
        ToClight.LoweredExpr.LabelFree)
    (motive2 := fun expression =>
      ToClight.Produces (ToClight.lowerLValue context expression)
        (fun result => ToClight.SetupLabelFree result.1))
    (motive3 := fun expressions =>
      ToClight.Produces (ToClight.lowerExprList context expressions)
        (fun result => ToClight.SetupLabelFree result.1))
  case case1 =>
    intro name type
    rw [ToClight.lowerExpr]
    exact
      (ToClight.Produces.trivial (ToClight.getLocal name)).bind
        fun binding _ =>
          ToClight.Produces.pure (by
            simp [ToClight.LoweredExpr.LabelFree,
              ToClight.SetupLabelFree,
              Clight.StatementList.declaredLabels])
  case case2 =>
    intro name type
    rw [ToClight.lowerExpr]
    exact
      (ToClight.Produces.trivial
        (ToClight.resolveIdentifier context name)).bind
          fun _ _ =>
            (ToClight.Produces.trivial
              (StateT.lift (ToClight.ofType context type))).bind
                fun _ _ =>
                  ToClight.Produces.pure (by
                    simp [ToClight.LoweredExpr.LabelFree,
                      ToClight.SetupLabelFree,
                      Clight.StatementList.declaredLabels])
  case case3 =>
    intro value suffix type
    rw [ToClight.lowerExpr]
    exact
      (ToClight.Produces.trivial
        (ToClight.integerExpr context value suffix type)).bind
          fun _ _ =>
            ToClight.Produces.pure (by
              simp [ToClight.LoweredExpr.LabelFree,
                ToClight.SetupLabelFree,
                Clight.StatementList.declaredLabels])
  case case4 =>
    intro value charSignedness mismatch
    rw [ToClight.lowerExpr]
    simp only [mismatch, ite_eq_left]
    exact ToClight.Produces.throw _
  case case5 =>
    intro value charSignedness notMismatch
    rw [ToClight.lowerExpr]
    simp only [notMismatch]
    exact
      (ToClight.Produces.trivial
        (ToClight.registerString context value)).bind
          fun _ _ =>
            ToClight.Produces.pure (by
              simp [ToClight.LoweredExpr.LabelFree,
                ToClight.SetupLabelFree,
                Clight.StatementList.declaredLabels])
  case case6 =>
    intro function arguments
    rw [ToClight.lowerExpr]
    exact ToClight.Produces.throw _
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    simp only [ToClight.lowerExpr]
    exact functionIH.bind fun loweredFunction functionLabels =>
      argumentsIH.bind fun loweredArguments argumentLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind
            fun resultType _ =>
              (ToClight.Produces.trivial
                (ToClight.freshTemporary context resultType)).bind
                  fun result _ =>
                    ToClight.Produces.pure (by
                      simp only [ToClight.LoweredExpr.LabelFree,
                        ToClight.SetupLabelFree,
                        Clight.StatementList.declaredLabels_append,
                        Clight.StatementList.declaredLabels,
                        Clight.Statement.declaredLabels,
                        List.append_nil]
                      rw [functionLabels, argumentLabels]
                      rfl)
  case case8 =>
    intro type value valueIH
    rw [ToClight.lowerExpr]
    exact valueIH.bind fun lowered labels =>
      (ToClight.Produces.trivial
        (StateT.lift (ToClight.ofType context type))).bind
          fun _ _ =>
            ToClight.Produces.pure labels
  case case9 =>
    intro value type valueIH
    cases value <;> simp only [ToClight.lowerExpr]
    all_goals
      exact valueIH.bind fun lowered labels =>
        match lowered.2 with
        | ToClight.LValue.variable expression =>
            (ToClight.Produces.trivial
              (StateT.lift (ToClight.ofType context type))).bind
                fun _ _ =>
                  ToClight.Produces.pure labels
        | ToClight.LValue.temporary identifier =>
            ToClight.Produces.throw _
  case case10 =>
    intro operation value type valueIH
    rw [ToClight.lowerExpr]
    exact valueIH.bind fun lowered labels =>
      (ToClight.Produces.trivial
        (StateT.lift (ToClight.ofType context type))).bind
          fun _ _ =>
            ToClight.Produces.pure labels
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [ToClight.lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun leftResult leftLabels =>
      rightIH.bind fun rightResult rightLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind
            fun _ _ =>
              ToClight.Produces.pure (by
                simp only [ToClight.LoweredExpr.LabelFree,
                  ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels_append]
                rw [leftLabels, rightLabels]
                rfl)
  case case12 =>
    intro operation left right type unsupported
    rw [ToClight.lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact ToClight.Produces.throw _
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    rw [ToClight.lowerExpr]
    simp only [operation_eq]
    exact leftIH.bind fun leftResult leftLabels =>
      rightIH.bind fun rightResult rightLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind
            fun _ _ =>
              ToClight.Produces.pure (by
                simp only [ToClight.LoweredExpr.LabelFree,
                  ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels_append]
                rw [leftLabels, rightLabels]
                rfl)
  case case14 =>
    intro operation left right type unsupported
    rw [ToClight.lowerExpr]
    split
    · rename_i operation' operation_eq
      exact False.elim (unsupported operation' operation_eq)
    · exact ToClight.Produces.throw _
  case case15 =>
    intro measured type
    rw [ToClight.lowerExpr]
    exact
      (ToClight.Produces.trivial
        (StateT.lift (ToClight.ofType context measured))).bind fun _ _ =>
          (ToClight.Produces.trivial
            (StateT.lift (ToClight.ofType context type))).bind fun _ _ =>
              ToClight.Produces.pure (by
                simp [ToClight.LoweredExpr.LabelFree,
                  ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
  case case16 =>
    intro array index type arrayIH indexIH
    rw [ToClight.lowerExpr]
    exact arrayIH.bind fun arrayResult arrayLabels =>
      indexIH.bind fun indexResult indexLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind
            fun _ _ =>
              ToClight.Produces.pure (by
                simp only [ToClight.LoweredExpr.LabelFree,
                  ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels_append]
                rw [arrayLabels, indexLabels]
                rfl)
  case case17 =>
    intro value valueIH
    simpa only [ToClight.lowerExpr] using valueIH
  case case18 =>
    intro name type
    rw [ToClight.lowerLValue]
    exact
      (ToClight.Produces.trivial (ToClight.getLocal name)).bind
        fun binding _ =>
          match binding.kind with
          | ToClight.LocalKind.variable =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
          | ToClight.LocalKind.temporary =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
  case case19 =>
    intro name type
    rw [ToClight.lowerLValue]
    exact
      (ToClight.Produces.trivial
        (ToClight.resolveIdentifier context name)).bind fun _ _ =>
          (ToClight.Produces.trivial
            (StateT.lift (ToClight.ofType context type))).bind fun _ _ =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
  case case20 =>
    intro array index type arrayIH indexIH
    rw [ToClight.lowerLValue]
    exact arrayIH.bind fun arrayResult arrayLabels =>
      indexIH.bind fun indexResult indexLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind fun _ _ =>
            ToClight.Produces.pure (by
              simp only [ToClight.SetupLabelFree,
                Clight.StatementList.declaredLabels_append]
              rw [arrayLabels, indexLabels]
              rfl)
  case case21 =>
    intro value valueIH
    simpa only [ToClight.lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [ToClight.lowerLValue]
    exact ToClight.Produces.throw _
  case case23 =>
    rw [ToClight.lowerExprList]
    exact ToClight.Produces.pure (by
      simp [ToClight.SetupLabelFree,
        Clight.StatementList.declaredLabels])
  case case24 =>
    intro expression expressions headIH tailIH
    rw [ToClight.lowerExprList]
    exact headIH.bind fun head headLabels =>
      tailIH.bind fun tail tailLabels =>
        ToClight.Produces.pure (by
          simp only [ToClight.SetupLabelFree,
            Clight.StatementList.declaredLabels_append]
          rw [headLabels, tailLabels]
          rfl)

/-- The setup statements extracted by every successful `lowerExprList` declare no labels. -/
theorem ToClight.lowerExprList_producesLabelFree
    (context : ToClight.Context)
    (expressions : List Surface.Expr) :
    ToClight.Produces (ToClight.lowerExprList context expressions)
      (fun result => ToClight.SetupLabelFree result.1) := by
  induction expressions with
  | nil =>
      rw [ToClight.lowerExprList]
      exact ToClight.Produces.pure (by
        simp [ToClight.SetupLabelFree,
          Clight.StatementList.declaredLabels])
  | cons expression expressions inductionHypothesis =>
      rw [ToClight.lowerExprList]
      exact
        (ToClight.lowerExpr_producesLabelFree
          context expression).bind fun head headLabels =>
            inductionHypothesis.bind fun tail tailLabels =>
              ToClight.Produces.pure (by
                simp only [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels_append]
                rw [headLabels, tailLabels]
                rfl)

/-- The setup statements extracted by every successful `lowerLValue` declare no labels. -/
theorem ToClight.lowerLValue_producesLabelFree
    (context : ToClight.Context)
    (expression : Surface.Expr) :
    ToClight.Produces (ToClight.lowerLValue context expression)
      (fun result => ToClight.SetupLabelFree result.1) := by
  apply ToClight.lowerLValue.induct
    (context := context)
    (motive1 := fun expression =>
      ToClight.Produces (ToClight.lowerExpr context expression)
        ToClight.LoweredExpr.LabelFree)
    (motive2 := fun expression =>
      ToClight.Produces (ToClight.lowerLValue context expression)
        (fun result => ToClight.SetupLabelFree result.1))
    (motive3 := fun expressions =>
      ToClight.Produces (ToClight.lowerExprList context expressions)
        (fun result => ToClight.SetupLabelFree result.1))
  case case1 =>
    intro name type
    exact ToClight.lowerExpr_producesLabelFree context (.local name type)
  case case2 =>
    intro name type
    exact ToClight.lowerExpr_producesLabelFree context (.global name type)
  case case3 =>
    intro value suffix type
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.integer value suffix type)
  case case4 =>
    intro value charSignedness mismatch
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.string value charSignedness)
  case case5 =>
    intro value charSignedness notMismatch
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.string value charSignedness)
  case case6 =>
    intro function arguments
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.call function arguments .void)
  case case7 =>
    intro function arguments type nonvoid functionIH argumentsIH
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.call function arguments type)
  case case8 =>
    intro type value valueIH
    exact
      ToClight.lowerExpr_producesLabelFree context (.cast type value)
  case case9 =>
    intro value type valueIH
    exact
      ToClight.lowerExpr_producesLabelFree context (.addressOf value type)
  case case10 =>
    intro operation value type valueIH
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.unary operation value type)
  case case11 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.binary operation left right type)
  case case12 =>
    intro operation left right type unsupported
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.binary operation left right type)
  case case13 =>
    intro operation left right type operation' operation_eq leftIH rightIH
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.binaryCompact operation left right type)
  case case14 =>
    intro operation left right type unsupported
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.binaryCompact operation left right type)
  case case15 =>
    intro measured type
    exact
      ToClight.lowerExpr_producesLabelFree context (.sizeOf measured type)
  case case16 =>
    intro array index type arrayIH indexIH
    exact
      ToClight.lowerExpr_producesLabelFree context
        (.subscript array index type)
  case case17 =>
    intro value valueIH
    exact
      ToClight.lowerExpr_producesLabelFree context (.parenthesized value)
  case case18 =>
    intro name type
    rw [ToClight.lowerLValue]
    exact
      (ToClight.Produces.trivial (ToClight.getLocal name)).bind
        fun binding _ =>
          match binding.kind with
          | ToClight.LocalKind.variable =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
          | ToClight.LocalKind.temporary =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
  case case19 =>
    intro name type
    rw [ToClight.lowerLValue]
    exact
      (ToClight.Produces.trivial
        (ToClight.resolveIdentifier context name)).bind fun _ _ =>
          (ToClight.Produces.trivial
            (StateT.lift (ToClight.ofType context type))).bind fun _ _ =>
              ToClight.Produces.pure (by
                simp [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels])
  case case20 =>
    intro array index type arrayIH indexIH
    rw [ToClight.lowerLValue]
    exact arrayIH.bind fun arrayResult arrayLabels =>
      indexIH.bind fun indexResult indexLabels =>
        (ToClight.Produces.trivial
          (StateT.lift (ToClight.ofType context type))).bind fun _ _ =>
            ToClight.Produces.pure (by
              simp only [ToClight.SetupLabelFree,
                Clight.StatementList.declaredLabels_append]
              rw [arrayLabels, indexLabels]
              rfl)
  case case21 =>
    intro value valueIH
    simpa only [ToClight.lowerLValue] using valueIH
  case case22 =>
    intro value notLocal notGlobal notSubscript notParenthesized
    simp only [ToClight.lowerLValue]
    exact ToClight.Produces.throw _
  case case23 =>
    exact ToClight.lowerExprList_producesLabelFree context []
  case case24 =>
    intro expression expressions headIH tailIH
    exact
      ToClight.lowerExprList_producesLabelFree context
        (expression :: expressions)

/-- A lowered Clight statement contains no declared label. -/
def ToClight.StatementLabelFree
    (statement : Clight.Statement) : Prop :=
  statement.declaredLabels = []

/-- Assigning either a Clight variable or temporary declares no label. -/
@[simp] theorem ToClight.assignLValue_declaredLabels
    (left : ToClight.LValue) (right : Clight.Expr) :
    (ToClight.assignLValue left right).declaredLabels = [] := by
  cases left <;> rfl

/-- Effect-only expression lowering introduces no Clight labels. -/
theorem ToClight.lowerEffect_producesLabelFree
    (context : ToClight.Context)
    (expression : Surface.Expr) :
    ToClight.Produces (ToClight.lowerEffect context expression)
      ToClight.SetupLabelFree := by
  apply ToClight.lowerEffect.induct
    (motive := fun expression =>
      ToClight.Produces (ToClight.lowerEffect context expression)
        ToClight.SetupLabelFree)
  case case1 =>
    intro function arguments type
    rw [ToClight.lowerEffect]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context function).bind fun function' functionLabels =>
          (ToClight.lowerExprList_producesLabelFree
            context arguments).bind fun arguments' argumentLabels =>
              ToClight.Produces.pure (by
                simp only [ToClight.SetupLabelFree,
                  Clight.StatementList.declaredLabels_append,
                  Clight.StatementList.declaredLabels,
                  Clight.Statement.declaredLabels,
                  List.append_nil]
                rw [functionLabels, argumentLabels]
                rfl)
  case case2 =>
    intro value valueIH
    simpa only [ToClight.lowerEffect] using valueIH
  case case3 =>
    intro value notCall notParenthesized
    simp only [ToClight.lowerEffect]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context value).bind fun lowered labels =>
          ToClight.Produces.pure labels

/--
Every successful array-initializer lowering returns a Clight statement list
with an empty label inventory.
-/
theorem ToClight.lowerArrayInitializers_producesLabelFree
    (context : ToClight.Context)
    (binding : ToClight.LocalBinding)
    (elementType : Surface.CType)
    (values : List Surface.Initializer) :
    ToClight.Produces
      (ToClight.lowerArrayInitializers
        context binding elementType values)
      ToClight.SetupLabelFree := by
  simp only [ToClight.lowerArrayInitializers]
  exact
    (ToClight.Produces.trivial
      (StateT.lift (ToClight.ofType context elementType))).bind
        fun elementType' _ =>
          let pointer := ToClight.pointerType elementType'
          let array := ToClight.localExpr binding
          have go :
              ∀ index values,
                ToClight.Produces
                  (ToClight.lowerArrayInitializers.go context elementType'
                    pointer array index values)
                  ToClight.SetupLabelFree := by
            intro index values
            induction values generalizing index with
            | nil =>
                rw [ToClight.lowerArrayInitializers.go]
                exact ToClight.Produces.pure (by
                  simp [ToClight.SetupLabelFree,
                    Clight.StatementList.declaredLabels])
            | cons initializer values inductionHypothesis =>
                cases initializer with
                | expression value =>
                    rw [ToClight.lowerArrayInitializers.go]
                    exact
                      (ToClight.lowerExpr_producesLabelFree
                        context value).bind fun value' valueLabels =>
                          (inductionHypothesis (index + 1)).bind
                            fun tail tailLabels =>
                              ToClight.Produces.pure (by
                                simp only [ToClight.SetupLabelFree,
                                  Clight.StatementList.declaredLabels,
                                  Clight.Statement.declaredLabels_makeSeq,
                                  Clight.StatementList.declaredLabels_append,
                                  List.append_nil]
                                rw [valueLabels, tailLabels]
                                rfl)
                | list nested =>
                    simp only [ToClight.lowerArrayInitializers.go]
                    exact ToClight.Produces.throw _
                | designated field value =>
                    simp only [ToClight.lowerArrayInitializers.go]
                    exact ToClight.Produces.throw _
                | listWith layout values =>
                    simp only [ToClight.lowerArrayInitializers.go]
                    exact ToClight.Produces.throw _
          go 0 values

/-- Initializer lowering introduces no Clight labels. -/
theorem ToClight.lowerInitializer_producesLabelFree
    (context : ToClight.Context)
    (binding : ToClight.LocalBinding)
    (surfaceType : Surface.CType)
    (initializer : Surface.Initializer) :
    ToClight.Produces
      (ToClight.lowerInitializer
        context binding surfaceType initializer)
      ToClight.StatementLabelFree := by
  cases initializer with
  | expression value =>
      rw [ToClight.lowerInitializer]
      exact
        (ToClight.lowerExpr_producesLabelFree
          context value).bind fun value' valueLabels =>
            ToClight.Produces.pure (by
              simp only [ToClight.StatementLabelFree,
                Clight.Statement.declaredLabels_makeSeq,
                Clight.StatementList.declaredLabels_append,
                Clight.StatementList.declaredLabels,
                ToClight.assignLValue_declaredLabels,
                List.append_nil]
              rw [valueLabels])
  | list values =>
      cases surfaceType with
      | array element length =>
          cases length with
          | none =>
              simp only [ToClight.lowerInitializer]
              exact ToClight.Produces.throw _
          | some declaredLength =>
              rw [ToClight.lowerInitializer]
              split
              · exact ToClight.Produces.throw _
              · exact
                  (ToClight.lowerArrayInitializers_producesLabelFree
                    context binding element values).bind
                      fun statements labels =>
                        ToClight.Produces.pure (by
                          simpa only [ToClight.SetupLabelFree,
                            ToClight.StatementLabelFree,
                            Clight.Statement.declaredLabels_sourceSeq]
                            using labels)
      | _ =>
          simp only [ToClight.lowerInitializer]
          exact ToClight.Produces.throw _
  | designated field value =>
      rw [ToClight.lowerInitializer]
      exact ToClight.Produces.throw _
  | listWith layout values =>
      rw [ToClight.lowerInitializer]
      exact ToClight.Produces.throw _

/--
The source-order label names resolve to the source-order CompCert identifiers.
This relation records the exact identifier allocation used by lowering.
-/
inductive ToClight.ResolvedLabels
    (context : ToClight.Context) :
    List String → List Clight.Ident → Prop where
  | nil :
      ToClight.ResolvedLabels context [] []
  | cons
      {name : String}
      {identifier : Clight.Ident}
      {names : List String}
      {identifiers : List Clight.Ident}
      (resolved :
        context.identifier name = some identifier)
      (tail :
        ToClight.ResolvedLabels context names identifiers) :
      ToClight.ResolvedLabels context
        (name :: names) (identifier :: identifiers)

/-- Concatenating corresponding inventories preserves correspondence. -/
theorem ToClight.ResolvedLabels.append
    {context : ToClight.Context}
    {leftNames rightNames : List String}
    {leftIdentifiers rightIdentifiers : List Clight.Ident}
    (left :
      ToClight.ResolvedLabels context
        leftNames leftIdentifiers)
    (right :
      ToClight.ResolvedLabels context
        rightNames rightIdentifiers) :
    ToClight.ResolvedLabels context
      (leftNames ++ rightNames)
      (leftIdentifiers ++ rightIdentifiers) := by
  induction left with
  | nil =>
      simpa using right
  | cons resolved tail inductionHypothesis =>
      exact .cons resolved inductionHypothesis

/-- An empty target inventory corresponds to the empty source inventory. -/
theorem ToClight.ResolvedLabels.of_target_empty
    {context : ToClight.Context}
    {identifiers : List Clight.Ident}
    (empty : identifiers = []) :
    ToClight.ResolvedLabels context [] identifiers := by
  subst identifiers
  exact .nil

/-- Successful identifier lowering records the exact context allocation. -/
theorem ToClight.resolveIdentifier_producesResolution
    (context : ToClight.Context)
    (name : String) :
    ToClight.Produces (ToClight.resolveIdentifier context name)
      (fun identifier =>
        context.identifier name = some identifier) := by
  intro initialState identifier finalState lowered
  exact (ToClight.resolveIdentifier_success lowered).1

/-- Declared-label correspondence for one lowered statement. -/
def ToClight.StatementLabelsCorrespond
    (context : ToClight.Context)
    (source : Surface.Statement)
    (target : Clight.Statement) : Prop :=
  ToClight.ResolvedLabels context
    source.declaredLabels target.declaredLabels

/-- Declared-label correspondence for a lowered statement list. -/
def ToClight.StatementListLabelsCorrespond
    (context : ToClight.Context)
    (source : List Surface.Statement)
    (target : List Clight.Statement) : Prop :=
  ToClight.ResolvedLabels context
    (Surface.Statements.declaredLabels source)
    (Clight.StatementList.declaredLabels target)

/-- Declared-label correspondence for lowered switch arms. -/
def ToClight.ArmLabelsCorrespond
    (context : ToClight.Context)
    (source : List (Option Nat × List Surface.Statement))
    (target : Clight.LabeledStatements) : Prop :=
  ToClight.ResolvedLabels context
    (Surface.Arms.declaredLabels source)
    target.declaredLabels

/--
The special `skip`/`skip` conditional representation and the ordinary
Clight conditional representation preserve the same label inventory.
-/
theorem ToClight.ifThenElse_labelsCorrespond
    (context : ToClight.Context)
    (style : Surface.IfStyle)
    (condition : Surface.Expr)
    (conditionSetup : List Clight.Statement)
    (conditionValue : Clight.Expr)
    (thenSource elseSource : Surface.Statement)
    (thenTarget elseTarget : Clight.Statement)
    (conditionFree :
      ToClight.SetupLabelFree conditionSetup)
    (thenCorrespond :
      ToClight.StatementLabelsCorrespond
        context thenSource thenTarget)
    (elseCorrespond :
      ToClight.StatementLabelsCorrespond
        context elseSource elseTarget) :
    ToClight.StatementLabelsCorrespond context
      (.ifThenElse style condition thenSource elseSource)
      (match thenSource, elseSource with
      | .skip, .skip =>
          .sequence
            (Clight.Statement.makeSeq conditionSetup)
            .skip
      | _, _ =>
          .sequence
            (Clight.Statement.makeSeq conditionSetup)
            (.ifThenElse conditionValue
              thenTarget elseTarget)) := by
  change
    Clight.StatementList.declaredLabels conditionSetup = []
      at conditionFree
  have branchesCorrespond :=
    ToClight.ResolvedLabels.append
      thenCorrespond elseCorrespond
  cases thenSource <;> cases elseSource
  · simp only [ToClight.StatementLabelsCorrespond,
      Surface.Statement.declaredLabels,
      Clight.Statement.declaredLabels,
      Clight.Statement.declaredLabels_makeSeq,
      List.append_nil]
    rw [conditionFree]
    exact .nil
  all_goals
    simp only [ToClight.StatementLabelsCorrespond,
      Surface.Statement.declaredLabels,
      Clight.Statement.declaredLabels,
      Clight.Statement.declaredLabels_makeSeq]
        at branchesCorrespond ⊢
    rw [conditionFree, List.nil_append]
    exact branchesCorrespond

/--
Every successful statement, switch-arm, and statement-list lowering preserves
the exact source-order declared-label inventory and records each identifier
resolution used by the checked lowering context.
-/
theorem ToClight.lowerStatement_producesResolvedLabels
    (context : ToClight.Context)
    (statement : Surface.Statement) :
    ToClight.Produces (ToClight.lowerStatement context statement)
      (ToClight.StatementLabelsCorrespond context statement) := by
  apply ToClight.lowerStatement.induct
    (context := context)
    (motive1 := fun statement =>
      ToClight.Produces (ToClight.lowerStatement context statement)
        (ToClight.StatementLabelsCorrespond context statement))
    (motive2 := fun arms =>
      ToClight.Produces (ToClight.lowerArms context arms)
        (ToClight.ArmLabelsCorrespond context arms))
    (motive3 := fun statements =>
      ToClight.Produces (ToClight.lowerStatements context statements)
        (ToClight.StatementListLabelsCorrespond context statements))
  case case1 =>
    rw [ToClight.lowerStatement]
    exact ToClight.Produces.pure (by
      change ToClight.ResolvedLabels context [] []
      exact .nil)
  case case2 =>
    intro value
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerEffect_producesLabelFree
        context value).bind fun statements labels =>
          ToClight.Produces.pure (by
            change ToClight.ResolvedLabels context []
              (Clight.Statement.makeSeq statements).declaredLabels
            rw [Clight.Statement.declaredLabels_makeSeq]
            exact ToClight.ResolvedLabels.of_target_empty labels)
  case case3 =>
    intro left right
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerLValue_producesLabelFree
        context left).bind fun left' leftLabels =>
          (ToClight.lowerExpr_producesLabelFree
            context right).bind fun right' rightLabels =>
              ToClight.Produces.pure (by
                change ToClight.ResolvedLabels context []
                  (Clight.Statement.makeSeq
                    (left'.1 ++ right'.setup ++
                      [ToClight.assignLValue
                        left'.2 right'.value])).declaredLabels
                apply ToClight.ResolvedLabels.of_target_empty
                simp only [Clight.Statement.declaredLabels_makeSeq,
                  Clight.StatementList.declaredLabels_append,
                  Clight.StatementList.declaredLabels,
                  ToClight.assignLValue_declaredLabels,
                  List.append_nil]
                change
                  Clight.StatementList.declaredLabels left'.1 = []
                    at leftLabels
                change
                  Clight.StatementList.declaredLabels right'.setup = []
                    at rightLabels
                rw [leftLabels, rightLabels]
                rfl)
  case case4 =>
    intro storage type name initializer unsupported
    rw [ToClight.lowerStatement]
    simp only [unsupported, ite_eq_left]
    exact ToClight.Produces.throw _
  case case5 =>
    intro storage type name initializer supported
    rw [ToClight.lowerStatement]
    simp only [supported]
    exact
      (ToClight.Produces.trivial
        (StateT.lift
          (ToClight.declarationType
            context type initializer))).bind fun declaration _ =>
              match declaration with
              | (surfaceType, type', kind) =>
                  (ToClight.Produces.trivial
                    (ToClight.resolveIdentifier
                      context name)).bind fun identifier _ =>
                        let binding : ToClight.LocalBinding := {
                          sourceName := name
                          identifier := identifier
                          type := type'
                          kind := kind
                        }
                        (ToClight.Produces.trivial
                          (ToClight.addDeclaredLocal binding)).bind fun _ _ =>
                            match initializer with
                            | none =>
                                ToClight.Produces.pure (by
                                  change
                                    ToClight.ResolvedLabels context [] []
                                  exact .nil)
                            | some value =>
                                (ToClight.lowerInitializer_producesLabelFree
                                  context binding surfaceType value).mono
                                    fun target labels => by
                                      change
                                        ToClight.ResolvedLabels
                                          context []
                                          target.declaredLabels
                                      exact
                                        ToClight.ResolvedLabels.of_target_empty
                                          labels
  case case6 =>
    intro body bodyIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.Produces.trivial
        (get : ToClight.LowerM ToClight.State)).bind fun savedState _ =>
          bodyIH.bind fun target labels =>
            (ToClight.Produces.trivial
              (modify fun state : ToClight.State =>
                { state with locals := savedState.locals })).bind fun _ _ =>
                  ToClight.Produces.pure (by
                    simpa only [ToClight.StatementLabelsCorrespond,
                      ToClight.StatementListLabelsCorrespond,
                      Surface.Statement.declaredLabels,
                      Clight.Statement.declaredLabels_sourceSeq]
                        using labels)
  case case7 =>
    intro body bodyIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.Produces.trivial
        (get : ToClight.LowerM ToClight.State)).bind fun savedState _ =>
          bodyIH.bind fun target labels =>
            (ToClight.Produces.trivial
              (modify fun state : ToClight.State =>
                { state with locals := savedState.locals })).bind fun _ _ =>
                  ToClight.Produces.pure (by
                    simpa only [ToClight.StatementLabelsCorrespond,
                      ToClight.StatementListLabelsCorrespond,
                      Surface.Statement.declaredLabels,
                      Clight.Statement.declaredLabels_sourceSeq]
                        using labels)
  case case8 =>
    intro body bodyIH
    rw [ToClight.lowerStatement]
    exact bodyIH.bind fun target labels =>
      ToClight.Produces.pure (by
        simpa only [ToClight.StatementLabelsCorrespond,
          ToClight.StatementListLabelsCorrespond,
          Surface.Statement.declaredLabels,
          Clight.Statement.declaredLabels_sourceSeq]
            using labels)
  case case9 =>
    intro style condition thenBranch elseBranch thenIH elseIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context condition).bind fun condition' conditionLabels =>
          thenIH.bind fun thenTarget thenLabels =>
            elseIH.bind fun elseTarget elseLabels =>
              by
                cases thenBranch <;> cases elseBranch <;>
                  exact
                    ToClight.Produces.pure <|
                      ToClight.ifThenElse_labelsCorrespond
                        context style condition
                        condition'.setup condition'.value
                        _ _ thenTarget elseTarget
                        conditionLabels thenLabels elseLabels
  case case10 =>
    intro discriminant arms armsIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context discriminant).bind fun discriminant' discriminantLabels =>
          armsIH.bind fun targetArms armLabels =>
            ToClight.Produces.pure (by
              change
                Clight.StatementList.declaredLabels
                    discriminant'.setup = []
                  at discriminantLabels
              simp only [ToClight.StatementLabelsCorrespond,
                ToClight.ArmLabelsCorrespond,
                Surface.Statement.declaredLabels,
                Clight.Statement.declaredLabels,
                Clight.Statement.declaredLabels_makeSeq]
                  at armLabels ⊢
              rw [discriminantLabels, List.nil_append]
              exact armLabels)
  case case11 =>
    intro condition body bodyIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context condition).bind fun condition' conditionLabels =>
          bodyIH.bind fun targetBody bodyLabels =>
            ToClight.Produces.pure (by
              change
                Clight.StatementList.declaredLabels
                    condition'.setup = []
                  at conditionLabels
              simp only [ToClight.StatementLabelsCorrespond,
                Surface.Statement.declaredLabels,
                Clight.Statement.declaredLabels,
                Clight.Statement.declaredLabels_makeSeq,
                Clight.StatementList.declaredLabels_append,
                Clight.StatementList.declaredLabels,
                List.append_nil]
                  at bodyLabels ⊢
              rw [conditionLabels]
              simpa using bodyLabels)
  case case12 =>
    rw [ToClight.lowerStatement]
    exact ToClight.Produces.pure (by
      change ToClight.ResolvedLabels context [] []
      exact .nil)
  case case13 =>
    intro value
    rw [ToClight.lowerStatement]
    exact
      (ToClight.lowerExpr_producesLabelFree
        context value).bind fun value' valueLabels =>
          ToClight.Produces.pure (by
            change ToClight.ResolvedLabels context []
              (Clight.Statement.sequence
                (Clight.Statement.makeSeq value'.setup)
                (.return (some value'.value))).declaredLabels
            apply ToClight.ResolvedLabels.of_target_empty
            simp only [Clight.Statement.declaredLabels,
              Clight.Statement.declaredLabels_makeSeq,
              List.append_nil]
            exact valueLabels)
  case case14 =>
    intro label
    rw [ToClight.lowerStatement]
    exact
      (ToClight.Produces.trivial
        (ToClight.resolveIdentifier context label)).bind fun _ _ =>
          ToClight.Produces.pure (by
            change ToClight.ResolvedLabels context [] []
            exact .nil)
  case case15 =>
    intro name body bodyIH
    rw [ToClight.lowerStatement]
    exact
      (ToClight.resolveIdentifier_producesResolution
        context name).bind fun identifier resolution =>
          bodyIH.bind fun targetBody bodyLabels =>
            ToClight.Produces.pure (by
              simpa only [ToClight.StatementLabelsCorrespond,
                ToClight.StatementListLabelsCorrespond,
                Surface.Statement.declaredLabels,
                Clight.Statement.declaredLabels,
                Clight.Statement.declaredLabels_sourceSeq]
                  using
                    ToClight.ResolvedLabels.cons
                      resolution bodyLabels)
  case case16 =>
    rw [ToClight.lowerArms]
    exact ToClight.Produces.pure (by
      change ToClight.ResolvedLabels context [] []
      exact .nil)
  case case17 =>
    intro value body arms bodyIH armsIH
    rw [ToClight.lowerArms]
    exact bodyIH.bind fun targetBody bodyLabels =>
      armsIH.bind fun targetArms armLabels =>
        ToClight.Produces.pure (by
          simpa only [ToClight.ArmLabelsCorrespond,
            ToClight.StatementListLabelsCorrespond,
            Surface.Arms.declaredLabels,
            Clight.LabeledStatements.declaredLabels,
            Clight.Statement.declaredLabels_sourceSeq]
              using
                ToClight.ResolvedLabels.append
                  bodyLabels armLabels)
  case case18 =>
    rw [ToClight.lowerStatements]
    exact ToClight.Produces.pure (by
      change ToClight.ResolvedLabels context [] []
      exact .nil)
  case case19 =>
    intro statement statements headIH tailIH
    rw [ToClight.lowerStatements]
    exact headIH.bind fun targetHead headLabels =>
      tailIH.bind fun targetTail tailLabels =>
        ToClight.Produces.pure (by
          simpa only [ToClight.StatementLabelsCorrespond,
            ToClight.StatementListLabelsCorrespond,
            Surface.Statements.declaredLabels,
            Clight.StatementList.declaredLabels]
              using
                ToClight.ResolvedLabels.append
                  headLabels tailLabels)

/-- Public list-level form of exact statement-label preservation. -/
theorem ToClight.lowerStatements_producesResolvedLabels
    (context : ToClight.Context)
    (statements : List Surface.Statement) :
    ToClight.Produces (ToClight.lowerStatements context statements)
      (ToClight.StatementListLabelsCorrespond context statements) := by
  induction statements with
  | nil =>
      rw [ToClight.lowerStatements]
      exact ToClight.Produces.pure (by
        change ToClight.ResolvedLabels context [] []
        exact .nil)
  | cons statement statements inductionHypothesis =>
      rw [ToClight.lowerStatements]
      exact
        (ToClight.lowerStatement_producesResolvedLabels
          context statement).bind fun targetHead headLabels =>
            inductionHypothesis.bind fun targetTail tailLabels =>
              ToClight.Produces.pure (by
                simpa only [ToClight.StatementLabelsCorrespond,
                  ToClight.StatementListLabelsCorrespond,
                  Surface.Statements.declaredLabels,
                  Clight.StatementList.declaredLabels]
                    using
                      ToClight.ResolvedLabels.append
                        headLabels tailLabels)

/--
Injective source-name allocation transfers inventory exclusion from a Surface
label name to its resolved CompCert identifier.
-/
theorem ToClight.ResolvedLabels.identifier_not_mem
    {context : ToClight.Context}
    (injective : context.SourceIdentifiersInjective)
    {name : String}
    {identifier : Clight.Ident}
    (nameResolution :
      context.identifier name = some identifier)
    {names : List String}
    {identifiers : List Clight.Ident}
    (correspond :
      ToClight.ResolvedLabels context names identifiers)
    (nameAbsent : name ∉ names) :
    identifier ∉ identifiers := by
  induction correspond with
  | nil =>
      simp
  | @cons headName headIdentifier tailNames tailIdentifiers
      headResolution tailCorrespond inductionHypothesis =>
      simp only [List.mem_cons, not_or] at nameAbsent ⊢
      exact
        ⟨injective.identifiers_ne
            nameAbsent.1 nameResolution headResolution,
          inductionHypothesis nameAbsent.2⟩

/--
Injective source-name allocation transports a duplicate-free source label
inventory to its exact resolved CompCert identifier inventory.
-/
theorem ToClight.ResolvedLabels.target_nodup
    {context : ToClight.Context}
    (injective : context.SourceIdentifiersInjective)
    {names : List String}
    {identifiers : List Clight.Ident}
    (correspond :
      ToClight.ResolvedLabels context names identifiers)
    (sourceNodup : names.Nodup) :
    identifiers.Nodup := by
  induction correspond with
  | nil =>
      simp
  | cons resolved tail inductionHypothesis =>
      simp only [List.nodup_cons] at sourceNodup ⊢
      exact
        ⟨ToClight.ResolvedLabels.identifier_not_mem
            injective resolved tail sourceNodup.1,
          inductionHypothesis sourceNodup.2⟩

/-- List lowering transfers a missing Surface label to Clight absence. -/
theorem ToClight.StatementListLabelsCorrespond.labelAbsent
    {context : ToClight.Context}
    (injective : context.SourceIdentifiersInjective)
    {name : String}
    {identifier : Clight.Ident}
    (nameResolution :
      context.identifier name = some identifier)
    {source : List Surface.Statement}
    {target : List Clight.Statement}
    (correspond :
      ToClight.StatementListLabelsCorrespond context source target)
    (sourceAbsent :
      name ∉ Surface.Statements.declaredLabels source) :
    Clight.StatementList.LabelAbsent identifier target := by
  rw [Clight.StatementList.labelAbsent_iff_not_mem_declaredLabels]
  exact
    ToClight.ResolvedLabels.identifier_not_mem
      injective nameResolution correspond sourceAbsent

mutual

  /--
  Structural label absence makes CompCert's statement lookup fail for every
  continuation.
  -/
  theorem findLabel_eq_none_of_absent
      {model : ClightSemantics.Model}
      (label : Clight.Ident)
      (statement : Clight.Statement)
      (absent : statement.LabelAbsent label)
      (continuation : ClightSemantics.Continuation model) :
      ClightSemantics.findLabel label statement continuation = none := by
    cases statement with
    | sequence first second =>
        simp only [Clight.Statement.LabelAbsent] at absent
        simp only [ClightSemantics.findLabel]
        rw [findLabel_eq_none_of_absent label first absent.1]
        exact findLabel_eq_none_of_absent label second absent.2 continuation
    | ifThenElse condition thenBranch elseBranch =>
        simp only [Clight.Statement.LabelAbsent] at absent
        simp only [ClightSemantics.findLabel]
        rw [findLabel_eq_none_of_absent label thenBranch absent.1]
        exact
          findLabel_eq_none_of_absent label elseBranch absent.2 continuation
    | loop body increment =>
        simp only [Clight.Statement.LabelAbsent] at absent
        simp only [ClightSemantics.findLabel]
        rw [findLabel_eq_none_of_absent label body absent.1]
        exact
          findLabel_eq_none_of_absent label increment absent.2
            (.loopIncrement body increment continuation)
    | switch discriminant statements =>
        simp only [Clight.Statement.LabelAbsent] at absent
        simp only [ClightSemantics.findLabel]
        exact
          findLabelInLabeled_eq_none_of_absent label statements absent
            (.switch continuation)
    | label candidate body =>
        simp only [Clight.Statement.LabelAbsent] at absent
        simp only [ClightSemantics.findLabel, ite_eq_right absent.1]
        exact findLabel_eq_none_of_absent label body absent.2 continuation
    | _ =>
        rfl

  /--
  Structural label absence makes CompCert's switch-list lookup fail for every
  continuation.
  -/
  theorem findLabelInLabeled_eq_none_of_absent
      {model : ClightSemantics.Model}
      (label : Clight.Ident)
      (statements : Clight.LabeledStatements)
      (absent : statements.LabelAbsent label)
      (continuation : ClightSemantics.Continuation model) :
      ClightSemantics.findLabelInLabeled label statements continuation =
        none := by
    cases statements with
    | nil =>
        rfl
    | cons value body tail =>
        simp only [Clight.LabeledStatements.LabelAbsent] at absent
        simp only [ClightSemantics.findLabelInLabeled]
        rw [findLabel_eq_none_of_absent label body absent.1]
        exact
          findLabelInLabeled_eq_none_of_absent label tail absent.2
            continuation

end

/--
Structural absence for a source-order list supplies the prefix premise used
by generated-label placement theorems.
-/
theorem Clight.StatementList.LabelAbsent.findLabel
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {statements : List Clight.Statement}
    (absent : Clight.StatementList.LabelAbsent label statements) :
    ∀ statement ∈ statements,
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.findLabel label statement continuation = none := by
  intro statement member continuation
  exact
    findLabel_eq_none_of_absent label statement
      (absent statement member) continuation

end LeanCodegen.EmitC.LabelReadiness
