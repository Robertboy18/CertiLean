/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Code

/-!
# Generated-code regions inside a function

Recursive source execution enters code nested under generated case branches
and join labels. This module records a compositional semantic occurrence:
every successful CompCert label lookup inside the selected statement is the
same lookup in the enclosing generated function.

The wrapper couples that occurrence to the exact checked lowering
of the current basic block and its target tail. It contains compiler and syntax
evidence only; runtime state and execution remain in the recursive
relation.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- Two Clight label inventories share no identifier. -/
def LabelInventoriesDisjoint
    (left right : List Clight.Ident) : Prop :=
  ∀ label, label ∈ left → label ∈ right → False

/--
A duplicate-free concatenated inventory separates every label on its left
from every label on its right.
-/
theorem LabelInventoriesDisjoint.of_nodup_append
    {left right : List Clight.Ident}
    (nodup : (left ++ right).Nodup) :
    LabelInventoriesDisjoint left right := by
  intro label inLeft inRight
  exact
    (List.nodup_append.mp nodup).2.2
      label inLeft label inRight rfl

/-- A successful CompCert lookup identifies a label declared by the statement. -/
theorem label_mem_declaredLabels_of_findLabel
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {statement body : Clight.Statement}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    (lookup :
      ClightSemantics.findLabel label statement continuation =
        some (body, bodyContinuation)) :
    label ∈ statement.declaredLabels := by
  apply Classical.byContradiction
  intro absent
  have structuralAbsent :
      statement.LabelAbsent label :=
    (Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
      label statement).2 absent
  have lookupNone :=
    LabelReadiness.findLabel_eq_none_of_absent
      label statement structuralAbsent continuation
  rw [lookupNone] at lookup
  cases lookup

/--
A label declared by a member statement occurs in the complete source-order
statement-list inventory.
-/
theorem label_mem_statementList_declaredLabels
    {label : Clight.Ident}
    {statement : Clight.Statement}
    {statements : List Clight.Statement}
    (statementMember :
      statement ∈ statements)
    (labelMember :
      label ∈ statement.declaredLabels) :
    label ∈ Clight.StatementList.declaredLabels statements := by
  induction statements with
  | nil =>
      simp at statementMember
  | cons head tail induction =>
      simp only [List.mem_cons] at statementMember
      simp only [Clight.StatementList.declaredLabels, List.mem_append]
      cases statementMember with
      | inl statement_eq =>
          subst statement
          exact Or.inl labelMember
      | inr tailMember =>
          exact Or.inr (induction tailMember)

/--
A successful lookup through a Clight labeled-statement list identifies a label
declared by that list.
-/
theorem label_mem_labeledStatements_declaredLabels_of_findLabel
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {statements : Clight.LabeledStatements}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {body : Clight.Statement}
    (lookup :
      ClightSemantics.findLabelInLabeled label statements continuation =
        some (body, bodyContinuation)) :
    label ∈ statements.declaredLabels := by
  cases statements with
  | nil =>
      simp only [ClightSemantics.findLabelInLabeled] at lookup
      cases lookup
  | cons value statement tail =>
      simp only [ClightSemantics.findLabelInLabeled] at lookup
      cases statementLookup :
          ClightSemantics.findLabel label statement
            (.sequence
              (ClightSemantics.sequenceOfLabeledStatements tail)
              continuation) with
      | none =>
          rw [statementLookup] at lookup
          simp only [Clight.LabeledStatements.declaredLabels,
            List.mem_append]
          exact
            Or.inr
              (label_mem_labeledStatements_declaredLabels_of_findLabel
                (statements := tail) lookup)
      | some result =>
          rw [statementLookup] at lookup
          cases lookup
          simp only [Clight.LabeledStatements.declaredLabels,
            List.mem_append]
          exact
            Or.inl
              (label_mem_declaredLabels_of_findLabel statementLookup)
termination_by structural statements

/--
Skip one earlier switch arm when a lookup succeeds in the remaining arms.
Duplicate-free labels ensure the earlier body cannot shadow that lookup.
-/
theorem findLabelInLabeled_cons_of_tail
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {value : Option Int}
    {statement : Clight.Statement}
    {tail : Clight.LabeledStatements}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {body : Clight.Statement}
    (nodup :
      (statement.declaredLabels ++ tail.declaredLabels).Nodup)
    (lookup :
      ClightSemantics.findLabelInLabeled label tail continuation =
        some (body, bodyContinuation)) :
    ClightSemantics.findLabelInLabeled label
        (.cons value statement tail) continuation =
      some (body, bodyContinuation) := by
  have inTail :
      label ∈ tail.declaredLabels :=
    label_mem_labeledStatements_declaredLabels_of_findLabel lookup
  have notInStatement :
      label ∉ statement.declaredLabels := by
    intro inStatement
    exact
      (List.nodup_append.mp nodup).2.2
        label inStatement label inTail rfl
  have statementAbsent :
      statement.LabelAbsent label :=
    (Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
      label statement).2 notInStatement
  simp only [ClightSemantics.findLabelInLabeled]
  rw [LabelReadiness.findLabel_eq_none_of_absent
    label statement statementAbsent]
  exact lookup

/--
Lookup in a suffix returned by exact case-label selection lifts to lookup in
the original labeled-statement list.
-/
theorem findLabelInLabeled_of_selectSwitchCase
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {value : Int}
    {statements selected : Clight.LabeledStatements}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {body : Clight.Statement}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitchCase value statements =
        some selected)
    (lookup :
      ClightSemantics.findLabelInLabeled label selected continuation =
        some (body, bodyContinuation)) :
    ClightSemantics.findLabelInLabeled label statements continuation =
      some (body, bodyContinuation) := by
  cases statements with
  | nil =>
      simp only [ClightSemantics.selectSwitchCase] at selection
      cases selection
  | cons candidate statement tail =>
      have splitNodup :
          (statement.declaredLabels ++ tail.declaredLabels).Nodup := by
        simpa only [Clight.LabeledStatements.declaredLabels] using nodup
      have tailNodup : tail.declaredLabels.Nodup :=
        (List.nodup_append.mp splitNodup).2.1
      cases candidate with
      | none =>
          have tailSelection :
              ClightSemantics.selectSwitchCase value tail =
                some selected := by
            simpa only [ClightSemantics.selectSwitchCase] using selection
          exact
            findLabelInLabeled_cons_of_tail splitNodup
              (findLabelInLabeled_of_selectSwitchCase
                (statements := tail)
                tailNodup tailSelection lookup)
      | some candidate =>
          by_cases equal : candidate = value
          · have selected_eq :
                selected = .cons (some candidate) statement tail := by
              have equality :
                  some (.cons (some candidate) statement tail) =
                    some selected := by
                simpa only [ClightSemantics.selectSwitchCase, equal,
                  ite_eq_left] using selection
              exact (Option.some.inj equality).symm
            subst selected
            exact lookup
          · have tailSelection :
                ClightSemantics.selectSwitchCase value tail =
                  some selected := by
              simpa [ClightSemantics.selectSwitchCase, equal] using selection
            exact
              findLabelInLabeled_cons_of_tail splitNodup
                (findLabelInLabeled_of_selectSwitchCase
                  (statements := tail)
                  tailNodup tailSelection lookup)
termination_by structural statements

/--
Lookup in a suffix returned by default-arm selection lifts to lookup in the
original labeled-statement list.
-/
theorem findLabelInLabeled_of_selectSwitchDefault
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {statements selected : Clight.LabeledStatements}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {body : Clight.Statement}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitchDefault statements = selected)
    (lookup :
      ClightSemantics.findLabelInLabeled label selected continuation =
        some (body, bodyContinuation)) :
    ClightSemantics.findLabelInLabeled label statements continuation =
      some (body, bodyContinuation) := by
  cases statements with
  | nil =>
      have selected_eq : selected = .nil := by
        simpa only [ClightSemantics.selectSwitchDefault] using
          selection.symm
      rw [selected_eq] at lookup
      exact lookup
  | cons candidate statement tail =>
      have splitNodup :
          (statement.declaredLabels ++ tail.declaredLabels).Nodup := by
        simpa only [Clight.LabeledStatements.declaredLabels] using nodup
      have tailNodup : tail.declaredLabels.Nodup :=
        (List.nodup_append.mp splitNodup).2.1
      cases candidate with
      | none =>
          have selected_eq :
              selected = .cons none statement tail := by
            simpa only [ClightSemantics.selectSwitchDefault] using
              selection.symm
          subst selected
          exact lookup
      | some candidate =>
          have tailSelection :
              ClightSemantics.selectSwitchDefault tail = selected := by
            simpa only [ClightSemantics.selectSwitchDefault] using selection
          exact
            findLabelInLabeled_cons_of_tail splitNodup
              (findLabelInLabeled_of_selectSwitchDefault
                (statements := tail)
                tailNodup tailSelection lookup)
termination_by structural statements

/--
Lookup in the exact runtime-selected switch suffix lifts to lookup in the
complete emitted switch.
-/
theorem findLabelInLabeled_of_selectSwitch
    {model : ClightSemantics.Model}
    {label : Clight.Ident}
    {value : Int}
    {statements selected : Clight.LabeledStatements}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {body : Clight.Statement}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitch value statements = selected)
    (lookup :
      ClightSemantics.findLabelInLabeled label selected continuation =
        some (body, bodyContinuation)) :
    ClightSemantics.findLabelInLabeled label statements continuation =
      some (body, bodyContinuation) := by
  unfold ClightSemantics.selectSwitch at selection
  cases caseSelection :
      ClightSemantics.selectSwitchCase value statements with
  | some selectedCase =>
      rw [caseSelection] at selection
      subst selected
      exact
        findLabelInLabeled_of_selectSwitchCase
          nodup caseSelection lookup
  | none =>
      rw [caseSelection] at selection
      exact
        findLabelInLabeled_of_selectSwitchDefault
          nodup selection lookup

/--
A suffix returned by exact case-label selection inherits duplicate-free
declared labels from the complete emitted switch.
-/
theorem declaredLabels_nodup_of_selectSwitchCase
    {value : Int}
    {statements selected : Clight.LabeledStatements}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitchCase value statements =
        some selected) :
    selected.declaredLabels.Nodup := by
  cases statements with
  | nil =>
      simp only [ClightSemantics.selectSwitchCase] at selection
      cases selection
  | cons candidate statement tail =>
      have splitNodup :
          (statement.declaredLabels ++ tail.declaredLabels).Nodup := by
        simpa only [Clight.LabeledStatements.declaredLabels] using nodup
      have tailNodup : tail.declaredLabels.Nodup :=
        (List.nodup_append.mp splitNodup).2.1
      cases candidate with
      | none =>
          exact
            declaredLabels_nodup_of_selectSwitchCase
              (statements := tail)
              tailNodup
              (by
                simpa only [ClightSemantics.selectSwitchCase] using
                  selection)
      | some candidate =>
          by_cases equal : candidate = value
          · have selected_eq :
                selected =
                  .cons (some candidate) statement tail := by
              have equality :
                  some (.cons (some candidate) statement tail) =
                    some selected := by
                simpa only [ClightSemantics.selectSwitchCase, equal,
                  ite_eq_left] using selection
              exact (Option.some.inj equality).symm
            subst selected
            simpa only [Clight.LabeledStatements.declaredLabels] using
              splitNodup
          · exact
              declaredLabels_nodup_of_selectSwitchCase
                (statements := tail)
                tailNodup
                (by
                  simpa [ClightSemantics.selectSwitchCase, equal] using
                    selection)
termination_by structural statements

/--
The suffix returned by default-arm selection inherits duplicate-free declared
labels from the complete emitted switch.
-/
theorem declaredLabels_nodup_of_selectSwitchDefault
    {statements selected : Clight.LabeledStatements}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitchDefault statements = selected) :
    selected.declaredLabels.Nodup := by
  cases statements with
  | nil =>
      have selected_eq : selected = .nil := by
        simpa only [ClightSemantics.selectSwitchDefault] using
          selection.symm
      rw [selected_eq]
      exact nodup
  | cons candidate statement tail =>
      have splitNodup :
          (statement.declaredLabels ++ tail.declaredLabels).Nodup := by
        simpa only [Clight.LabeledStatements.declaredLabels] using nodup
      have tailNodup : tail.declaredLabels.Nodup :=
        (List.nodup_append.mp splitNodup).2.1
      cases candidate with
      | none =>
          have selected_eq :
              selected = .cons none statement tail := by
            simpa only [ClightSemantics.selectSwitchDefault] using
              selection.symm
          rw [selected_eq]
          simpa only [Clight.LabeledStatements.declaredLabels] using
            splitNodup
      | some candidate =>
          exact
            declaredLabels_nodup_of_selectSwitchDefault
              (statements := tail)
              tailNodup
              (by
                simpa only [ClightSemantics.selectSwitchDefault] using
                  selection)
termination_by structural statements

/--
The runtime-selected switch suffix inherits duplicate-free declared labels
from the complete emitted switch.
-/
theorem declaredLabels_nodup_of_selectSwitch
    {value : Int}
    {statements selected : Clight.LabeledStatements}
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitch value statements = selected) :
    selected.declaredLabels.Nodup := by
  unfold ClightSemantics.selectSwitch at selection
  cases caseSelection :
      ClightSemantics.selectSwitchCase value statements with
  | some selectedCase =>
      rw [caseSelection] at selection
      subst selected
      exact
        declaredLabels_nodup_of_selectSwitchCase
          nodup caseSelection
  | none =>
      rw [caseSelection] at selection
      exact
        declaredLabels_nodup_of_selectSwitchDefault
          nodup selection

/--
Every label resolved inside `inner` at `innerContinuation` resolves to the
same body and continuation inside `outer` at `outerContinuation`.
-/
structure StatementSubregion
    (model : ClightSemantics.Model)
    (outer inner : Clight.Statement)
    (outerContinuation innerContinuation :
      ClightSemantics.Continuation model) : Prop where
  lift :
    ∀ {label : Clight.Ident}
        {body : Clight.Statement}
        {bodyContinuation : ClightSemantics.Continuation model},
      ClightSemantics.findLabel label inner innerContinuation =
          some (body, bodyContinuation) →
        ClightSemantics.findLabel label outer outerContinuation =
          some (body, bodyContinuation)

namespace StatementSubregion

/-- Every statement is a subregion of itself. -/
theorem refl
    {model : ClightSemantics.Model}
    (statement : Clight.Statement)
    (continuation : ClightSemantics.Continuation model) :
    StatementSubregion model statement statement continuation
      continuation where
  lift := fun lookup => lookup

/-- Label-lookup subregions compose. -/
theorem trans
    {model : ClightSemantics.Model}
    {outer middle inner : Clight.Statement}
    {outerContinuation middleContinuation innerContinuation :
      ClightSemantics.Continuation model}
    (outerRegion :
      StatementSubregion model outer middle outerContinuation
        middleContinuation)
    (innerRegion :
      StatementSubregion model middle inner middleContinuation
        innerContinuation) :
    StatementSubregion model outer inner outerContinuation
      innerContinuation where
  lift := fun lookup => outerRegion.lift (innerRegion.lift lookup)

/--
The right side of a Clight sequence is a lookup subregion when the left side
has no labels that also occur on the right.
-/
theorem sequenceSecond
    {model : ClightSemantics.Model}
    (first second : Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (disjoint :
      LabelInventoriesDisjoint
        first.declaredLabels second.declaredLabels) :
    StatementSubregion model (.sequence first second) second continuation
      continuation where
  lift := by
    intro label body bodyContinuation lookup
    have inSecond :
        label ∈ second.declaredLabels :=
      label_mem_declaredLabels_of_findLabel lookup
    have notInFirst :
        label ∉ first.declaredLabels :=
      fun inFirst => disjoint label inFirst inSecond
    have firstAbsent :
        first.LabelAbsent label :=
      (Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
        label first).2 notInFirst
    simp only [ClightSemantics.findLabel]
    rw [LabelReadiness.findLabel_eq_none_of_absent
      label first firstAbsent (.sequence second continuation)]
    exact lookup

/--
The then branch is searched before the else branch, so it is always a lookup
subregion under the branch continuation.
-/
theorem ifThenBranch
    {model : ClightSemantics.Model}
    (condition : Clight.Expr)
    (thenBranch elseBranch : Clight.Statement)
    (continuation : ClightSemantics.Continuation model) :
    StatementSubregion model
      (.ifThenElse condition thenBranch elseBranch)
      thenBranch continuation continuation where
  lift := by
    intro label body bodyContinuation lookup
    simp only [ClightSemantics.findLabel]
    rw [lookup]

/--
The else branch is a lookup subregion when the then and else label inventories
are disjoint.
-/
theorem ifElseBranch
    {model : ClightSemantics.Model}
    (condition : Clight.Expr)
    (thenBranch elseBranch : Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (disjoint :
      LabelInventoriesDisjoint
        thenBranch.declaredLabels elseBranch.declaredLabels) :
    StatementSubregion model
      (.ifThenElse condition thenBranch elseBranch)
      elseBranch continuation continuation where
  lift := by
    intro label body bodyContinuation lookup
    have inElse :
        label ∈ elseBranch.declaredLabels :=
      label_mem_declaredLabels_of_findLabel lookup
    have notInThen :
        label ∉ thenBranch.declaredLabels :=
      fun inThen => disjoint label inThen inElse
    have thenAbsent :
        thenBranch.LabelAbsent label :=
      (Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
        label thenBranch).2 notInThen
    simp only [ClightSemantics.findLabel]
    rw [LabelReadiness.findLabel_eq_none_of_absent
      label thenBranch thenAbsent continuation]
    exact lookup

/--
The body at the head of the runtime-selected switch suffix is a lookup
subregion of the complete emitted switch.
-/
theorem switchSelectedBody
    {model : ClightSemantics.Model}
    (discriminant : Clight.Expr)
    (statements : Clight.LabeledStatements)
    (value : Int)
    (selectedLabel : Option Int)
    (selectedBody : Clight.Statement)
    (selectedTail : Clight.LabeledStatements)
    (continuation : ClightSemantics.Continuation model)
    (nodup : statements.declaredLabels.Nodup)
    (selection :
      ClightSemantics.selectSwitch value statements =
        .cons selectedLabel selectedBody selectedTail) :
    StatementSubregion model
      (.switch discriminant statements) selectedBody continuation
      (.sequence
        (ClightSemantics.sequenceOfLabeledStatements selectedTail)
        (.switch continuation)) where
  lift := by
    intro label body bodyContinuation lookup
    have selectedLookup :
        ClightSemantics.findLabelInLabeled label
            (.cons selectedLabel selectedBody selectedTail)
            (.switch continuation) =
          some (body, bodyContinuation) := by
      simp only [ClightSemantics.findLabelInLabeled]
      rw [lookup]
    have allLookup :=
      findLabelInLabeled_of_selectSwitch nodup selection selectedLookup
    simpa only [ClightSemantics.findLabel] using allLookup

/--
The body of a distinct enclosing label is a lookup subregion. Label absence
rules out the one shadowing case in which the outer label would be selected
before the body.
-/
theorem labelBody
    {model : ClightSemantics.Model}
    (enclosingLabel : Clight.Ident)
    (body : Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (enclosingAbsent :
      body.LabelAbsent enclosingLabel) :
    StatementSubregion model (.label enclosingLabel body) body
      continuation continuation where
  lift := by
    intro label target bodyContinuation lookup
    have label_ne :
        enclosingLabel ≠ label := by
      intro equality
      subst label
      have lookupNone :=
        LabelReadiness.findLabel_eq_none_of_absent
          enclosingLabel body enclosingAbsent continuation
      rw [lookupNone] at lookup
      cases lookup
    simpa only [ClightSemantics.findLabel, ite_eq_right label_ne] using lookup

/--
Select one exact statement from a generated source sequence. Disjoint label
inventories ensure no earlier statement shadows a lookup from the selected
statement.
-/
theorem sourceSeqStatement
    {model : ClightSemantics.Model}
    (before after : List Clight.Statement)
    (selected : Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (disjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels before)
        selected.declaredLabels) :
    StatementSubregion model
      (Clight.Statement.sourceSeq (before ++ selected :: after))
      selected continuation
      (ClightSemantics.Continuation.afterSourceSeq after continuation) where
  lift := by
    intro label body bodyContinuation lookup
    apply
      ClightSemantics.findLabel_sourceSeq_insert_statement
        before after continuation
    · intro statement statementMember nextContinuation
      have inSelected :
          label ∈ selected.declaredLabels :=
        label_mem_declaredLabels_of_findLabel lookup
      have notInBefore :
          label ∉ Clight.StatementList.declaredLabels before :=
        fun inBefore => disjoint label inBefore inSelected
      have notInStatement :
          label ∉ statement.declaredLabels :=
        fun inStatement =>
          notInBefore
            (label_mem_statementList_declaredLabels
              statementMember inStatement)
      exact
        LabelReadiness.findLabel_eq_none_of_absent
          label statement
          ((Clight.Statement.labelAbsent_iff_not_mem_declaredLabels
            label statement).2 notInStatement)
          nextContinuation
    · exact lookup

/--
The remaining suffix of a generated source sequence is a lookup subregion when
the executed prefix and remaining suffix have disjoint label inventories.
-/
theorem sourceSeqSuffix
    {model : ClightSemantics.Model}
    (before suffix : List Clight.Statement)
    (continuation : ClightSemantics.Continuation model)
    (disjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels before)
        (Clight.StatementList.declaredLabels suffix)) :
    StatementSubregion model
      (Clight.Statement.sourceSeq (before ++ suffix))
      (Clight.Statement.sourceSeq suffix)
      continuation continuation where
  lift := by
    intro label body bodyContinuation lookup
    have inSuffix :
        label ∈ Clight.StatementList.declaredLabels suffix := by
      rw [← Clight.Statement.declaredLabels_sourceSeq]
      exact label_mem_declaredLabels_of_findLabel lookup
    have suffixNonempty :
        Clight.Statement.sourceSeq suffix ≠ .skip := by
      intro suffix_eq
      rw [suffix_eq] at lookup
      simp only [ClightSemantics.findLabel] at lookup
      cases lookup
    induction before with
    | nil =>
        exact lookup
    | cons head before induction =>
        have headAbsent :
            head.LabelAbsent label := by
          rw [Clight.Statement.labelAbsent_iff_not_mem_declaredLabels]
          intro inHead
          exact
            disjoint label
              (by
                simp only [Clight.StatementList.declaredLabels,
                  List.mem_append]
                exact Or.inl inHead)
              inSuffix
        have tailDisjoint :
            LabelInventoriesDisjoint
              (Clight.StatementList.declaredLabels before)
              (Clight.StatementList.declaredLabels suffix) := by
          intro candidate inPrefix inSuffix'
          exact
            disjoint candidate
              (by
                simp only [Clight.StatementList.declaredLabels,
                  List.mem_append]
                exact Or.inr inPrefix)
              inSuffix'
        rw [List.cons_append, Clight.Statement.sourceSeq]
        apply ClightSemantics.findLabel_sourceSequence_of_left_absent
        · intro nextContinuation
          exact
            LabelReadiness.findLabel_eq_none_of_absent
              label head headAbsent nextContinuation
        · exact induction tailDisjoint
        · exact
            Clight.Statement.sourceSeq_append_ne_skip_of_right
              before suffix suffixNonempty

end StatementSubregion

/--
One exact statement region inside the complete generated Clight function.

The function lookup starts at the call continuation used by CompCert `goto`;
the selected statement may have a more deeply nested execution continuation.
-/
structure StatementRegion
    (model : ClightSemantics.Model)
    (function : Clight.Function)
    (functionContinuation regionContinuation :
      ClightSemantics.Continuation model)
    (statement : Clight.Statement) : Prop where
  subregion :
    StatementSubregion model function.body statement
      functionContinuation.callContinuation regionContinuation

namespace StatementRegion

/-- The complete function body is its own initial lookup region. -/
theorem ofFunctionBody
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation : ClightSemantics.Continuation model} :
    StatementRegion model function functionContinuation
      functionContinuation.callContinuation function.body where
  subregion :=
    StatementSubregion.refl function.body
      functionContinuation.callContinuation

/-- Restrict a function region to a nested lookup subregion. -/
theorem nest
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation outerContinuation innerContinuation :
      ClightSemantics.Continuation model}
    {outer inner : Clight.Statement}
    (region :
      StatementRegion model function functionContinuation
        outerContinuation outer)
    (innerRegion :
      StatementSubregion model outer inner outerContinuation
        innerContinuation) :
    StatementRegion model function functionContinuation
      innerContinuation inner where
  subregion := region.subregion.trans innerRegion

/-- Resolve one exact generated label through the enclosing function region. -/
theorem resolve
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation regionContinuation bodyContinuation :
      ClightSemantics.Continuation model}
    {statement body : Clight.Statement}
    {label : Clight.Ident}
    (region :
      StatementRegion model function functionContinuation
        regionContinuation statement)
    (lookup :
      ClightSemantics.findLabel label statement regionContinuation =
        some (body, bodyContinuation)) :
    ClightSemantics.findLabel label function.body
        functionContinuation.callContinuation =
      some (body, bodyContinuation) :=
  region.subregion.lift lookup

/--
Package a resolved label whose body is represented as a generated statement
list.
-/
theorem toResolvedLabelPlacement
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation regionContinuation bodyContinuation :
      ClightSemantics.Continuation model}
    {statement : Clight.Statement}
    {bodyStatements : List Clight.Statement}
    {label : Clight.Ident}
    (region :
      StatementRegion model function functionContinuation
        regionContinuation statement)
    (lookup :
      ClightSemantics.findLabel label statement regionContinuation =
        some
          (Clight.Statement.sourceSeq bodyStatements, bodyContinuation)) :
    ResolvedLabelPlacement model function functionContinuation
      bodyContinuation label bodyStatements where
  lookup := region.resolve lookup

/--
Locate the body of one exact label statement inside a generated function
source sequence.
-/
theorem ofSourceSeqLabelBody
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation : ClightSemantics.Continuation model}
    {before after : List Clight.Statement}
    {entryLabel : Clight.Ident}
    {body : Clight.Statement}
    (functionBody :
      function.body =
        Clight.Statement.sourceSeq
          (before ++ Clight.Statement.label entryLabel body :: after))
    (beforeDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels before)
        (Clight.Statement.label entryLabel body).declaredLabels)
    (entryLabelAbsent :
      body.LabelAbsent entryLabel) :
    StatementRegion model function functionContinuation
      (ClightSemantics.Continuation.afterSourceSeq
        after functionContinuation.callContinuation)
      body := by
  have whole :
      StatementRegion model function functionContinuation
        functionContinuation.callContinuation function.body :=
    StatementRegion.ofFunctionBody
  have selected :
      StatementSubregion model function.body
        (.label entryLabel body)
        functionContinuation.callContinuation
        (ClightSemantics.Continuation.afterSourceSeq
          after functionContinuation.callContinuation) := by
    rw [functionBody]
    exact
      StatementSubregion.sourceSeqStatement
        before after (.label entryLabel body)
          functionContinuation.callContinuation beforeDisjoint
  exact
    (whole.nest selected).nest
      (StatementSubregion.labelBody entryLabel body
        (ClightSemantics.Continuation.afterSourceSeq
          after functionContinuation.callContinuation)
        entryLabelAbsent)

/-- Restrict a function region to a remaining generated source-sequence suffix. -/
theorem sourceSeqSuffix
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {before suffix : List Clight.Statement}
    (region :
      StatementRegion model function functionContinuation
        regionContinuation
        (Clight.Statement.sourceSeq (before ++ suffix)))
    (disjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels before)
        (Clight.StatementList.declaredLabels suffix)) :
    StatementRegion model function functionContinuation regionContinuation
      (Clight.Statement.sourceSeq suffix) :=
  region.nest
    (StatementSubregion.sourceSeqSuffix
      before suffix regionContinuation disjoint)

end StatementRegion

/--
The exact generated body represented at one recursive basic-block
entry, together with its occurrence in the complete generated function.
-/
structure CodeRegion
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (entryLoweringState : ToClight.State)
    (functionContinuation regionContinuation :
      ClightSemantics.Continuation model)
    (code : Code .impure)
    (clightTail : List Clight.Statement) : Type where
  lowering :
    BasicBlockLoweringCertificate directContext clightContext
      entryLoweringState code
  occurrence :
    StatementRegion model function functionContinuation
      regionContinuation
      (Clight.Statement.sourceSeq
        (lowering.clightStatements ++ clightTail))
  functionLabelsNodup :
    function.body.declaredLabels.Nodup
  joinInitialState : ToClight.State
  basicFinalVariableMember :
    ∀ item,
      item ∈ lowering.finalState.variables →
        item ∈ joinInitialState.variables
  basicFinalStringEntryMember :
    ∀ entry,
      entry ∈ lowering.finalState.stringTable.entries →
        entry ∈ joinInitialState.stringTable.entries
  joinLowering :
    JoinTailLoweringCertificate directContext clightContext
      joinInitialState code
  joinOccurrence :
    StatementRegion model function functionContinuation
      regionContinuation
      (Clight.Statement.sourceSeq joinLowering.clightStatements)
  codeLabelsNodup :
    (Clight.StatementList.declaredLabels
      (lowering.clightStatements ++
        joinLowering.clightStatements)).Nodup
  joinLabelsNodup :
    (Clight.StatementList.declaredLabels
      joinLowering.clightStatements).Nodup
  joinFinalVariableMember :
    ∀ item,
      item ∈ joinLowering.finalState.variables →
        item ∈ function.variables
  joinFinalStringEntryMember :
    ∀ entry,
      entry ∈ joinLowering.finalState.stringTable.entries →
        entry ∈ functionStringTable.entries

/--
The complete generated-C decomposition at one lexical join declaration.

The declared label is resolved through the enclosing generated function, its
body receives the exact continuation installed by CompCert label lookup, and
both recursive regions retain their checked lowering.
-/
structure JoinPointRegionDecomposition
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (initialState : ToClight.State)
    (functionContinuation regionContinuation :
      ClightSemantics.Continuation model)
    (declaration : FunDecl .impure)
    (next : Code .impure)
    (clightTail : List Clight.Statement)
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation regionContinuation
        (.jp declaration next) clightTail) : Type where
  lowering :
    JoinPointLoweringDecomposition directContext clightContext
      region.joinInitialState declaration next region.joinLowering
  bodyContinuation : ClightSemantics.Continuation model
  bodyContinuation_eq :
    bodyContinuation =
      ClightSemantics.Continuation.afterSourceSeq
        lowering.tail.clightStatements regionContinuation
  bodyPlacement :
    ResolvedLabelPlacement model function functionContinuation
      bodyContinuation lowering.identifier lowering.bodyStatements
  bodyRegion :
    CodeRegion model directContext clightContext function
      functionStringTable lowering.body.lowering.basicInitialState
      functionContinuation
      bodyContinuation declaration.value
      lowering.body.lowering.clightJoins
  childRegion :
    CodeRegion model directContext clightContext function
      functionStringTable initialState functionContinuation
      regionContinuation next clightTail

namespace CodeRegion

/-- Recover checked lowering of the exact recursive basic block. -/
theorem checkedBasic
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {entryLoweringState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable entryLoweringState functionContinuation
        regionContinuation code clightTail) :
    CheckedBasicBlockLowering directContext clightContext
      entryLoweringState code :=
  ⟨region.lowering⟩

/--
Every automatic variable visible at this recursive entry belongs to the
enclosing generated Clight function.
-/
theorem entryVariableMemberInFunction
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {entryLoweringState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable entryLoweringState functionContinuation
        regionContinuation code clightTail)
    {item : Clight.Ident × Clight.CType}
    (member : item ∈ entryLoweringState.variables) :
    item ∈ function.variables := by
  apply region.joinFinalVariableMember item
  apply
    ToClight.lowerStatements_preservesVariable clightContext
      region.joinLowering.surfaceStatements region.joinInitialState
      region.joinLowering.clightStatements region.joinLowering.finalState item
      region.joinLowering.lowering
  apply region.basicFinalVariableMember item
  exact
    ToClight.lowerStatements_preservesVariable clightContext
      region.lowering.surfaceStatements entryLoweringState
      region.lowering.clightStatements region.lowering.finalState item
      region.lowering.lowering member

/--
Every string registered at this recursive entry belongs to the final string
table published by the enclosing lowered function.
-/
theorem entryStringMemberInFunctionTable
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {entryLoweringState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable entryLoweringState functionContinuation
        regionContinuation code clightTail)
    {entry : String × Clight.Ident}
    (member : entry ∈ entryLoweringState.stringTable.entries) :
    entry ∈ functionStringTable.entries := by
  apply region.joinFinalStringEntryMember entry
  apply
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      clightContext region.joinLowering.surfaceStatements
      region.joinInitialState region.joinLowering.clightStatements
      region.joinLowering.finalState region.joinLowering.lowering).entries
        entry
  apply region.basicFinalStringEntryMember entry
  exact
    (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
      clightContext region.lowering.surfaceStatements entryLoweringState
      region.lowering.clightStatements region.lowering.finalState
      region.lowering.lowering).entries entry member

/--
Restrict a generated-code region to the recursive suffix following one exact
emitted prefix. The label-free condition ensures that a lookup in the child
suffix is not shadowed by the already executed prefix.
-/
theorem afterPrefix
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState middleState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation code clightTail)
    {surfacePrefix childSurface : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok (surfacePrefix ++ childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next =
        .ok childSurface)
    (childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements)
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialState =
        .ok (clightPrefix, middleState))
    (prefixLabelsEmpty :
      Clight.StatementList.declaredLabels clightPrefix = []) :
    Nonempty
      (CodeRegion model directContext clightContext function
        functionStringTable middleState functionContinuation
        regionContinuation next clightTail) := by
  have surfaceShape :
      region.lowering.surfaceStatements =
        surfacePrefix ++ childSurface :=
    Except.ok.inj
      (region.lowering.emission.symm.trans parentEmission)
  have parentLowering :
      (ToClight.lowerStatements clightContext
        (surfacePrefix ++ childSurface)).run initialState =
          .ok
            (region.lowering.clightStatements,
              region.lowering.finalState) := by
    simpa only [surfaceShape] using region.lowering.lowering
  obtain
      ⟨actualPrefix, actualMiddle, childClight,
        actualPrefixLowering, childLowering, clightShape⟩ :=
    ToClight.lowerStatements_append_success parentLowering
  have prefixOutputShape :
      (clightPrefix, middleState) =
        (actualPrefix, actualMiddle) :=
    Except.ok.inj
      (prefixLowering.symm.trans actualPrefixLowering)
  have clightPrefixShape :
      clightPrefix = actualPrefix :=
    congrArg Prod.fst prefixOutputShape
  have middleShape :
      middleState = actualMiddle :=
    congrArg Prod.snd prefixOutputShape
  subst actualPrefix
  subst actualMiddle
  have parentOccurrence :
      StatementRegion model function functionContinuation
        regionContinuation
        (Clight.Statement.sourceSeq
          (clightPrefix ++ (childClight ++ clightTail))) := by
    simpa only [clightShape, List.append_assoc] using region.occurrence
  have prefixDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels clightPrefix)
        (Clight.StatementList.declaredLabels
          (childClight ++ clightTail)) := by
    intro label inPrefix _
    rw [prefixLabelsEmpty] at inPrefix
    simp only [List.not_mem_nil] at inPrefix
  exact ⟨{
    lowering := {
      surfaceStatements := childSurface
      clightStatements := childClight
      finalState := region.lowering.finalState
      emission := childEmission
      lowering := childLowering
    }
    occurrence :=
      parentOccurrence.sourceSeqSuffix prefixDisjoint
    functionLabelsNodup := region.functionLabelsNodup
    joinInitialState := region.joinInitialState
    basicFinalVariableMember := region.basicFinalVariableMember
    basicFinalStringEntryMember :=
      region.basicFinalStringEntryMember
    joinLowering :=
      region.joinLowering.retarget childJoinEmission
    joinOccurrence := by
      simpa only [JoinTailLoweringCertificate.retarget] using
        region.joinOccurrence
    codeLabelsNodup := by
      have parentSplitLabelsNodup :
          (Clight.StatementList.declaredLabels clightPrefix ++
            (Clight.StatementList.declaredLabels childClight ++
              Clight.StatementList.declaredLabels
                region.joinLowering.clightStatements)).Nodup := by
        simpa only [clightShape,
          Clight.StatementList.declaredLabels_append,
          List.append_assoc] using region.codeLabelsNodup
      simpa only [JoinTailLoweringCertificate.retarget,
        Clight.StatementList.declaredLabels_append] using
        (List.nodup_append.mp parentSplitLabelsNodup).2.1
    joinLabelsNodup := by
      simpa only [JoinTailLoweringCertificate.retarget] using
        region.joinLabelsNodup
    joinFinalVariableMember := by
      simpa only [JoinTailLoweringCertificate.retarget] using
        region.joinFinalVariableMember
    joinFinalStringEntryMember := by
      simpa only [JoinTailLoweringCertificate.retarget] using
        region.joinFinalStringEntryMember
  }⟩

/--
Every string registered by an exact emitted prefix belongs to the final string
table published by the enclosing lowered function.
-/
theorem stringMemberAfterPrefixInFunctionTable
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState middleState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation code clightTail)
    {surfacePrefix childSurface : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok (surfacePrefix ++ childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next =
        .ok childSurface)
    (childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements)
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialState =
        .ok (clightPrefix, middleState))
    (prefixLabelsEmpty :
      Clight.StatementList.declaredLabels clightPrefix = [])
    {entry : String × Clight.Ident}
    (member : entry ∈ middleState.stringTable.entries) :
    entry ∈ functionStringTable.entries := by
  rcases
      region.afterPrefix parentEmission childEmission childJoinEmission
        prefixLowering prefixLabelsEmpty with
    ⟨childRegion⟩
  exact childRegion.entryStringMemberInFunctionTable member

/--
Restrict a generated-code region after one exact label-free emitted statement.
-/
theorem afterStatement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState finalState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation code clightTail)
    {surfaceStatement : Surface.Statement}
    {childSurface : List Surface.Statement}
    {clightStatement : Clight.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok (surfaceStatement :: childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next =
        .ok childSurface)
    (childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements)
    (statementLowering :
      (ToClight.lowerStatement clightContext surfaceStatement).run
          initialState =
        .ok (clightStatement, finalState))
    (statementLabelsEmpty :
      clightStatement.declaredLabels = []) :
    Nonempty
      (CodeRegion model directContext clightContext function
        functionStringTable finalState functionContinuation
        regionContinuation next clightTail) :=
  region.afterPrefix
    (surfacePrefix := [surfaceStatement])
    (childSurface := childSurface)
    (clightPrefix := [clightStatement])
    (by simpa only [List.singleton_append] using parentEmission)
    childEmission
    childJoinEmission
    (SemanticBridge.lowerStatements_singleton statementLowering)
    (by
      simp only [Clight.StatementList.declaredLabels,
        statementLabelsEmpty, List.append_nil])

/--
Restrict a generated-code region after one emitted void call whose function
and arguments lower without setup statements.
-/
theorem afterVoidCall
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState functionState finalState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {code next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation code clightTail)
    {surfaceFunction : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {clightFunction : Clight.Expr}
    {clightArguments : List Clight.Expr}
    {childSurface : List Surface.Statement}
    (parentEmission :
      Direct.emitBasicBlock directContext code =
        .ok
          (.expression
              (.call surfaceFunction surfaceArguments .void) ::
            childSurface))
    (childEmission :
      Direct.emitBasicBlock directContext next =
        .ok childSurface)
    (childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements)
    (functionLowering :
      (ToClight.lowerExpr clightContext surfaceFunction).run initialState =
        .ok
          ({ setup := [], value := clightFunction },
            functionState))
    (argumentsLowering :
      (ToClight.lowerExprList clightContext surfaceArguments).run
          functionState =
        .ok (([], clightArguments), finalState)) :
    Nonempty
      (CodeRegion model directContext clightContext function
        functionStringTable finalState functionContinuation
        regionContinuation next clightTail) :=
  region.afterStatement parentEmission childEmission childJoinEmission
    (SemanticBridge.lower_void_call clightContext initialState functionState
      finalState surfaceFunction surfaceArguments clightFunction
      clightArguments functionLowering argumentsLowering)
    (by rfl)

/--
Resolve one lexical join declaration and locate both recursive generated-code
regions. The declared body receives the exact continuation for the remaining
sibling joins, while the child code retains the enclosing execution tail.
-/
theorem joinPointDecomposition
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation (.jp declaration next) clightTail) :
    Nonempty
      (JoinPointRegionDecomposition model directContext
        clightContext function functionStringTable initialState
        functionContinuation regionContinuation declaration next
        clightTail region) := by
  rcases region.joinLowering.joinPoint with ⟨decomposition⟩
  let head :=
    Clight.Statement.label decomposition.identifier
      (Clight.Statement.sourceSeq decomposition.bodyStatements)
  let bodyContinuation :=
    ClightSemantics.Continuation.afterSourceSeq
      decomposition.tail.clightStatements regionContinuation
  have combinedLabelsNodup :
      (head.declaredLabels ++
        Clight.StatementList.declaredLabels
          decomposition.tail.clightStatements).Nodup := by
    simpa only [decomposition.clightShape,
      Clight.StatementList.declaredLabels] using
        region.joinLabelsNodup
  have headTailDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels [head])
        (Clight.StatementList.declaredLabels
          decomposition.tail.clightStatements) := by
    simpa only [Clight.StatementList.declaredLabels,
      List.append_nil] using
      LabelInventoriesDisjoint.of_nodup_append
          combinedLabelsNodup
  have headLabelsNodup :
      head.declaredLabels.Nodup :=
    (List.nodup_append.mp combinedLabelsNodup).1
  have labelBodyLabelsNodup :
      (decomposition.identifier ::
        Clight.StatementList.declaredLabels
          decomposition.bodyStatements).Nodup := by
    simpa only [head, Clight.Statement.declaredLabels,
      Clight.Statement.declaredLabels_sourceSeq] using
        headLabelsNodup
  have labelAbsentFromBody :
      (Clight.Statement.sourceSeq
        decomposition.bodyStatements).LabelAbsent
          decomposition.identifier := by
    rw [Clight.Statement.labelAbsent_iff_not_mem_declaredLabels,
      Clight.Statement.declaredLabels_sourceSeq]
    exact (List.nodup_cons.mp labelBodyLabelsNodup).1
  have bodyLabelsNodup :
      (Clight.StatementList.declaredLabels
        decomposition.bodyStatements).Nodup :=
    (List.nodup_cons.mp labelBodyLabelsNodup).2
  have parentJoinOccurrence :
      StatementRegion model function functionContinuation
        regionContinuation
        (Clight.Statement.sourceSeq
          ([head] ++ decomposition.tail.clightStatements)) := by
    simpa only [head, List.singleton_append,
      decomposition.clightShape] using
      region.joinOccurrence
  have headOccurrence :
      StatementRegion model function functionContinuation bodyContinuation
        head := by
    exact
      parentJoinOccurrence.nest
        (StatementSubregion.sourceSeqStatement
          [] decomposition.tail.clightStatements head
          regionContinuation
          (by
            intro label labelInEmpty
            simp only [Clight.StatementList.declaredLabels,
              List.not_mem_nil] at labelInEmpty))
  have bodyPlacement :
      ResolvedLabelPlacement model function functionContinuation
        bodyContinuation decomposition.identifier
        decomposition.bodyStatements :=
    headOccurrence.toResolvedLabelPlacement (by
      simp only [head, ClightSemantics.findLabel, ite_eq_left])
  have bodyOccurrence :
      StatementRegion model function functionContinuation bodyContinuation
        (Clight.Statement.sourceSeq decomposition.bodyStatements) := by
    exact
      headOccurrence.nest
        (by
          simpa only [head] using
            StatementSubregion.labelBody decomposition.identifier
              (Clight.Statement.sourceSeq decomposition.bodyStatements)
              bodyContinuation labelAbsentFromBody)
  have bodyCodeOccurrence :
      StatementRegion model function functionContinuation bodyContinuation
        (Clight.Statement.sourceSeq
          (decomposition.body.lowering.clightBasic ++
            decomposition.body.lowering.clightJoins)) := by
    rw [decomposition.body.bodies_eq,
      Clight.Statement.sourceSeq_singleton,
      decomposition.body.lowering.clightBodyShape] at bodyOccurrence
    exact bodyOccurrence
  have bodyCodeLabelsNodup :
      (Clight.StatementList.declaredLabels
        (decomposition.body.lowering.clightBasic ++
          decomposition.body.lowering.clightJoins)).Nodup := by
    rw [decomposition.body.bodies_eq] at bodyLabelsNodup
    simp only [Clight.StatementList.declaredLabels,
      List.append_nil] at bodyLabelsNodup
    rw [decomposition.body.lowering.clightBodyShape,
      Clight.Statement.declaredLabels_sourceSeq] at bodyLabelsNodup
    exact bodyLabelsNodup
  have bodySplitLabelsNodup :
      (Clight.StatementList.declaredLabels
          decomposition.body.lowering.clightBasic ++
        Clight.StatementList.declaredLabels
          decomposition.body.lowering.clightJoins).Nodup := by
    rw [← Clight.StatementList.declaredLabels_append]
    exact bodyCodeLabelsNodup
  have bodyBasicJoinDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels
          decomposition.body.lowering.clightBasic)
        (Clight.StatementList.declaredLabels
          decomposition.body.lowering.clightJoins) :=
    LabelInventoriesDisjoint.of_nodup_append bodySplitLabelsNodup
  let bodyRegion :
      CodeRegion model directContext clightContext function
        functionStringTable decomposition.body.lowering.basicInitialState
        functionContinuation bodyContinuation declaration.value
        decomposition.body.lowering.clightJoins := {
    lowering := {
      surfaceStatements := decomposition.body.lowering.surfaceBasic
      clightStatements := decomposition.body.lowering.clightBasic
      finalState := decomposition.body.lowering.basicFinalState
      emission := decomposition.body.lowering.basicEmission
      lowering := decomposition.body.lowering.basicLowering
    }
    occurrence := bodyCodeOccurrence
    functionLabelsNodup := region.functionLabelsNodup
    joinInitialState := decomposition.body.lowering.basicFinalState
    basicFinalVariableMember := fun _ member => member
    basicFinalStringEntryMember := fun _ member => member
    joinLowering :=
      JoinTailLoweringCertificate.ofEmittedCode
        decomposition.body.lowering
    joinOccurrence :=
      bodyCodeOccurrence.sourceSeqSuffix bodyBasicJoinDisjoint
    codeLabelsNodup := bodyCodeLabelsNodup
    joinLabelsNodup :=
      (List.nodup_append.mp bodySplitLabelsNodup).2.1
    joinFinalVariableMember := by
      intro item member
      apply region.joinFinalVariableMember item
      rw [← decomposition.finalState_eq]
      apply
        ToClight.lowerStatements_preservesVariable clightContext
          decomposition.tail.surfaceStatements
          decomposition.bodyFinalState
          decomposition.tail.clightStatements
          decomposition.tail.finalState item
          decomposition.tail.lowering
      rw [decomposition.body.lowering.finalStateShape]
      exact member
    joinFinalStringEntryMember := by
      intro entry member
      apply region.joinFinalStringEntryMember entry
      rw [← decomposition.finalState_eq]
      apply
        (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
          clightContext decomposition.tail.surfaceStatements
          decomposition.bodyFinalState
          decomposition.tail.clightStatements
          decomposition.tail.finalState
          decomposition.tail.lowering).entries entry
      rw [decomposition.body.lowering.finalStateShape]
      exact member
  }
  let childRegion :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation next clightTail := {
    lowering := {
      surfaceStatements := region.lowering.surfaceStatements
      clightStatements := region.lowering.clightStatements
      finalState := region.lowering.finalState
      emission := by
        simpa only [Direct.emitBasicBlock] using region.lowering.emission
      lowering := region.lowering.lowering
    }
    occurrence := region.occurrence
    functionLabelsNodup := region.functionLabelsNodup
    joinInitialState := decomposition.bodyFinalState
    basicFinalVariableMember := by
      intro item member
      exact
        decomposition.body.lowering.variableMember_finalState
          (region.basicFinalVariableMember item member)
    basicFinalStringEntryMember := by
      intro entry member
      exact
        decomposition.body.lowering.stringEntryMember_finalState
          (region.basicFinalStringEntryMember entry member)
    joinLowering := decomposition.tail
    joinOccurrence :=
      parentJoinOccurrence.sourceSeqSuffix headTailDisjoint
    codeLabelsNodup := by
      have parentSplitLabelsNodup :
          (Clight.StatementList.declaredLabels
              region.lowering.clightStatements ++
            (head.declaredLabels ++
              Clight.StatementList.declaredLabels
                decomposition.tail.clightStatements)).Nodup := by
        simpa only [decomposition.clightShape,
          Clight.StatementList.declaredLabels,
          Clight.StatementList.declaredLabels_append,
          List.append_assoc] using
            region.codeLabelsNodup
      have basicLabelsNodup :
          (Clight.StatementList.declaredLabels
            region.lowering.clightStatements).Nodup :=
        (List.nodup_append.mp parentSplitLabelsNodup).1
      have tailLabelsNodup :
          (Clight.StatementList.declaredLabels
            decomposition.tail.clightStatements).Nodup :=
        (List.nodup_append.mp
          (List.nodup_append.mp parentSplitLabelsNodup).2.1).2.1
      have basicTailDisjoint :
          LabelInventoriesDisjoint
            (Clight.StatementList.declaredLabels
              region.lowering.clightStatements)
            (Clight.StatementList.declaredLabels
              decomposition.tail.clightStatements) := by
        intro label inBasic inTail
        exact
          (List.nodup_append.mp parentSplitLabelsNodup).2.2
            label inBasic label
            (by
              simp only [List.mem_append]
              exact Or.inr inTail)
            rfl
      rw [Clight.StatementList.declaredLabels_append]
      exact
        List.nodup_append.mpr
          ⟨basicLabelsNodup, tailLabelsNodup, by
            intro label inBasic other inTail equality
            subst other
            exact basicTailDisjoint label inBasic inTail⟩
    joinLabelsNodup :=
      (List.nodup_append.mp combinedLabelsNodup).2.1
    joinFinalVariableMember := by
      intro item member
      apply region.joinFinalVariableMember item
      rw [← decomposition.finalState_eq]
      exact member
    joinFinalStringEntryMember := by
      intro entry member
      apply region.joinFinalStringEntryMember entry
      rw [← decomposition.finalState_eq]
      exact member
  }
  exact ⟨{
    lowering := decomposition
    bodyContinuation := bodyContinuation
    bodyContinuation_eq := rfl
    bodyPlacement := bodyPlacement
    bodyRegion := bodyRegion
    childRegion := childRegion
  }⟩

/--
Cross one lexical join declaration while retaining the enclosing execution
tail. The child lexical join tail starts only after the declared body has
lowered.
-/
theorem joinPoint
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation (.jp declaration next) clightTail) :
    Nonempty
      (CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation next clightTail) := by
  rcases region.joinPointDecomposition with ⟨decomposition⟩
  exact ⟨decomposition.childRegion⟩

end CodeRegion

end CertiLean.EmitC.Simulation
