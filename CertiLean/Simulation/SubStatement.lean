/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Region

/-!
# Statements nested in a Clight statement

CompCert's `find_label` (`ClightSemantics.findLabel`) searches a statement in source order. When
the labels of a statement are distinct, no label found inside a nested statement can be shadowed
by an earlier one, so every nested statement is a lookup subregion of the whole statement.

* `SwitchArm arm statements`: `arm` is the statement of one case of `statements`;
* `SubStatement inner outer`: `inner` is `outer` or a statement nested in it;
* `SubStatement.trans`: nesting is transitive;
* `SubStatement.sourceSeq`: a statement other than `skip` nested in a member of a statement list
  is nested in the source sequence of the list;
* `SubStatement.subregion`: if the labels of `outer` are distinct, every statement nested in
  `outer` is a lookup subregion of it (`StatementSubregion`), for every continuation of `outer`;
* `SubStatement.labelLookup`: `findLabel` finds a nested label of such a statement at the
  label's body;
* `SubStatement.resolvedLabelPlacement`: a label nested in a function body whose labels are
  distinct is a `ResolvedLabelPlacement` of its body.
* `SubStatement.nodup`: a statement nested in a statement whose labels are distinct has distinct
  labels;
* `SubStatement.labelRegion`: the body of such a nested label is a `StatementRegion` of the
  function at the body continuation of every resolved placement of the label.

All results hold for every Clight statement.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- `SwitchArm arm statements`: `arm` is the statement of one case of `statements`. -/
def SwitchArm (arm : Clight.Statement) : Clight.LabeledStatements → Prop
  | .nil => False
  | .cons _ statement tail => statement = arm ∨ SwitchArm arm tail

/--
`SubStatement inner outer`: `inner` is `outer` or a statement nested in it: in a sequence, in a
branch of a conditional, in the body or the increment of a loop, in a case of a switch or in the
body of a label.
-/
inductive SubStatement (inner : Clight.Statement) : Clight.Statement → Prop where
  | refl : SubStatement inner inner
  | sequenceFirst {first second : Clight.Statement} :
      SubStatement inner first → SubStatement inner (.sequence first second)
  | sequenceSecond {first second : Clight.Statement} :
      SubStatement inner second → SubStatement inner (.sequence first second)
  | thenBranch {condition : Clight.Expr} {thenBranch elseBranch : Clight.Statement} :
      SubStatement inner thenBranch →
        SubStatement inner (.ifThenElse condition thenBranch elseBranch)
  | elseBranch {condition : Clight.Expr} {thenBranch elseBranch : Clight.Statement} :
      SubStatement inner elseBranch →
        SubStatement inner (.ifThenElse condition thenBranch elseBranch)
  | loopBody {body increment : Clight.Statement} :
      SubStatement inner body → SubStatement inner (.loop body increment)
  | loopIncrement {body increment : Clight.Statement} :
      SubStatement inner increment → SubStatement inner (.loop body increment)
  | switchArm {discriminant : Clight.Expr} {statements : Clight.LabeledStatements}
      {arm : Clight.Statement} :
      SwitchArm arm statements → SubStatement inner arm →
        SubStatement inner (.switch discriminant statements)
  | labelBody {candidate : Clight.Ident} {body : Clight.Statement} :
      SubStatement inner body → SubStatement inner (.label candidate body)

/--
A case of switch cases whose labels are distinct has distinct labels, and it is a lookup
subregion of the cases: under the continuation of the cases after it, every label found in the
case is found in the cases at the same body and continuation.
-/
theorem SwitchArm.subregion {model : ClightSemantics.Model} {arm : Clight.Statement} :
    ∀ {statements : Clight.LabeledStatements}, SwitchArm arm statements →
      statements.declaredLabels.Nodup → ∀ (continuation : ClightSemantics.Continuation model),
        arm.declaredLabels.Nodup ∧ ∃ armContinuation,
          ∀ {label : Clight.Ident} {body : Clight.Statement}
            {bodyContinuation : ClightSemantics.Continuation model},
            ClightSemantics.findLabel label arm armContinuation = some (body, bodyContinuation) →
              ClightSemantics.findLabelInLabeled label statements continuation =
                some (body, bodyContinuation)
  | .nil, member, _, _ => member.elim
  | .cons _ statement tail, member, nodup, continuation => by
      simp only [Clight.LabeledStatements.declaredLabels] at nodup
      rcases member with rfl | member
      · refine ⟨(List.nodup_append.mp nodup).1,
          .sequence (ClightSemantics.sequenceOfLabeledStatements tail) continuation, ?_⟩
        intro label body bodyContinuation lookup
        simp only [ClightSemantics.findLabelInLabeled]
        rw [lookup]
      · obtain ⟨armNodup, armContinuation, lift⟩ :=
          SwitchArm.subregion member (List.nodup_append.mp nodup).2.1 continuation
        exact ⟨armNodup, armContinuation,
          fun lookup => findLabelInLabeled_cons_of_tail nodup (lift lookup)⟩

/-- A case of switch cases whose labels are distinct has distinct labels. -/
theorem SwitchArm.nodup {arm : Clight.Statement} :
    ∀ {statements : Clight.LabeledStatements}, SwitchArm arm statements →
      statements.declaredLabels.Nodup → arm.declaredLabels.Nodup
  | .nil, member, _ => member.elim
  | .cons _ statement tail, member, nodup => by
      simp only [Clight.LabeledStatements.declaredLabels] at nodup
      rcases member with rfl | member
      · exact (List.nodup_append.mp nodup).1
      · exact SwitchArm.nodup member (List.nodup_append.mp nodup).2.1

namespace SubStatement

/-- Only `skip` is nested in `skip`. -/
theorem eq_skip {inner : Clight.Statement} (nested : SubStatement inner .skip) : inner = .skip := by
  cases nested
  rfl

/-- Nesting is transitive. -/
theorem trans {inner middle outer : Clight.Statement} (inside : SubStatement inner middle)
    (outside : SubStatement middle outer) : SubStatement inner outer := by
  induction outside with
  | refl => exact inside
  | sequenceFirst _ ih => exact .sequenceFirst ih
  | sequenceSecond _ ih => exact .sequenceSecond ih
  | thenBranch _ ih => exact .thenBranch ih
  | elseBranch _ ih => exact .elseBranch ih
  | loopBody _ ih => exact .loopBody ih
  | loopIncrement _ ih => exact .loopIncrement ih
  | switchArm member _ ih => exact .switchArm member ih
  | labelBody _ ih => exact .labelBody ih

/-- A statement other than `skip` nested in the left statement of a source sequence is nested in
the sequence. -/
theorem sourceSequenceLeft {inner left : Clight.Statement} (right : Clight.Statement)
    (nested : SubStatement inner left) (nonSkip : inner ≠ .skip) :
    SubStatement inner (Clight.Statement.sourceSequence left right) := by
  cases left <;> cases right <;> (try simp only [Clight.Statement.sourceSequence]) <;>
    first | exact nested.sequenceFirst | exact nested | exact absurd nested.eq_skip nonSkip

/-- A statement other than `skip` nested in the right statement of a source sequence is nested
in the sequence. -/
theorem sourceSequenceRight {inner right : Clight.Statement} (left : Clight.Statement)
    (nested : SubStatement inner right) (nonSkip : inner ≠ .skip) :
    SubStatement inner (Clight.Statement.sourceSequence left right) := by
  cases left <;> cases right <;> (try simp only [Clight.Statement.sourceSequence]) <;>
    first | exact nested.sequenceSecond | exact nested | exact absurd nested.eq_skip nonSkip

/-- A statement other than `skip` nested in a member of a statement list is nested in the source
sequence of the list (`Clight.Statement.sourceSeq`, which drops `skip` statements). -/
theorem sourceSeq {inner statement : Clight.Statement} {statements : List Clight.Statement}
    (nested : SubStatement inner statement) (member : statement ∈ statements)
    (nonSkip : inner ≠ .skip) : SubStatement inner (Clight.Statement.sourceSeq statements) := by
  induction statements with
  | nil => cases member
  | cons head tail ih =>
      rw [Clight.Statement.sourceSeq]
      rcases List.mem_cons.mp member with rfl | member
      · exact sourceSequenceLeft _ nested nonSkip
      · exact sourceSequenceRight head (ih member) nonSkip

/--
**A nested statement is a lookup subregion.** If the labels of `outer` are distinct, every
statement `inner` nested in `outer` is a lookup subregion of it: for every continuation of
`outer` there is a continuation of `inner` under which every label found in `inner` is found in
`outer`, at the same body and continuation.
-/
theorem subregion {model : ClightSemantics.Model} {inner outer : Clight.Statement}
    (nested : SubStatement inner outer) (nodup : outer.declaredLabels.Nodup)
    (continuation : ClightSemantics.Continuation model) :
    ∃ innerContinuation,
      StatementSubregion model outer inner continuation innerContinuation := by
  revert nodup continuation
  induction nested with
  | refl =>
      intro _ continuation
      exact ⟨continuation, .refl _ _⟩
  | @sequenceFirst first second _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ :=
        ih (List.nodup_append.mp nodup).1 (.sequence second continuation)
      refine ⟨innerContinuation, StatementSubregion.trans ⟨?_⟩ region⟩
      intro label body bodyContinuation lookup
      simp only [ClightSemantics.findLabel]
      rw [lookup]
  | @sequenceSecond first second _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ := ih (List.nodup_append.mp nodup).2.1 continuation
      exact ⟨innerContinuation,
        (StatementSubregion.sequenceSecond first second continuation
          (LabelInventoriesDisjoint.of_nodup_append nodup)).trans region⟩
  | @thenBranch condition thenBranch elseBranch _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ := ih (List.nodup_append.mp nodup).1 continuation
      exact ⟨innerContinuation,
        (StatementSubregion.ifThenBranch condition thenBranch elseBranch continuation).trans
          region⟩
  | @elseBranch condition thenBranch elseBranch _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ := ih (List.nodup_append.mp nodup).2.1 continuation
      exact ⟨innerContinuation,
        (StatementSubregion.ifElseBranch condition thenBranch elseBranch continuation
          (LabelInventoriesDisjoint.of_nodup_append nodup)).trans region⟩
  | @loopBody body increment _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ :=
        ih (List.nodup_append.mp nodup).1 (.loopBody body increment continuation)
      refine ⟨innerContinuation, StatementSubregion.trans ⟨?_⟩ region⟩
      intro label target bodyContinuation lookup
      simp only [ClightSemantics.findLabel]
      rw [lookup]
  | @loopIncrement body increment _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨innerContinuation, region⟩ :=
        ih (List.nodup_append.mp nodup).2.1 (.loopIncrement body increment continuation)
      refine ⟨innerContinuation, StatementSubregion.trans ⟨?_⟩ region⟩
      intro label target bodyContinuation lookup
      have notInBody : label ∉ body.declaredLabels := fun inBody =>
        LabelInventoriesDisjoint.of_nodup_append nodup label inBody
          (label_mem_declaredLabels_of_findLabel lookup)
      simp only [ClightSemantics.findLabel]
      rw [LabelReadiness.findLabel_eq_none_of_absent label body
        ((Clight.Statement.labelAbsent_iff_not_mem_declaredLabels label body).2 notInBody)]
      exact lookup
  | @switchArm discriminant statements arm member _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      obtain ⟨armNodup, armContinuation, lift⟩ := member.subregion nodup (.switch continuation)
      obtain ⟨innerContinuation, region⟩ := ih armNodup armContinuation
      refine ⟨innerContinuation, StatementSubregion.trans ⟨?_⟩ region⟩
      intro label body bodyContinuation lookup
      simp only [ClightSemantics.findLabel]
      exact lift lookup
  | @labelBody candidate body _ ih =>
      intro nodup continuation
      simp only [Clight.Statement.declaredLabels] at nodup
      have distinct := List.nodup_cons.mp nodup
      obtain ⟨innerContinuation, region⟩ := ih distinct.2 continuation
      exact ⟨innerContinuation,
        (StatementSubregion.labelBody candidate body continuation
          ((Clight.Statement.labelAbsent_iff_not_mem_declaredLabels candidate body).2
            distinct.1)).trans region⟩

/--
**A nested label is found.** If the labels of `outer` are distinct and `.label label body` is
nested in `outer`, `findLabel` finds `label` in `outer` at `body`, for every continuation.
-/
theorem labelLookup {model : ClightSemantics.Model} {label : Clight.Ident}
    {body outer : Clight.Statement} (nested : SubStatement (.label label body) outer)
    (nodup : outer.declaredLabels.Nodup) (continuation : ClightSemantics.Continuation model) :
    ∃ bodyContinuation,
      ClightSemantics.findLabel label outer continuation = some (body, bodyContinuation) := by
  obtain ⟨labelContinuation, region⟩ := nested.subregion nodup continuation
  exact ⟨labelContinuation, region.lift (by simp [ClightSemantics.findLabel])⟩

/--
**A nested label of a function body is a resolved placement.** If the labels of the body of
`function` are distinct and `.label label (sourceSeq bodyStatements)` is nested in it, the label
is a `ResolvedLabelPlacement` of `bodyStatements` under every continuation.
-/
theorem resolvedLabelPlacement {model : ClightSemantics.Model} {function : Clight.Function}
    {label : Clight.Ident} {bodyStatements : List Clight.Statement}
    (nested : SubStatement (.label label (Clight.Statement.sourceSeq bodyStatements))
      function.body)
    (nodup : function.body.declaredLabels.Nodup)
    (continuation : ClightSemantics.Continuation model) :
    ∃ bodyContinuation,
      ResolvedLabelPlacement model function continuation bodyContinuation label bodyStatements := by
  obtain ⟨bodyContinuation, lookup⟩ := nested.labelLookup nodup continuation.callContinuation
  exact ⟨bodyContinuation, ⟨lookup⟩⟩

/-- A statement nested in a statement whose labels are distinct has distinct labels. -/
theorem nodup {inner outer : Clight.Statement} (nested : SubStatement inner outer)
    (nodup : outer.declaredLabels.Nodup) : inner.declaredLabels.Nodup := by
  induction nested with
  | refl => exact nodup
  | sequenceFirst _ ih | thenBranch _ ih | loopBody _ ih =>
      simp only [Clight.Statement.declaredLabels] at nodup
      exact ih (List.nodup_append.mp nodup).1
  | sequenceSecond _ ih | elseBranch _ ih | loopIncrement _ ih =>
      simp only [Clight.Statement.declaredLabels] at nodup
      exact ih (List.nodup_append.mp nodup).2.1
  | switchArm member _ ih =>
      simp only [Clight.Statement.declaredLabels] at nodup
      exact ih (member.nodup nodup)
  | labelBody _ ih =>
      simp only [Clight.Statement.declaredLabels] at nodup
      exact ih (List.nodup_cons.mp nodup).2

/--
**The body of a resolved nested label is a region.** If the labels of the body of `function` are
distinct and `.label label (sourceSeq bodyStatements)` is nested in it, then for every resolved
placement of the label the body is a `StatementRegion` of the function at the placement's body
continuation, and the labels of `bodyStatements` are distinct.
-/
theorem labelRegion {model : ClightSemantics.Model} {function : Clight.Function}
    {label : Clight.Ident} {bodyStatements : List Clight.Statement}
    {continuation bodyContinuation : ClightSemantics.Continuation model}
    (nested : SubStatement (.label label (Clight.Statement.sourceSeq bodyStatements))
      function.body)
    (nodup : function.body.declaredLabels.Nodup)
    (placement :
      ResolvedLabelPlacement model function continuation bodyContinuation label bodyStatements) :
    StatementRegion model function continuation bodyContinuation
        (Clight.Statement.sourceSeq bodyStatements) ∧
      (Clight.StatementList.declaredLabels bodyStatements).Nodup := by
  obtain ⟨labelContinuation, region⟩ := nested.subregion nodup continuation.callContinuation
  have labels := nested.nodup nodup
  simp only [Clight.Statement.declaredLabels] at labels
  have distinct := List.nodup_cons.mp labels
  have lookup := region.lift (label := label) (body := Clight.Statement.sourceSeq bodyStatements)
    (bodyContinuation := labelContinuation) (by simp [ClightSemantics.findLabel])
  rw [placement.lookup] at lookup
  cases lookup
  refine ⟨⟨region.trans (StatementSubregion.labelBody label _ _
    ((Clight.Statement.labelAbsent_iff_not_mem_declaredLabels label _).2 distinct.1))⟩, ?_⟩
  rw [← Clight.Statement.declaredLabels_sourceSeq]
  exact distinct.2

end SubStatement

end CertiLean.EmitC.Simulation
