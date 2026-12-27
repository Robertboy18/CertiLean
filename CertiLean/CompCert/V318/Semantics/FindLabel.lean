/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Eval

/-!
# Invariants kept by label search

`FindLabelInvariant S L K` says that a statement predicate `S`, a predicate `L`
on switch alternatives and a continuation predicate `K` are closed under the
steps of `findLabel`: the compound statements pass `S` to their parts, and the
continuation frames that the search pushes keep `K`. Under it,
`FindLabelInvariant.found` and `FindLabelInvariant.foundInLabeled` show that
every statement and continuation found by `findLabel` and `findLabelInLabeled`
satisfy `S` and `K`, for every label, statement and continuation.

The selection of a `switch` returns a tail of its alternatives: `selectSwitch_of_tail`
shows that every predicate on alternatives that passes to tails holds of the selected
alternatives, and `sequenceOfLabeledStatements_of_cons` that the statement of a list of
alternatives satisfies every statement predicate that holds of `skip`, passes to
sequences and holds of each alternative.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.ClightSemantics

open CertiLean.CompCert.V318

/--
`S`, `L` and `K` are closed under the steps of label search: compound
statements and switch alternatives pass the predicates to their parts, and the
`sequence`, `loopBody`, `loopIncrement` and `switch` frames keep `K`.
-/
structure FindLabelInvariant {model : Model}
    (S : Clight.Statement → Prop) (L : Clight.LabeledStatements → Prop)
    (K : Continuation model → Prop) : Prop where
  sequence {first second : Clight.Statement} :
    S (.sequence first second) → S first ∧ S second
  ifThenElse {condition : Clight.Expr} {thenBranch elseBranch : Clight.Statement} :
    S (.ifThenElse condition thenBranch elseBranch) → S thenBranch ∧ S elseBranch
  loop {body increment : Clight.Statement} :
    S (.loop body increment) → S body ∧ S increment
  switch {scrutinee : Clight.Expr} {statements : Clight.LabeledStatements} :
    S (.switch scrutinee statements) → L statements
  label {candidate : Clight.Ident} {body : Clight.Statement} :
    S (.label candidate body) → S body
  cons {caseLabel : Option Int} {statement : Clight.Statement}
      {tail : Clight.LabeledStatements} :
    L (.cons caseLabel statement tail) → S statement ∧ L tail
  labeledSequence {statements : Clight.LabeledStatements} :
    L statements → S (sequenceOfLabeledStatements statements)
  sequenceFrame {next : Clight.Statement} {continuation : Continuation model} :
    S next → K continuation → K (.sequence next continuation)
  loopBodyFrame {body increment : Clight.Statement} {continuation : Continuation model} :
    S body → S increment → K continuation → K (.loopBody body increment continuation)
  loopIncrementFrame {body increment : Clight.Statement}
      {continuation : Continuation model} :
    S body → S increment → K continuation →
      K (.loopIncrement body increment continuation)
  switchFrame {continuation : Continuation model} :
    K continuation → K (.switch continuation)

namespace FindLabelInvariant

variable {model : Model} {S : Clight.Statement → Prop} {L : Clight.LabeledStatements → Prop}
  {K : Continuation model → Prop}

mutual

/-- The statement and continuation found by `findLabel` satisfy `S` and `K`. -/
theorem found (invariant : FindLabelInvariant S L K) (label : Clight.Ident) :
    ∀ {statement : Clight.Statement} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      S statement → K continuation →
        findLabel label statement continuation = some (statement', continuation') →
          S statement' ∧ K continuation'
  | .sequence first second, continuation, _, _, h, hk, hf => by
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact invariant.found label (invariant.sequence h).1
        (invariant.sequenceFrame (invariant.sequence h).2 hk) heq
    · exact invariant.found label (invariant.sequence h).2 hk hf
  | .ifThenElse _ thenBranch elseBranch, continuation, _, _, h, hk, hf => by
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact invariant.found label (invariant.ifThenElse h).1 hk heq
    · exact invariant.found label (invariant.ifThenElse h).2 hk hf
  | .loop body increment, continuation, _, _, h, hk, hf => by
    simp only [findLabel] at hf
    split at hf
    · next heq =>
      cases hf
      exact invariant.found label (invariant.loop h).1
        (invariant.loopBodyFrame (invariant.loop h).1 (invariant.loop h).2 hk) heq
    · exact invariant.found label (invariant.loop h).2
        (invariant.loopIncrementFrame (invariant.loop h).1 (invariant.loop h).2 hk) hf
  | .switch _ statements, continuation, _, _, h, hk, hf => by
    simp only [findLabel] at hf
    exact invariant.foundInLabeled label (invariant.switch h) (invariant.switchFrame hk) hf
  | .label candidate body, continuation, _, _, h, hk, hf => by
    simp only [findLabel] at hf
    split at hf
    · cases hf
      exact ⟨invariant.label h, hk⟩
    · exact invariant.found label (invariant.label h) hk hf
  | .skip, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .assign .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .setTemp .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .call .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .builtin .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .break, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .continue, _, _, _, _, _, hf => by simp [findLabel] at hf
  | .return .., _, _, _, _, _, hf => by simp [findLabel] at hf
  | .goto .., _, _, _, _, _, hf => by simp [findLabel] at hf

/-- The statement and continuation found by `findLabelInLabeled` satisfy `S` and `K`. -/
theorem foundInLabeled (invariant : FindLabelInvariant S L K) (label : Clight.Ident) :
    ∀ {statements : Clight.LabeledStatements} {continuation : Continuation model}
      {statement' : Clight.Statement} {continuation' : Continuation model},
      L statements → K continuation →
        findLabelInLabeled label statements continuation = some (statement', continuation') →
          S statement' ∧ K continuation'
  | .nil, _, _, _, _, _, hf => by simp [findLabelInLabeled] at hf
  | .cons _ statement tail, continuation, _, _, h, hk, hf => by
    simp only [findLabelInLabeled] at hf
    split at hf
    · next heq =>
      cases hf
      exact invariant.found label (invariant.cons h).1
        (invariant.sequenceFrame (invariant.labeledSequence (invariant.cons h).2) hk) heq
    · exact invariant.foundInLabeled label (invariant.cons h).2 hk hf

end

end FindLabelInvariant

section Alternatives

variable {S : Clight.Statement → Prop} {L : Clight.LabeledStatements → Prop}

/-- The statement of a list of alternatives satisfies `S` when `S` holds of `skip`, passes to
sequences, and `L` gives `S` of each alternative and `L` of the tail. -/
theorem sequenceOfLabeledStatements_of_cons (skip : S .skip)
    (sequence : ∀ {first second : Clight.Statement}, S first → S second →
      S (.sequence first second))
    (cons : ∀ {caseLabel : Option Int} {statement : Clight.Statement}
      {tail : Clight.LabeledStatements},
      L (.cons caseLabel statement tail) → S statement ∧ L tail) :
    ∀ {statements : Clight.LabeledStatements}, L statements →
      S (sequenceOfLabeledStatements statements)
  | .nil, _ => skip
  | .cons _ _ _, h =>
    sequence (cons h).1 (sequenceOfLabeledStatements_of_cons skip sequence cons (cons h).2)

/-- The alternatives that `selectSwitchCase` selects satisfy every predicate `L` that passes from
a list of alternatives to its tail and holds of the whole list. -/
theorem selectSwitchCase_of_tail
    (tail : ∀ {caseLabel : Option Int} {statement : Clight.Statement}
      {rest : Clight.LabeledStatements}, L (.cons caseLabel statement rest) → L rest)
    {value : Int} :
    ∀ {statements selected : Clight.LabeledStatements}, L statements →
      selectSwitchCase value statements = some selected → L selected
  | .nil, _, _, found => by cases found
  | .cons none _ _, _, h, found => selectSwitchCase_of_tail tail (tail h) found
  | .cons (some _) _ _, _, h, found => by
    simp only [selectSwitchCase] at found
    split at found
    · cases found
      exact h
    · exact selectSwitchCase_of_tail tail (tail h) found

/-- The alternatives that `selectSwitchDefault` selects satisfy every predicate `L` that passes
from a list of alternatives to its tail and holds of the whole list. -/
theorem selectSwitchDefault_of_tail
    (tail : ∀ {caseLabel : Option Int} {statement : Clight.Statement}
      {rest : Clight.LabeledStatements}, L (.cons caseLabel statement rest) → L rest) :
    ∀ {statements : Clight.LabeledStatements}, L statements → L (selectSwitchDefault statements)
  | .nil, h => h
  | .cons none _ _, h => h
  | .cons (some _) _ rest, h => selectSwitchDefault_of_tail tail (statements := rest) (tail h)

/-- The alternatives that `selectSwitch` selects satisfy every predicate `L` that passes from a
list of alternatives to its tail and holds of the whole list. -/
theorem selectSwitch_of_tail
    (tail : ∀ {caseLabel : Option Int} {statement : Clight.Statement}
      {rest : Clight.LabeledStatements}, L (.cons caseLabel statement rest) → L rest)
    {value : Int} {statements : Clight.LabeledStatements} (h : L statements) :
    L (selectSwitch value statements) := by
  unfold selectSwitch
  split
  · next found => exact selectSwitchCase_of_tail tail h found
  · exact selectSwitchDefault_of_tail tail h

end Alternatives

end CertiLean.CompCert.V318.ClightSemantics
