/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Surface

/-! # Short-circuit search for direct calls in typed C -/

namespace CertiLean.EmitC.Surface

/-- A global function designator, including redundant parentheses. -/
def Expr.directCallee? : Expr → Option String
  | .global name _ => some name
  | .parenthesized value => value.directCallee?
  | .local .. | .integer .. | .string .. | .call .. | .cast .. | .addressOf .. | .unary ..
  | .binary .. | .binaryCompact .. | .sizeOf .. | .subscript .. => none

section

variable (selected : String → Bool)

mutual

def Expr.callsAny : Expr → Bool
  | .call function arguments _ =>
      function.directCallee?.any selected || function.callsAny || Expr.listCallsAny arguments
  | .cast _ value | .addressOf value _ | .unary _ value _ | .parenthesized value => value.callsAny
  | .binary _ left right _ | .binaryCompact _ left right _ | .subscript left right _ =>
      left.callsAny || right.callsAny
  | .local .. | .global .. | .integer .. | .string .. | .sizeOf .. => false
  termination_by structural value => value

private def Expr.listCallsAny : List Expr → Bool
  | [] => false
  | value :: rest => value.callsAny || listCallsAny rest
  termination_by structural values => values

end

mutual

def Initializer.callsAny : Initializer → Bool
  | .expression value => value.callsAny selected
  | .list values | .listWith _ values => Initializer.listCallsAny values
  | .designated _ value => value.callsAny
  termination_by structural value => value

private def Initializer.listCallsAny : List Initializer → Bool
  | [] => false
  | value :: rest => value.callsAny || listCallsAny rest
  termination_by structural values => values

end

mutual

def Statement.callsAny : Statement → Bool
  | .skip | .goto _ | .return none | .declare _ _ _ none => false
  | .expression value | .return (some value) => value.callsAny selected
  | .assign left right => left.callsAny selected || right.callsAny selected
  | .declare _ _ _ (some initializer) => initializer.callsAny selected
  | .block body | .codeBlock body | .sequence body | .label _ body => Statement.listCallsAny body
  | .ifThenElse _ condition first second =>
      condition.callsAny selected || first.callsAny || second.callsAny
  | .switch discriminant arms =>
      discriminant.callsAny selected || Statement.armsCallAny arms
  | .whileLoop condition body => condition.callsAny selected || body.callsAny
  termination_by structural statement => statement

private def Statement.listCallsAny : List Statement → Bool
  | [] => false
  | statement :: rest => statement.callsAny || listCallsAny rest
  termination_by structural body => body

private def Statement.armsCallAny : List (Option Nat × List Statement) → Bool
  | [] => false
  | (_, body) :: rest => Statement.listCallsAny body || armsCallAny rest
  termination_by structural arms => arms

end

mutual

def ExternalItem.callsAny : ExternalItem → Bool
  | .include _ | .pragma _ | .functionDeclaration _ => false
  | .conditional _ first second => ExternalItem.listCallsAny first || ExternalItem.listCallsAny second
  | .functionDefinition definition => definition.body.any (Statement.callsAny selected)
  | .globalDefinition definition => definition.initializer.any (Initializer.callsAny selected)
  termination_by structural item => item

private def ExternalItem.listCallsAny : List ExternalItem → Bool
  | [] => false
  | item :: rest => item.callsAny || listCallsAny rest
  termination_by structural items => items

end

end

theorem Expr.callsAny_call (selected : String → Bool) (function : Expr) (arguments : List Expr) (result : CType) :
    (Expr.call function arguments result).callsAny selected =
      (function.directCallee?.any selected || function.callsAny selected || arguments.any (Expr.callsAny selected)) := by
  rw [Expr.callsAny]
  congr 1
  induction arguments with
  | nil => rfl
  | cons _ _ rest => simp [Expr.listCallsAny, rest]

private theorem Statement.listCallsAny_eq (selected : String → Bool) (body : List Statement) :
    Statement.listCallsAny selected body = body.any (Statement.callsAny selected) := by
  induction body with
  | nil => rfl
  | cons _ _ rest => simp [Statement.listCallsAny, rest]

/-- A prototype or an address alone does not count. Both syntactic arms of a conditional are inspected. -/
def TranslationUnit.callsAny (unit : TranslationUnit) (selected : String → Bool) : Bool :=
  unit.items.any (ExternalItem.callsAny selected)

theorem Statement.callsAny_codeBlock {body : List Statement} {selected : String → Bool}
    {statement : Statement} (member : statement ∈ body) (found : statement.callsAny selected = true) :
    (Statement.codeBlock body).callsAny selected = true := by
  rw [Statement.callsAny, Statement.listCallsAny_eq]
  exact List.any_eq_true.mpr ⟨_, member, found⟩

theorem Statement.callsAny_label {body : List Statement} (label : String) {selected : String → Bool}
    {statement : Statement} (member : statement ∈ body) (found : statement.callsAny selected = true) :
    (Statement.label label body).callsAny selected = true := by
  rw [Statement.callsAny, Statement.listCallsAny_eq]
  exact List.any_eq_true.mpr ⟨_, member, found⟩

theorem TranslationUnit.callsAny_of_function {unit : TranslationUnit} {definition : FunctionDefinition}
    {selected : String → Bool} (member : .functionDefinition definition ∈ unit.items)
    {statement : Statement} (inBody : statement ∈ definition.body) (found : statement.callsAny selected = true) :
    unit.callsAny selected = true := by
  apply List.any_eq_true.mpr
  refine ⟨_, member, ?_⟩
  rw [ExternalItem.callsAny]
  exact List.any_eq_true.mpr ⟨_, inBody, found⟩

end CertiLean.EmitC.Surface
