/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.LoweringCases
import LeanCodegen.ToClight.Decl
import LeanCodegen.ToClight.Function

/-!
# Tests for `lowering_cases`

The examples invert successful runs of small `Except` programs and of the
Surface-C to Clight lowerer, and check the names and shapes of the
step equations that `lowering_cases` produces.
-/

namespace LeanCodegen.Tactic.LoweringTests

open LeanCodegen.Tactic.LoweringCases
open LeanCodegen.EmitC

private def decrement (n : Nat) : Except String Nat :=
  if n = 0 then throw "zero" else pure (n - 1)

private def double (n : Nat) : Except String Nat :=
  pure (n * 2)

private def pipeline (n : Nat) : Except String (Nat × Nat) := do
  let a ← decrement n
  let b ← double a
  return (a, b)

/-- Two binds and a final `pure`, with named results. -/
example (n a b : Nat) (h : pipeline n = .ok (a, b)) :
    decrement n = .ok a ∧ double a = .ok b := by
  lowering_cases h [pipeline] with x y
  guard_hyp hx : decrement n = .ok x
  guard_hyp hy : double x = .ok y
  guard_hyp h : x = a ∧ y = b
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hx, hy⟩

/-- Unfolding the first step splits its `if`; the `throw` branch is closed. -/
example (n a b : Nat) (h : pipeline n = .ok (a, b)) : n ≠ 0 := by
  lowering_cases h [pipeline, decrement] with nonzero
  guard_hyp hnonzero : ¬n = 0
  exact hnonzero

/-- A step whose value a supplied fact computes is substituted. -/
example (a b : Nat) (h : pipeline 3 = .ok (a, b))
    (three : decrement 3 = .ok 2) : b = 4 := by
  lowering_cases h [pipeline, three] with y
  guard_hyp hy : double 2 = .ok y
  obtain ⟨rfl, rfl⟩ := h
  cases hy
  rfl

/--
Without the fact for `decrement 3`, that step stays a hypothesis and the goal
stays open; the caller finishes it.
-/
example (a b : Nat) (h : pipeline 3 = .ok (a, b)) : b = 4 := by
  lowering_cases h [pipeline] with x y
  guard_hyp hx : decrement 3 = .ok x
  fail_if_success done
  obtain ⟨rfl, rfl⟩ := h
  have two : x = 2 := by
    simp only [decrement] at hx
    cases hx
    rfl
  subst two
  cases hy
  rfl

private def doubleAll (xs : List Nat) : Except String (List Nat) :=
  xs.mapM double

/-- A traversal of a literal list is inverted element by element. -/
example (ys : List Nat) (h : doubleAll [1, 2] = .ok ys) : ys.length = 2 := by
  lowering_cases h [doubleAll] with first second
  guard_hyp hfirst : double 1 = .ok first
  guard_hyp hsecond : double 2 = .ok second
  rw [← h]
  rfl

private def counter (n : Nat) : StateT Nat (Except String) Nat := do
  let start ← get
  set (start + n)
  return start

private def runCounter (n : Nat) : Except String (Nat × Nat) := do
  let (value, state) ← (counter n).run 1
  return (value, state)

/--
A `StateT` program run inside `Except` is inverted as part of the bind that
runs it; its `get` and `set` steps are evaluated.
-/
example (n value state : Nat) (h : runCounter n = .ok (value, state)) :
    value = 1 ∧ state = 1 + n := by
  lowering_cases h [runCounter, counter]
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/--
Lowering a global name resolves its identifier: splitting the `match` in
`resolveIdentifier` names the identifier and its lookup equation.
-/
example (context : ToClight.Context) (name : String) (type : Surface.CType)
    (s s' : ToClight.State) (lowered : ToClight.LoweredExpr)
    (h :
      (ToClight.lowerExpr context (.global name type)).run s =
        .ok (lowered, s')) :
    ∃ identifier, context.identifier name = some identifier := by
  lowering_cases h [ToClight.lowerExpr, ToClight.resolveIdentifier]
    with identifier type'
  guard_hyp hidentifier : context.identifier name = some identifier
  guard_hyp htype' : ToClight.ofType context type = .ok type'
  exact ⟨identifier, hidentifier⟩

/--
Lowering a call yields the equations of the function, the arguments, the
lifted result type and the fresh temporary, threaded through the states.
-/
example (context : ToClight.Context) (s s' : ToClight.State)
    (lowered : ToClight.LoweredExpr) (function : Surface.Expr)
    (arguments : List Surface.Expr) (type : Surface.CType)
    (nonvoid : type ≠ .void)
    (h :
      (ToClight.lowerExpr context (.call function arguments type)).run s =
        .ok (lowered, s')) :
    lowered.setup ≠ [] := by
  lowering_cases h [ToClight.lowerExpr]
    with ⟨loweredFunction, s₁⟩ ⟨loweredArguments, s₂⟩ resultType
      ⟨temporary, s₃⟩
  guard_hyp hloweredFunction :
    (ToClight.lowerExpr context function).run s = .ok (loweredFunction, s₁)
  guard_hyp hloweredArguments :
    (ToClight.lowerExprList context arguments).run s₁ =
      .ok (loweredArguments, s₂)
  guard_hyp hresultType : ToClight.ofType context type = .ok resultType
  guard_hyp htemporary :
    (ToClight.freshTemporary context resultType).run s₂ = .ok (temporary, s₃)
  obtain ⟨rfl, -⟩ := h
  simp

end LeanCodegen.Tactic.LoweringTests
