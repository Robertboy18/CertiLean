/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Corpus.IsEven
import LeanCodegen.Source.Sx

/-!
# Tests for `sx_read`

`sx_read` closes reads through writes, local-preserving calls (hypotheses introduced in the
tactic block, as `obtain` does in the step proofs) and recorded reads, and fails, leaving the goal
open, when no write of the local reaches it. `sx_root_step` fails on a root whose callee
specification decides a different proposition.
-/

open Lean Lean.Compiler.LCNF LeanCodegen LeanCodegen.Runtime LeanCodegen.Source
  LeanCodegen.Source.Model

namespace LeanCodegenTest.Source.Sx

/-- The local `_uniq.i`. -/
abbrev u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

/-- A read through a write of the same local. -/
example (s : State) (v : Value) : (s.write (u 1) v).read (u 1) = some v := by sx_read

/-- A read through two writes of other locals and two calls that keep the locals. -/
example (s₄ s₅ s₆ : State) (r₅ r₆ : Value) (hd : s₄.read (u 4) = some (.tagged 1))
    (hr₅ : ∀ x, rt.read s₅ x = rt.read s₄ x)
    (hr₆ : ∀ x, rt.read s₆ x = rt.read (s₅.write (u 5) r₅) x) :
    (s₆.write (u 6) r₆).read (u 4) = some (.tagged 1) := by sx_read

/-- The call hypothesis is introduced inside the tactic block. -/
example (s₀ : State) (v : Value)
    (h : ∃ s₁ : State, ∀ x, rt.read s₁ x = rt.read (s₀.write (u 1) v) x) : True := by
  obtain ⟨s₁, hr⟩ := h
  have : (s₁.write (u 2) (.tagged 0)).read (u 1) = some v := by sx_read
  trivial

/-- No write of `_uniq.1` reaches the goal: `sx_read` fails. -/
example : True := by
  fail_if_success
    (have : ∀ s : State, s.read (u 1) = some (.tagged 0) := by intro s; sx_read)
  trivial

/-- A write of another local does not close the read: `sx_read` fails. -/
example : True := by
  fail_if_success
    (have : ∀ (s : State) (v : Value), (s.write (u 2) v).read (u 1) = some v := by
      intro s v; sx_read)
  trivial

open LeanCodegen.Source.Corpus LeanCodegen.Source.Corpus.IsEvenCheck in
/-- `rootIsEven10` decides `isEven 10 = true`, not `isEven 7 = true`: `sx_root_step` fails with the
wrong proposition and succeeds with the right one. -/
example {P : List (Decl .impure)} (hP : declNames P redArg10) :
    Step specs P prim rankRel.rel rootIsEven10.impure := by
  fail_if_success
    sx_root_step rootIsEven10.impure, redArg10, hP,
      levelRank_level (by show level redArg10 < level ``rootIsEven10; decide), isEven 7 = true
  sx_root_step rootIsEven10.impure, redArg10, hP,
    levelRank_level (by show level redArg10 < level ``rootIsEven10; decide), isEven 10 = true

end LeanCodegenTest.Source.Sx
