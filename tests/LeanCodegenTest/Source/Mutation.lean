/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Corpus.Pow3

/-!
# Mutation tests for the step proof of `pow3`

`base` rebuilds the recorded impure body of `pow3` from its parts (`base_eq` checks it against
the recording by `rfl`), and each mutation edits one part. `pow3_script` is the proof script of
`Pow3Check.step_pow3`; it proves the step of `base` (the control) and fails on each mutation:

* `mutLit`: the live literal `3` of the `else` alternative becomes `2`;
* `mutSwap`: the bodies of the two alternatives of the `cases` are exchanged;
* `mutSub`: the arguments of `Nat.sub` are swapped;
* `mutSelf`: the recursive call gets the caller's own argument `x`, not `x - 1` (the script
  fails on the argument; answering the call at the caller's own key fails on the rank, which is
  irreflexive);
* `mutDrop`: the live recursive call is dropped.
-/

open Lean Lean.Compiler.LCNF LeanCodegen LeanCodegen.Runtime LeanCodegen.Source
  LeanCodegen.Source.Model LeanCodegen.Source.Corpus LeanCodegen.Source.Corpus.Pow3Check

open LeanCodegen renaming uniqFVarId → u

namespace LeanCodegenTest.Source.Mutation

/-- `_x.6 := UInt32.mul _x.4 _x.5; return _x.6`. -/
noncomputable def mul : Code .impure :=
  .let
    { fvarId := u 9, binderName := .num `_x 6, type := .const `UInt32 [],
      value := .fap ``UInt32.mul #[.fvar (u 7), .fvar (u 8)] }
    (.return (u 9))

/-- The recursive call `pow3 arg`, then `mul`. -/
noncomputable def callThenMul (arg : FVarId) : Code .impure :=
  .let
    { fvarId := u 8, binderName := .num `_x 5, type := .const `UInt32 [],
      value := .fap ``pow3 #[.fvar arg] }
    mul

/-- The `then` alternative: the `UInt32` literal `1`. -/
noncomputable def thenBody : Code .impure :=
  .let
    { fvarId := u 4, binderName := .num `_x 2, type := .const `UInt32 [],
      value := .lit (.uint32 1) }
    (.return (u 4))

/-- The `else` alternative: `Nat.sub` on `sub`, the `UInt32` literal `k`, then `tail`. -/
noncomputable def elseBody (sub : Array (Arg .impure)) (k : UInt32) (tail : Code .impure) :
    Code .impure :=
  .let
    { fvarId := u 5, binderName := `one, type := .const `tagged [], value := .lit (.nat 1) }
    (.let
      { fvarId := u 6, binderName := .num `n 3, type := .const `tobj [],
        value := .fap ``Nat.sub sub }
      (.let
        { fvarId := u 7, binderName := .num `_x 4, type := .const `UInt32 [],
          value := .lit (.uint32 k) }
        tail))

/-- The body of `pow3` with the alternatives `t` (for `true`) and `e` (for `false`). -/
noncomputable def code (t e : Code .impure) : Code .impure :=
  .let
    { fvarId := u 2, binderName := `zero, type := .const `tagged [], value := .lit (.nat 0) }
    (.let
      { fvarId := u 3, binderName := `isZero, type := .const `UInt8 [],
        value := .fap ``Nat.decEq #[.fvar (u 1), .fvar (u 2)] }
      (.cases (.mk `UInt8 (.const `UInt32 []) (u 3)
        #[.ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } t,
          .ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } e])))

/-- The declaration `pow3` with the body `c`. -/
noncomputable def decl (c : Code .impure) : Decl .impure :=
  { pow3.impure with value := .code c }

/-- The arguments of `Nat.sub` in the recording: `x - 1`. -/
abbrev subArgs : Array (Arg .impure) := #[.fvar (u 1), .fvar (u 5)]

/-- The recorded body, rebuilt. -/
noncomputable def base : Decl .impure :=
  decl (code thenBody (elseBody subArgs 3 (callThenMul (u 6))))

/-- The rebuilt body is the recording. -/
theorem base_eq : base = pow3.impure := rfl

/-- The literal `3` becomes `2`. -/
noncomputable def mutLit : Decl .impure :=
  decl (code thenBody (elseBody subArgs 2 (callThenMul (u 6))))

/-- The two alternatives exchanged. -/
noncomputable def mutSwap : Decl .impure :=
  decl (code (elseBody subArgs 3 (callThenMul (u 6))) thenBody)

/-- `1 - x` for `x - 1`. -/
noncomputable def mutSub : Decl .impure :=
  decl (code thenBody (elseBody #[.fvar (u 5), .fvar (u 1)] 3 (callThenMul (u 6))))

/-- The recursive call on `x` itself. -/
noncomputable def mutSelf : Decl .impure :=
  decl (code thenBody (elseBody subArgs 3 (callThenMul (u 1))))

/-- The recursive call dropped. -/
noncomputable def mutDrop : Decl .impure := decl (code thenBody (elseBody subArgs 3 mul))

set_option hygiene false in
/-- The proof script of `Pow3Check.step_pow3`, for the declaration `d` (a `decl`) and the
hypothesis `hP` that the program contains `pow3`. -/
local macro "pow3_script " d:ident ", " hP:ident : tactic => `(tactic| (
  sx_nat_entry [$d:ident, decl], r = .scalar (.uint32 (pow3 n))
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₃ := (s₀.write (u 2) (.tagged 0)).write (u 3) (boolVal (decide (n = 0)))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hv) (NatRep.small hn0))) ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    refine wp_let_lit .uint32 ?_
    exact wp_return (by sx_read) ⟨rfl, by sx_grow, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, -⟩ :=
      natSub_contract (s := s₃.write (u 5) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small hn1)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₆) ?_
    refine wp_let_lit .uint32 ?_
    let s₇ := (s₆.write (u 6) r₆).write (u 7) (Value.scalar (.uint32 3))
    obtain ⟨r₈, s₈, hc₈, hres₈, hg₈, hi₈, hr₈⟩ :=
      hreal ⟨``pow3, n - 1⟩ $hP (rank_pow3 (by omega))
        [r₆] s₇ ⟨r₆, rfl, NatRep.grow (by sx_grow) hrep₆⟩ hi₆
    have hres₈' : r₈ = Value.scalar (.uint32 (pow3 (n - 1))) := hres₈
    subst hres₈'
    refine wp_let_fap (s' := s₈) (.cons (.fvar (by sx_read)) .nil) hc₈ ?_
    refine wp_let_fap (v := Value.scalar (.uint32 (3 * pow3 (n - 1))))
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ (.row rfl)) ?_
    have heq : pow3 n = 3 * pow3 (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow3]
    exact wp_return (by sx_read) ⟨by rw [heq], by sx_grow, hi₈⟩))

/-- The control: the script proves the step of the rebuilt recording. -/
theorem step_base {P : List (Decl .impure)} (hP : declNames P ``pow3) :
    Step specs P prim rankRel.rel base := by
  pow3_script base, hP

/-- The changed literal: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutLit := by pow3_script mutLit, _hP)
  trivial

/-- The exchanged alternatives: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSwap := by pow3_script mutSwap, _hP)
  trivial

/-- The swapped arguments of `Nat.sub`: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSub := by pow3_script mutSub, _hP)
  trivial

/-- The recursive call on the caller's own argument: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutSelf := by pow3_script mutSelf, _hP)
  trivial

/-- No step proof can answer the recursive call of `mutSelf` at the caller's own key: the rank
is well founded, so irreflexive, and the rank goal of that call is false. -/
example (k : Key specs) : ¬ rankRel.rel k k := fun h =>
  (rankRel.wf.apply k).rec (motive := fun k _ => ¬ rankRel.rel k k) (fun x _ ih hx => ih x hx hx) h

/-- The dropped recursive call: the script fails. -/
example {P : List (Decl .impure)} (_hP : declNames P ``pow3) : True := by
  fail_if_success (have : Step specs P prim rankRel.rel mutDrop := by pow3_script mutDrop, _hP)
  trivial

end LeanCodegenTest.Source.Mutation
