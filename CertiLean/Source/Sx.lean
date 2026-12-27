/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Tactic.ElabTerm

public import CertiLean.Source.Model
public import CertiLean.Source.WP

/-!
# `sx_read`: reading locals through a symbolic execution

The step proofs of recorded bodies read locals of states built by writes (`State.write`) and by
calls that keep the locals (hypotheses `h : ∀ x, read s' x = read s x`, as returned by
`Realizes` and the extern contracts). `sx_read` proves a goal `read s x = some v` by walking back
through those writes and hypotheses: a local hypothesis of the reduced goal, or the write of `x`
itself, closes the goal
(`read_write_same`, or `withCall_read_write_same` through a call relation), a write of another
local is skipped (`Runtime.State.read_write_of_name_ne`, `withCall_read_write_other`, with
the name inequality by `decide`), and a call is skipped with its hypothesis. It fails, leaving
the goal unchanged, when no path reaches a write of `x`.

`sx_grow` proves a heap-extension goal `Grow s s'` the same way: through writes
(`Grow.write`), the growth hypotheses of extern contracts and `Realizes`, and `Grow.refl` up to
definitional equality.

`sx_redArg_entry` opens the `Step` proof of a compiled root's `_redArg` against
`Model.redArgSpec p`, the part shared by every `_redArg`: it binds the erased parameter and
leaves the weakest-precondition goal of the body.

`sx_nat_entry` does the same for a declaration with one `Nat` parameter: it binds the parameter
and its representation and leaves the weakest-precondition goal of the body.

`sx_scalar` proves the weakest-precondition goal of a call-free scalar body (`cases` on scalar
locals, `UInt32` literals, returns), as left by `Model.uint32_step`.

`sx_root_step` proves the `Step` of a compiled root (`fun _ : Unit => f ()` after `_redArg`
extraction: one call of `f` with an erased argument, then a return of its result).
-/

@[expose] public meta section

open Lean Meta Elab Tactic

namespace CertiLean.Source.Sx

/-- One `sx_read` step on the main goal: close it, or reduce it to a read of an earlier state. -/
partial def readStep (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then throwError "sx_read: out of fuel"
  -- present the read as `State.read`, whatever runtime-model projection the goal uses
  try evalTactic (← `(tactic| show CertiLean.Runtime.State.read _ _ = _)) catch _ => pure ()
  let tryTac (stx : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try stx; return true catch _ => s.restore; return false
  if ← tryTac (evalTactic (← `(tactic| assumption))) then return
  if ← tryTac (evalTactic (← `(tactic| exact Model.read_write_same _ _ _))) then return
  if ← tryTac (evalTactic (← `(tactic| exact Model.withCall_read_write_same _ _ _ _))) then return
  if ← tryTac (do
      evalTactic (← `(tactic| refine (Runtime.State.read_write_of_name_ne _ _ _ _ (by decide)).trans ?_))
      readStep (fuel - 1)) then return
  if ← tryTac (do
      evalTactic (← `(tactic| refine (Model.withCall_read_write_other _ _ _ _ _ (by decide)).trans ?_))
      readStep (fuel - 1)) then return
  for h in ← withMainContext getLCtx do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    let .forallE _ _ body _ := ty | continue
    unless body.isAppOfArity ``Eq 3 do continue
    let hId := mkIdent h.userName
    if ← tryTac (do
        evalTactic (← `(tactic| refine ($hId _).trans ?_))
        readStep (fuel - 1)) then return
  throwError "sx_read: no write of the local reaches the goal"

/-- `sx_read` proves `read s x = some v` through writes and local-preserving calls. -/
elab "sx_read" : tactic => readStep 64

/-- One `sx_grow` step on the main goal `Grow s s'`: close it, or reduce it to `Grow s s''` for
a state `s''` that `s'` extends. -/
partial def growStep (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then throwError "sx_grow: out of fuel"
  let tryTac (stx : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try stx; return true catch _ => s.restore; return false
  if ← tryTac (evalTactic (← `(tactic| assumption))) then return
  if ← tryTac (evalTactic (← `(tactic| exact Model.Grow.refl _))) then return
  let goal ← instantiateMVars (← getMainTarget)
  if ← tryTac (do
      evalTactic (← `(tactic| refine Model.Grow.trans ?_ (Model.Grow.write _ _ _)))
      if (← instantiateMVars (← getMainTarget)) == goal then throwError "sx_grow: no progress"
      growStep (fuel - 1)) then return
  for h in ← withMainContext getLCtx do
    if h.isImplementationDetail || h.userName.hasMacroScopes then continue
    let ty ← instantiateMVars h.type
    unless ty.isAppOf ``Model.Grow || ty.isAppOf ``Frame.Grow do continue
    let hId := mkIdent h.userName
    if ← tryTac (do
        evalTactic (← `(tactic| refine Model.Grow.trans ?_ $hId))
        growStep (fuel - 1)) then return
  throwError "sx_grow: no chain of writes and growth hypotheses reaches the goal"

/-- `sx_grow` proves `Grow s s'` through writes, growth hypotheses and `Grow.refl`. -/
elab "sx_grow" : tactic => growStep 64


/-- `sx_root_step d, f, hf, hrank, p` proves `Step S P prim rel d` for a recorded root `d`
(a constant whose value is the declaration) whose body binds `_uniq.1`, calls `f` with one
erased argument and returns the result: `hf : declNames P f`, `hrank` shows that `f` ranks below
the root, and the specification of `f` returns `boolVal (decide p)`. -/
syntax "sx_root_step " ident ", " term ", " term ", " term ", " term : tactic

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model in
macro_rules
  | `(tactic| sx_root_step $d, $f, $hf, $hrank, $p) => `(tactic| (
      intro body hval a vs s hargs hinv R hprim hreal
      simp only [$d:ident, Lean.Compiler.LCNF.DeclValue.code.injEq] at hval
      subst hval
      have hvs : vs = [Value.tagged 0] := hargs
      subst hvs
      refine ⟨(enter s).write (uniqFVarId 1) (.tagged 0), rfl, ?_⟩
      let s₀ := (enter s).write (uniqFVarId 1) (Value.tagged 0)
      suffices WP (withCall rt R) .empty s₀ _
          (fun r s₁ => r = boolVal (decide $p) ∧ Grow s₀ s₁ ∧ Inv s₁) by
        obtain ⟨r, s₁, he, hr, hg, hi⟩ := this
        exact ⟨r, s₁, he, hr, hg, hi⟩
      obtain ⟨r, s₂, hc, hres, hg, hi, -⟩ := hreal ⟨$f, ()⟩ $hf $hrank [Value.erased] s₀ rfl hinv
      have hres' : r = boolVal (decide $p) := hres
      refine wp_let_fap (s' := s₂) (v := r) (.cons .erased .nil) hc ?_
      exact wp_return (by sx_read) ⟨hres', Grow.trans hg (Grow.write _ _ _), hi⟩))

/-- `sx_redArg_entry d, p` opens the proof of `Step S P prim rel d` for a recorded `_redArg` `d`
(a constant whose value is the declaration, with the one erased parameter `_uniq.1`) whose
specification is `Model.redArgSpec p`. It leaves the goal
`WP (withCall rt R) .empty s₀ body (fun r s₁ => r = boolVal (decide p) ∧ Grow s₀ s₁ ∧ Inv s₁)`,
where `s₀` is the entry state with the parameter bound, and names the step's hypotheses `s`,
`hinv`, `R`, `hprim` and `hreal`. -/
syntax "sx_redArg_entry " ident ", " term : tactic

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model in
macro_rules
  | `(tactic| sx_redArg_entry $d, $p) => do
      let s := mkIdent `s
      let s₀ := mkIdent `s₀
      let hinv := mkIdent `hinv
      let R := mkIdent `R
      let hprim := mkIdent `hprim
      let hreal := mkIdent `hreal
      `(tactic| (
        intro body hval a vs $s:ident hargs $hinv:ident $R:ident $hprim:ident $hreal:ident
        simp only [$d:ident, Lean.Compiler.LCNF.DeclValue.code.injEq] at hval
        subst hval
        have hvs : vs = [Value.erased] := hargs
        subst hvs
        refine ⟨(enter $s).write (uniqFVarId 1) Value.erased, rfl, ?_⟩
        let $s₀:ident := (enter $s).write (uniqFVarId 1) Value.erased
        suffices WP (withCall rt $R) .empty $s₀ _
            (fun r s₁ => r = boolVal (decide $p) ∧ Grow $s₀ s₁ ∧ Inv s₁) by
          obtain ⟨r, s₁, he, hr, hg, hi⟩ := this
          exact ⟨r, s₁, he, hr, hg, hi⟩))

/-- `sx_nat_entry [d, ...], post` opens the proof of `Step S P prim rel d` for a recorded
declaration `d` with the one parameter `_uniq.1` whose specification takes one represented `Nat`
(`∃ v, vs = [v] ∧ NatRep s n v`, as `Model.natSpec` and `Model.natBoolSpec`); the simp set
`[d, ...]` unfolds `d` to its body. It leaves the goal
`WP (withCall rt R) .empty s₀ body (fun r s₁ => post ∧ Grow s₀ s₁ ∧ Inv s₁)`, where `s₀` is the
entry state with the parameter bound and `post` may mention `n`, `r` and `s₁`, and names the
argument `n`, its value `v`, `hv : NatRep s n v` and the step's hypotheses `s`, `hinv`, `R`,
`hprim` and `hreal`. -/
syntax "sx_nat_entry " "[" ident,* "]" ", " term : tactic

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model in
macro_rules
  | `(tactic| sx_nat_entry [$ds,*], $post) => do
      let n := mkIdent `n
      let v := mkIdent `v
      let hv := mkIdent `hv
      let s := mkIdent `s
      let s₀ := mkIdent `s₀
      let hinv := mkIdent `hinv
      let R := mkIdent `R
      let hprim := mkIdent `hprim
      let hreal := mkIdent `hreal
      let r := mkIdent `r
      let s₁ := mkIdent `s₁
      `(tactic| (
        intro body hval $n:ident vs $s:ident hargs $hinv:ident $R:ident $hprim:ident $hreal:ident
        change Nat at $n:ident
        simp only [$[$ds:ident],*, Lean.Compiler.LCNF.DeclValue.code.injEq] at hval
        subst hval
        obtain ⟨$v:ident, hvs, $hv:ident⟩ := hargs
        subst hvs
        refine ⟨(enter $s).write (uniqFVarId 1) $v, rfl, ?_⟩
        let $s₀:ident := (enter $s).write (uniqFVarId 1) $v
        suffices WP (withCall rt $R) .empty $s₀ _
            (fun $r:ident $s₁:ident => $post ∧ Grow $s₀ $s₁ ∧ Inv $s₁) by
          obtain ⟨r, s₁, he, hr, hg, hi⟩ := this
          exact ⟨r, s₁, he, hr, hg, hi⟩))

/-- `sx_scalar` proves `WP rt J s c (fun r s₁ => r = v ∧ Grow s₀ s₁ ∧ Inv s₁)`, up to unfolding
`WP`, for a body `c` built from `cases` on read scalar locals, `UInt32` literal bindings and
returns of bound locals: each `cases` by `wp_cases` (read by `sx_read`, tag and alternative by
`rfl`), each literal by `wp_let_lit`, and the return by `wp_return` with the value by `rfl`,
growth by `sx_grow` and the invariant by `assumption`. -/
macro "sx_scalar" : tactic => `(tactic| (
    repeat (first
      | (apply wp_cases; sx_read; rfl; rfl)
      | (apply wp_let_lit; exact CertiLean.Runtime.LiteralEvaluation.uint32)
      | (apply wp_return; sx_read; exact ⟨rfl, by sx_grow, by assumption⟩))
    done))

end CertiLean.Source.Sx
