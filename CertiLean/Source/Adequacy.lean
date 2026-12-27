/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Interface

/-!
# Adequacy of the parametric step

`adequacy` is well-founded induction on the rank of keys: its induction hypothesis is exactly
`Realizes` for `closedCall` below the current key, so each `Step` is instantiated with the closed
relation, and `closedCall_body` closes the knot. `adequacy_body` is the form the bottom half
consumes (a run of the body from the entry state); `adequacy_at` names the specification so that a
concrete one can be substituted.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- **Adequacy.** Every declaration of `P`, called on arguments satisfying its
spec from a valid state, has a terminating closed-program call whose result
satisfies the spec at the caller's post-state. -/
theorem adequacy {F : Frame rt} (S : Specs F) (P : List (Decl .impure)) (prim : CallRel rt)
    (rank : Key S → Key S → Prop) (hwf : WellFounded rank)
    (hcode : ∀ d ∈ P, ∃ body, d.value = .code body)
    (hstep : ∀ d ∈ P, Step S P prim rank d) :
    ∀ k : Key S, ∀ d ∈ P, d.name = k.1 → ∀ vs s, (S.spec k.1).args s k.2 vs → F.Inv s →
      ∃ r s', closedCall P prim F.enter F.leave k.1 vs s s' r ∧
        (S.spec k.1).res s' ((S.spec k.1).meaning k.2) r ∧ F.Grow s s' ∧ F.Inv s' ∧
        ∀ x, rt.read s' x = rt.read s x := by
  intro k
  induction k using hwf.induction with
  | _ k ih =>
    intro d hd hname vs s hargs hinv
    obtain ⟨n, a⟩ := k
    simp only at hname hargs ⊢
    subst hname
    obtain ⟨body, hval⟩ := hcode d hd
    have hR : Realizes S (declNames P) (fun k => rank k ⟨d.name, a⟩)
        (closedCall P prim F.enter F.leave) := by
      intro k hk hlt vs' s' hargs' hinv'
      obtain ⟨d', hd', hname'⟩ := List.mem_map.1 hk
      exact ih k hlt d' hd' hname' vs' s' hargs' hinv'
    obtain ⟨s₀, hb, r, s₁, he, hres, hgrow, hinv₁⟩ :=
      hstep d hd body hval a vs s hargs hinv _ (fun _ _ _ _ _ h => closedCall_prim h) hR
    have hb' : bindParams rt d.params.toList vs (F.enter s) = some s₀ := hb
    obtain ⟨hg₀, _⟩ := bindParams_frame F _ _ _ _ hb' (F.inv_enter _ hinv)
    refine ⟨r, F.leave s s₁, closedCall_body hd hval hb' he,
      S.res_grow _ _ _ _ _ (F.grow_leave s s₁) hres, ?_, F.inv_leave _ _ hinv₁,
      fun x => F.read_leave s s₁ x⟩
    exact F.grow_trans (F.grow_trans (F.grow_trans (F.grow_enter s) hg₀) hgrow) (F.grow_leave s s₁)

/-- **Body-level adequacy.** The body of `d`, entered from a valid state with
arguments satisfying its spec, has a terminating run in the closed model. This
is the form the bottom half consumes: its per-body theorems take an `Exec` of
the body from the entry state (the `Exec` premise of `EndToEnd.Refines`). -/
theorem adequacy_body {F : Frame rt} (S : Specs F) (P : List (Decl .impure)) (prim : CallRel rt)
    (rank : Key S → Key S → Prop) (hwf : WellFounded rank)
    (hcode : ∀ d ∈ P, ∃ body, d.value = .code body)
    (hstep : ∀ d ∈ P, Step S P prim rank d)
    (d : Decl .impure) (hd : d ∈ P) (body : Code .impure) (hval : d.value = .code body)
    (a : (S.spec d.name).A) (vs : List rt.Value) (s : rt.State)
    (hargs : (S.spec d.name).args s a vs) (hinv : F.Inv s) :
    ∃ s₀, bindParams rt d.params.toList vs (F.enter s) = some s₀ ∧
    ∃ r s₁, Exec (withCall rt (closedCall P prim F.enter F.leave)) .empty s₀ body (.returned r s₁) ∧
      (S.spec d.name).res s₁ ((S.spec d.name).meaning a) r := by
  have hR : Realizes S (declNames P) (fun k => rank k ⟨d.name, a⟩)
      (closedCall P prim F.enter F.leave) := by
    intro k hk _ vs' s' hargs' hinv'
    obtain ⟨d', hd', hname'⟩ := List.mem_map.1 hk
    exact adequacy S P prim rank hwf hcode hstep k d' hd' hname' vs' s' hargs' hinv'
  obtain ⟨s₀, hb, r, s₁, he, hres, -, -⟩ :=
    hstep d hd body hval a vs s hargs hinv _ (fun _ _ _ _ _ h => closedCall_prim h) hR
  exact ⟨s₀, hb, r, s₁, he, hres⟩

/-- Adequacy at a named spec, so that a concrete spec can be substituted. -/
theorem adequacy_at {F : Frame rt} (S : Specs F) (P : List (Decl .impure)) (prim : CallRel rt)
    (rank : Key S → Key S → Prop) (hwf : WellFounded rank)
    (hcode : ∀ d ∈ P, ∃ body, d.value = .code body)
    (hstep : ∀ d ∈ P, Step S P prim rank d)
    (d : Decl .impure) (hd : d ∈ P) (sp : Spec rt) (hsp : S.spec d.name = sp)
    (a : sp.A) (vs : List rt.Value) (s : rt.State) (hargs : sp.args s a vs) (hinv : F.Inv s) :
    ∃ r s', closedCall P prim F.enter F.leave d.name vs s s' r ∧
      sp.res s' (sp.meaning a) r ∧ F.Grow s s' ∧ F.Inv s' ∧ ∀ x, rt.read s' x = rt.read s x := by
  subst hsp
  exact adequacy S P prim rank hwf hcode hstep ⟨d.name, a⟩ d hd rfl vs s hargs hinv

end CertiLean.Source
