/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed

/-!
# The source interface: frames, specifications and the parametric step

* `Frame`: the call-frame and heap-extension laws a runtime model must satisfy (`enter`, `leave`,
  the invariant `Inv` and the growth order `Grow`).
* `Spec`, `Specs`, `Key`: heap-indexed specifications of the declarations of a program, keyed by
  name and argument.
* `Realizes`: a call relation answers every specification of a program name below a key with an
  actual transition that grows the heap, keeps the invariant and the caller's locals.
* `Step`: one body against its specification, for every call relation that contains the
  primitives and realizes the specifications strictly below the current key. A body proof learns
  about a callee only through `Realizes`, so it cannot choose a callee's result or post-state.

`Source.adequacy` turns one `Step` per declaration into closed-program calls.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- Call-frame and heap-extension laws of a runtime model. -/
structure Frame (rt : RuntimeModel) where
  enter : rt.State → rt.State
  leave : rt.State → rt.State → rt.State
  Inv : rt.State → Prop
  Grow : rt.State → rt.State → Prop
  grow_refl : ∀ s, Grow s s
  grow_trans : ∀ {s₁ s₂ s₃}, Grow s₁ s₂ → Grow s₂ s₃ → Grow s₁ s₃
  grow_enter : ∀ s, Grow s (enter s)
  inv_enter : ∀ s, Inv s → Inv (enter s)
  grow_write : ∀ s x v, Grow s (rt.write s x v)
  inv_write : ∀ s x v, Inv s → Inv (rt.write s x v)
  grow_leave : ∀ s s₁, Grow s₁ (leave s s₁)
  inv_leave : ∀ s s₁, Inv s₁ → Inv (leave s s₁)
  read_leave : ∀ s s₁ x, rt.read (leave s s₁) x = rt.read s x

/-- A specification of one declaration: its arguments represent some `a : A` at the caller's
state, and its result represents `meaning a` at the post-state. -/
structure Spec (rt : RuntimeModel) where
  A : Type
  B : Type
  meaning : A → B
  args : rt.State → A → List rt.Value → Prop
  res : rt.State → B → rt.Value → Prop

/-- One specification per name, with results stable under heap extension. -/
structure Specs (F : Frame rt) where
  spec : Name → Spec rt
  res_grow : ∀ n s s' b r, F.Grow s s' → (spec n).res s b r → (spec n).res s' b r

/-- A key: a name with an argument of its specification (the domain of the rank). -/
abbrev Key {F : Frame rt} (S : Specs F) := (n : Name) × (S.spec n).A

/-- `R` answers each spec of a name in `names`, at every key in `below`. -/
def Realizes {F : Frame rt} (S : Specs F) (names : Name → Prop) (below : Key S → Prop)
    (R : CallRel rt) : Prop :=
  ∀ k : Key S, names k.1 → below k → ∀ vs s, (S.spec k.1).args s k.2 vs → F.Inv s →
    ∃ r s', R k.1 vs s s' r ∧ (S.spec k.1).res s' ((S.spec k.1).meaning k.2) r ∧
      F.Grow s s' ∧ F.Inv s' ∧ ∀ x, rt.read s' x = rt.read s x

/-- The names of a list of declarations, as a predicate. -/
def declNames (P : List (Decl .impure)) : Name → Prop := fun n => n ∈ P.map (·.name)

/-- One body against its spec, for every call relation that contains the
primitives and realizes the specs strictly below the current key. -/
def Step {F : Frame rt} (S : Specs F) (P : List (Decl .impure)) (prim : CallRel rt)
    (rank : Key S → Key S → Prop) (d : Decl .impure) : Prop :=
  ∀ body, d.value = .code body →
  ∀ (a : (S.spec d.name).A) vs s, (S.spec d.name).args s a vs → F.Inv s →
  ∀ R : CallRel rt, (∀ f vs s s' r, prim f vs s s' r → R f vs s s' r) →
    Realizes S (declNames P) (fun k => rank k ⟨d.name, a⟩) R →
    ∃ s₀, bindParams rt d.params.toList vs (F.enter s) = some s₀ ∧
    ∃ r s₁, Exec (withCall rt R) .empty s₀ body (.returned r s₁) ∧
      (S.spec d.name).res s₁ ((S.spec d.name).meaning a) r ∧ F.Grow s₀ s₁ ∧ F.Inv s₁

/-- Binding parameters grows the state and keeps the invariant. -/
theorem bindParams_frame (F : Frame rt) :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s s' : rt.State),
      bindParams rt ps vs s = some s' → F.Inv s → F.Grow s s' ∧ F.Inv s'
  | [], [], s, s', h, hi => by
      simp only [bindParams, Option.some.injEq] at h; subst h; exact ⟨F.grow_refl _, hi⟩
  | p :: ps, v :: vs, s, s', h, hi => by
      simp only [bindParams] at h
      obtain ⟨hg, hi'⟩ := bindParams_frame F ps vs _ s' h (F.inv_write _ _ _ hi)
      exact ⟨F.grow_trans (F.grow_write _ _ _) hg, hi'⟩
  | [], _ :: _, _, _, h, _ => by simp [bindParams] at h
  | _ :: _, [], _, _, h, _ => by simp [bindParams] at h

end CertiLean.Source
