/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics

import all Lean.Compiler.LCNF.Basic

/-!
# Runs that take no release step

`Exec` reads the decrement and delete relations of a model only at a `dec` and a `del`. Code
with neither, under join points with neither, has the same runs whatever these two relations are.

* `releaseFree c`: `c` has no `dec` and no `del`, in its continuations, the bodies of its join
  points and its alternatives; `JoinsReleaseFree J`: every join point of `J` has a release-free
  body.
* `withReferenceEffects rt decrement delete`: `rt` with the decrement relation `decrement` and the
  delete relation `delete`.
* `exec_withReferenceEffects`: a run of release-free code under release-free join points at `rt`
  is a run at `withReferenceEffects rt decrement delete` with the same result.
* `exec_withReferenceEffects_iff`: the two models have the same runs of such code.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-! ## Release-free code -/

mutual
/-- `c` has no `dec` and no `del`, in its continuations, join points and alternatives. -/
def releaseFree : Code .impure → Bool
  | .let _ k => releaseFree k
  | .fun _ _ _ => true
  | .jp d k => releaseFreeFunDecl d && releaseFree k
  | .jmp _ _ => true
  | .cases cs => releaseFreeCases cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => releaseFree k
  | .uset _ _ _ k _ => releaseFree k
  | .sset _ _ _ _ _ k _ => releaseFree k
  | .setTag _ _ k _ => releaseFree k
  | .inc _ _ _ _ k _ => releaseFree k
  | .dec _ _ _ _ _ _ _ => false
  | .del _ _ _ => false
  termination_by structural c => c

/-- The body of a join point is release-free. -/
def releaseFreeFunDecl : FunDecl .impure → Bool
  | .mk _ _ _ _ b => releaseFree b
  termination_by structural d => d

/-- Every alternative of a `cases` is release-free. -/
def releaseFreeCases : Cases .impure → Bool
  | .mk _ _ _ alts => releaseFreeAlts alts
  termination_by structural cs => cs

/-- Every alternative of an array is release-free. -/
def releaseFreeAlts : Array (Alt .impure) → Bool
  | ⟨alts⟩ => releaseFreeAltList alts
  termination_by structural alts => alts

/-- `releaseFreeAlts` on a list. -/
def releaseFreeAltList : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => releaseFreeAlt a && releaseFreeAltList alts
  termination_by structural alts => alts

/-- The code of an alternative is release-free. -/
def releaseFreeAlt : Alt .impure → Bool
  | .alt _ _ _ _ => true
  | .ctorAlt _ k _ => releaseFree k
  | .default k => releaseFree k
  termination_by structural a => a
end

/-- A join point is release-free when its body is. -/
theorem releaseFreeFunDecl_eq (d : FunDecl .impure) :
    releaseFreeFunDecl d = releaseFree d.value := by
  cases d
  simp only [releaseFreeFunDecl, FunDecl.value]

/-- Every join point of `J` has a release-free body. -/
def JoinsReleaseFree (J : JoinEnv) : Prop :=
  ∀ ⦃x : FVarId⦄ ⦃decl : FunDecl .impure⦄, J x = some decl → releaseFree decl.value = true

/-- The empty join environment is release-free. -/
theorem joinsReleaseFree_empty : JoinsReleaseFree .empty := fun _ _ h => nomatch h

/-- Adding a join point with a release-free body keeps a join environment release-free. -/
theorem JoinsReleaseFree.insert {J : JoinEnv} (hJ : JoinsReleaseFree J) {decl : FunDecl .impure}
    (hdecl : releaseFree decl.value = true) : JoinsReleaseFree (J.insert decl) := by
  intro x d h
  simp only [JoinEnv.insert] at h
  split at h
  · cases h
    exact hdecl
  · exact hJ h

/-- The body selected from a release-free `cases` is release-free. -/
theorem releaseFree_of_selectAlt? {cs : Cases .impure} (hcs : releaseFreeCases cs = true)
    {tag : Nat} {body : Code .impure} (hselect : selectAlt? tag cs.alts.toList = some body) :
    releaseFree body = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hselect
  have hlist : releaseFreeAltList alts = true := by
    simpa only [releaseFreeCases, releaseFreeAlts] using hcs
  clear hselect hcs
  induction alts with
  | nil => cases hmem
  | cons a alts ih =>
      simp only [releaseFreeAltList, Bool.and_eq_true] at hlist
      rcases List.mem_cons.1 hmem with rfl | hmem
      · cases alt with
        | alt _ _ _ hp => cases hp
        | ctorAlt _ k _ => simpa only [releaseFreeAlt, Alt.getCode] using hlist.1
        | default k => simpa only [releaseFreeAlt, Alt.getCode] using hlist.1
      · exact ih hmem hlist.2

/-! ## Runs that take no release step -/

/-- `rt` with the decrement relation `decrement` and the delete relation `delete`. -/
def withReferenceEffects (rt : RuntimeModel)
    (decrement : rt.Value → Nat → Bool → Bool → Option Nat → rt.State → rt.State → Prop)
    (delete : rt.Value → rt.State → rt.State → Prop) : RuntimeModel :=
  { rt with decrement, delete }

variable {rt : RuntimeModel}
  {decrement : rt.Value → Nat → Bool → Bool → Option Nat → rt.State → rt.State → Prop}
  {delete : rt.Value → rt.State → rt.State → Prop}

/-- An `ExecResult` of `rt`, read in `withReferenceEffects rt decrement delete` (the two models
share values and states). -/
def _root_.CertiLean.ExecResult.withReferenceEffects :
    ExecResult rt → ExecResult (Source.withReferenceEffects rt decrement delete)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- Argument evaluation does not depend on the decrement and delete relations. -/
theorem evalArg_withReferenceEffects {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg rt s a v → EvalArg (withReferenceEffects rt decrement delete) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- Argument-list evaluation does not depend on the decrement and delete relations. -/
theorem evalArgs_withReferenceEffects {s : rt.State} {as : List (Arg .impure)}
    {vs : List rt.Value} :
    EvalArgs rt s as vs → EvalArgs (withReferenceEffects rt decrement delete) s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_withReferenceEffects h) (evalArgs_withReferenceEffects t)

/-- Let-value evaluation does not depend on the decrement and delete relations. -/
theorem evalLet_withReferenceEffects {s s' : rt.State} {ty : Expr} {lv : LetValue .impure}
    {v : rt.Value} (h : EvalLet rt s ty lv s' v) :
    EvalLet (withReferenceEffects rt decrement delete) s ty lv s' v := by
  cases h <;> constructor <;> first | assumption | exact evalArgs_withReferenceEffects ‹_›

/-- Parameter binding does not depend on the decrement and delete relations. -/
theorem bindParams_withReferenceEffects :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s : rt.State),
      bindParams (withReferenceEffects rt decrement delete) ps vs s = bindParams rt ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bindParams_withReferenceEffects ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- **A run of release-free code takes no release step.** A run at `rt` of code without `dec`
and `del`, under join points without them, is a run at `withReferenceEffects rt decrement delete`,
for every `decrement` and `delete`, with the same result. -/
theorem exec_withReferenceEffects {J : JoinEnv} {s : rt.State} {c : Code .impure}
    {r : ExecResult rt} (h : Exec rt J s c r) (hc : releaseFree c = true)
    (hJ : JoinsReleaseFree J) :
    Exec (withReferenceEffects rt decrement delete) J s c r.withReferenceEffects := by
  induction h with
  | letStep hv _ ih =>
      exact .letStep (evalLet_withReferenceEffects hv) (ih (by simpa [releaseFree] using hc) hJ)
  | joinPoint _ ih =>
      simp only [releaseFree, Bool.and_eq_true] at hc
      obtain ⟨hdecl, hnext⟩ := hc
      exact .joinPoint (ih hnext (hJ.insert (releaseFreeFunDecl_eq _ ▸ hdecl)))
  | jump hj ha hb _ ih =>
      exact .jump hj (evalArgs_withReferenceEffects ha)
        ((bindParams_withReferenceEffects _ _ _).trans hb) (ih (hJ hj) hJ)
  | cases hd ht hs _ ih =>
      exact .cases hd ht hs (ih (releaseFree_of_selectAlt? (by simpa [releaseFree] using hc) hs) hJ)
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih =>
      exact .objectSet h1 (evalArg_withReferenceEffects h2) h3
        (ih (by simpa [releaseFree] using hc) hJ)
  | usizeSet h1 h2 h3 _ ih => exact .usizeSet h1 h2 h3 (ih (by simpa [releaseFree] using hc) hJ)
  | scalarSet h1 h2 h3 _ ih => exact .scalarSet h1 h2 h3 (ih (by simpa [releaseFree] using hc) hJ)
  | setTag h1 h2 _ ih => exact .setTag h1 h2 (ih (by simpa [releaseFree] using hc) hJ)
  | increment h1 h2 _ ih => exact .increment h1 h2 (ih (by simpa [releaseFree] using hc) hJ)
  | decrement => simp [releaseFree] at hc
  | delete => simp [releaseFree] at hc

/-- **Release-free code has the same runs at every reference effect.** Code without `dec` and
`del`, under join points without them, has the same runs at `rt` and at
`withReferenceEffects rt decrement delete`, with the same results. -/
theorem exec_withReferenceEffects_iff {J : JoinEnv} {s : rt.State} {c : Code .impure}
    (hc : releaseFree c = true) (hJ : JoinsReleaseFree J) {r : ExecResult rt} :
    Exec (withReferenceEffects rt decrement delete) J s c r.withReferenceEffects ↔
      Exec rt J s c r := by
  refine ⟨fun h => ?_, fun h => exec_withReferenceEffects h hc hJ⟩
  have back :=
    exec_withReferenceEffects (rt := withReferenceEffects rt decrement delete)
      (decrement := rt.decrement) (delete := rt.delete) h hc hJ
  cases r <;> exact back

end CertiLean.Source
