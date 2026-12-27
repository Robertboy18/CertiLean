/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Closed.Effects
public import CertiLean.Source.Ownership.Enter

/-!
# Closed calls of a smaller module

A closed call of a module `P` at a function whose body, and every body it reaches, calls only
declarations of a smaller module `Q` is a closed call of `Q`: the declarations of `P` outside `Q`
are never entered. The partial applications may change on the way, at the functions that those
bodies partially apply: the closures of `Q` take the arities of `Q`.

* `LetCallsIn S T d`: the `let` `d` applies (`fap`) only functions that meet `S` and partially
  applies (`pap`) only functions that meet `T`.
* `evalLet_transfer`, `exec_transfer`: a run under `rt` whose code and join point bodies have
  `LetCallsIn S T` at every `let` is a run under the calls of `rt` restricted to the functions
  that meet `S` and under the partial applications `pa`, when `pa` contains those of `rt` at every
  function that meets `T`.
* `closedCall_transfer`: a closed call of `P` at a function that meets `S` is a closed call of `Q`
  under the partial applications `pa`, when every declaration of `P` whose name meets `S` is one of
  `Q` and the body of every such declaration of `Q` has `LetCallsIn S T` at every `let`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

open Ownership.Invariant

/-- The `let` `d` applies (`fap`) only functions that meet `S` and partially applies (`pap`) only
functions that meet `T`. -/
def LetCallsIn (S T : Name → Prop) (d : LetDecl .impure) : Prop :=
  (∀ f args, d.value = .fap f args → S f) ∧ ∀ f args, d.value = .pap f args → T f

variable {rt : RuntimeModel}

/-- A `let` value evaluates to the same value and state under the calls `c` and the partial
applications `pa` when they answer its full application or its partial application, if it is
one, at the values of its arguments as `rt` does. -/
theorem evalLet_transfer {c pa : CallRel rt} {s s' : rt.State} {ty : Expr}
    {lv : LetValue .impure} {v : rt.Value}
    (hc : ∀ f args vs, lv = .fap f args → rt.call f vs s s' v → c f vs s s' v)
    (hpa : ∀ f args vs, lv = .pap f args → rt.partialApply f vs s s' v → pa f vs s s' v)
    (h : EvalLet rt s ty lv s' v) :
    EvalLet (withCall (rt.withEffects { rt.effects with partialApply := pa }) c) s ty lv s' v := by
  cases h with
  | literal h => exact .literal h
  | erased => exact .erased
  | closureApply h1 h2 h3 =>
      exact .closureApply h1 (evalArgs_withCall (evalArgs_withEffects h2)) h3
  | constructor h1 h2 => exact .constructor (evalArgs_withCall (evalArgs_withEffects h1)) h2
  | objectProjection h1 h2 => exact .objectProjection h1 h2
  | usizeProjection h1 h2 => exact .usizeProjection h1 h2
  | scalarProjection h1 h2 => exact .scalarProjection h1 h2
  | fullApply h1 h2 =>
      exact .fullApply (evalArgs_withCall (evalArgs_withEffects h1)) (hc _ _ _ rfl h2)
  | partialApply h1 h2 =>
      exact .partialApply (evalArgs_withCall (evalArgs_withEffects h1)) (hpa _ _ _ rfl h2)
  | reset h1 h2 => exact .reset h1 h2
  | reuse h1 h2 h3 => exact .reuse h1 (evalArgs_withCall (evalArgs_withEffects h2)) h3
  | box h1 h2 => exact .box h1 h2
  | unbox h1 h2 => exact .unbox h1 h2
  | isShared h1 h2 => exact .isShared h1 h2

/-- A run under `rt` whose code and join point bodies in `J` have `LetCallsIn S T` at every `let`
is a run under the calls of `rt` restricted to the functions that meet `S` and under the partial
applications `pa`, when `pa` contains the partial applications of `rt` at every function that
meets `T`. -/
theorem exec_transfer {S T : Name → Prop} {pa : CallRel rt}
    (hpa : ∀ f, T f → ∀ vs s s' v, rt.partialApply f vs s s' v → pa f vs s s' v)
    {J : JoinEnv} {s : rt.State} {code : Code .impure} {res : ExecResult rt}
    (h : Exec rt J s code res)
    (hjoins : ∀ x decl, J x = some decl → LetsHold (LetCallsIn S T) decl.value)
    (hcode : LetsHold (LetCallsIn S T) code) :
    Exec (withCall (rt.withEffects { rt.effects with partialApply := pa })
        fun f (vs : List rt.Value) (s s' : rt.State) (v : rt.Value) => rt.call f vs s s' v ∧ S f)
      J s code
      (ExecResult.withCall _ _ (ExecResult.withEffects rt _ res)) := by
  induction h with
  | letStep hv _ ih =>
      simp only [LetsHold, LetCallsIn] at hcode
      exact .letStep
        (evalLet_transfer (fun f args _ hlv hcall => ⟨hcall, hcode.1.1 f args hlv⟩)
          (fun f args _ hlv hp => hpa f (hcode.1.2 f args hlv) _ _ _ _ hp) hv)
        (ih hjoins hcode.2)
  | joinPoint _ ih =>
      simp only [LetsHold] at hcode
      refine .joinPoint (ih (fun x decl hx => ?_) hcode.2)
      simp only [JoinEnv.insert] at hx
      split at hx
      · cases hx
        exact hcode.1.value
      · exact hjoins x decl hx
  | jump hj ha hb _ ih =>
      exact .jump hj (evalArgs_withCall (evalArgs_withEffects ha))
        (Eq.trans (bindParams_withCall (rt := rt.withEffects { rt.effects with partialApply := pa })
          _ _ _ _) ((bindParams_withEffects _ _ _ _).trans hb))
        (ih hjoins (hjoins _ _ hj))
  | cases hd ht hs _ ih =>
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact .cases hd ht hs (ih hjoins (LetsHold.cases hcode alt (Array.mem_toList_iff.mp hmem)))
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .objectSet h1 (evalArg_withCall (evalArg_withEffects h2)) h3 (ih hjoins hcode)
  | usizeSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .usizeSet h1 h2 h3 (ih hjoins hcode)
  | scalarSet h1 h2 h3 _ ih =>
      simp only [LetsHold] at hcode
      exact .scalarSet h1 h2 h3 (ih hjoins hcode)
  | setTag h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .setTag h1 h2 (ih hjoins hcode)
  | increment h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .increment h1 h2 (ih hjoins hcode)
  | decrement h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .decrement h1 h2 (ih hjoins hcode)
  | delete h1 h2 _ ih =>
      simp only [LetsHold] at hcode
      exact .delete h1 h2 (ih hjoins hcode)

/-- **Closed calls of a smaller module.** Let every declaration of `P` whose name meets `S` be a
declaration of `Q`, and let the body of every declaration of `Q` whose name meets `S` apply only
functions that meet `S` and partially apply only functions that meet `T` (`LetCallsIn S T` at
every `let`), at which `pa` contains the partial applications of `rt`. Then every closed call of
`P` over `rt` at a function that meets `S` is a closed call of `Q` over `rt` with the partial
applications `pa`, with the same primitive relation, frames and returns. -/
theorem closedCall_transfer {P Q : List (Decl .impure)} {S T : Name → Prop}
    {prim pa : CallRel rt} {enter : rt.State → rt.State}
    {leave : rt.State → rt.State → rt.State}
    (hdecls : ∀ d ∈ P, S d.name → d ∈ Q)
    (hbodies : ∀ d ∈ Q, S d.name → ∀ body, d.value = .code body →
      LetsHold (LetCallsIn S T) body)
    (hpa : ∀ f, T f → ∀ vs s s' v, rt.partialApply f vs s s' v → pa f vs s s' v)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value} (hf : S f)
    (h : closedCall P prim enter leave f vs s s' r) :
    closedCall (rt := rt.withEffects { rt.effects with partialApply := pa }) Q prim enter leave
      f vs s s' r := by
  refine closedCall_induction (rt := rt)
    (T := fun f vs s s' r => S f →
      closedCall (rt := rt.withEffects { rt.effects with partialApply := pa }) Q prim enter leave
        f vs s s' r)
    (fun _ _ _ _ _ hp _ => closedCall_prim hp) ?_ h hf
  intro R _ hR d hd body hval vs s s₀ r s₁ hb he hname
  have hQ := hdecls d hd hname
  have hrun := exec_transfer (rt := withCall rt R) (S := S) (T := T) (pa := pa) hpa he
    (fun _ _ h => by simp [JoinEnv.empty] at h) (hbodies d hQ hname body hval)
  exact closedCall_body hQ hval ((bindParams_withEffects _ _ _ _).trans hb)
    (exec_mono (rt := withCall ((withCall rt R).withEffects
        { (withCall rt R).effects with partialApply := pa })
        fun f (vs : List rt.Value) (s s' : rt.State) (v : rt.Value) => R f vs s s' v ∧ S f)
      (fun f vs s s' v hc => hR f vs s s' v hc.1 hc.2) hrun)

end CertiLean.Source
