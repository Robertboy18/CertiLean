/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics

/-!
# The closed-program call relation

The bottom half runs a body under a `RuntimeModel` whose `call` field answers every `fap`. The top
half closes that relation over a recorded program: `closedCall P prim enter leave` is the least call
relation that contains the primitive relation `prim` and every terminating run of a declaration's
body in a fresh frame (`enter`), returned to the caller's frame by `leave`.

* `CallRel`, `withCall`: call relations and the model that answers calls with one.
* `exec_mono`: `Exec` is monotone in the call relation.
* `closedCall`, `closedCall_prim`, `closedCall_body`: the closed relation and its two introduction
  rules; `closedCall_body` is the knot that `Source.adequacy` ties.
* `closedCall_mono`: `closedCall` is monotone in the primitive relation, whatever the calls of the
  model are.
* `closedCall_cases`: inversion, a closed call is a primitive step or one terminating body run.
* `closedCall_induction`: induction, every call relation that contains `prim` and every body run
  whose calls it covers contains `closedCall`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-- A call relation: callee, arguments, caller state, post-state, result. -/
abbrev CallRel (rt : RuntimeModel) :=
  Name → List rt.Value → rt.State → rt.State → rt.Value → Prop

/-- The model `rt` with its calls answered by `c`. -/
def withCall (rt : RuntimeModel) (c : CallRel rt) : RuntimeModel := { rt with call := c }

variable {rt : RuntimeModel}

/-- An `ExecResult` of `rt`, read in `withCall rt c` (the two models share values and states). -/
def ExecResult.withCall (rt : RuntimeModel) (c : CallRel rt) :
    ExecResult rt → ExecResult (Source.withCall rt c)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- Argument evaluation does not depend on the call relation. -/
theorem evalArg_withCall {c : CallRel rt} {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg rt s a v → EvalArg (withCall rt c) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- Argument-list evaluation does not depend on the call relation. -/
theorem evalArgs_withCall {c : CallRel rt} {s : rt.State} {as : List (Arg .impure)}
    {vs : List rt.Value} : EvalArgs rt s as vs → EvalArgs (withCall rt c) s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_withCall h) (evalArgs_withCall t)

/-- Let-value evaluation is monotone in the call relation. -/
theorem evalLet_mono {c : CallRel rt} (hc : ∀ f vs s s' v, rt.call f vs s s' v → c f vs s s' v)
    {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value} :
    EvalLet rt s ty lv s' v → EvalLet (withCall rt c) s ty lv s' v
  | .literal h => .literal h
  | .erased => .erased
  | .closureApply h1 h2 h3 => .closureApply h1 (evalArgs_withCall h2) h3
  | .constructor h1 h2 => .constructor (evalArgs_withCall h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply h1 h2 => .fullApply (evalArgs_withCall h1) (hc _ _ _ _ _ h2)
  | .partialApply h1 h2 => .partialApply (evalArgs_withCall h1) h2
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 => .reuse h1 (evalArgs_withCall h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 h2

/-- Parameter binding does not depend on the call relation. -/
theorem bindParams_withCall (c : CallRel rt) :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s : rt.State),
      bindParams (withCall rt c) ps vs s = bindParams rt ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bindParams_withCall c ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- `Exec` is monotone in the call relation. -/
theorem exec_mono {c : CallRel rt} (hc : ∀ f vs s s' v, rt.call f vs s s' v → c f vs s s' v)
    {J : JoinEnv} {s : rt.State} {code : Code .impure} {res : ExecResult rt}
    (h : Exec rt J s code res) : Exec (withCall rt c) J s code (ExecResult.withCall rt c res) := by
  induction h with
  | letStep hv _ ih => exact .letStep (evalLet_mono hc hv) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump hj ha hb _ ih =>
      exact .jump hj (evalArgs_withCall ha) ((bindParams_withCall _ _ _ _).trans hb) ih
  | cases hd ht hs _ ih => exact .cases hd ht hs ih
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih => exact .objectSet h1 (evalArg_withCall h2) h3 ih
  | usizeSet h1 h2 h3 _ ih => exact .usizeSet h1 h2 h3 ih
  | scalarSet h1 h2 h3 _ ih => exact .scalarSet h1 h2 h3 ih
  | setTag h1 h2 _ ih => exact .setTag h1 h2 ih
  | increment h1 h2 _ ih => exact .increment h1 h2 ih
  | decrement h1 h2 _ ih => exact .decrement h1 h2 ih
  | delete h1 h2 _ ih => exact .delete h1 h2 ih

/-- The least call relation that contains `prim` and every terminating run of a declaration's
body of `P`, entered in the frame `enter s` and returned to the caller by `leave s`. -/
def closedCall (P : List (Decl .impure)) (prim : CallRel rt)
    (enter : rt.State → rt.State) (leave : rt.State → rt.State → rt.State) : CallRel rt :=
  fun f vs s s' r => ∀ R : CallRel rt,
    (∀ f vs s s' r, prim f vs s s' r → R f vs s s' r) →
    (∀ d ∈ P, ∀ body, d.value = .code body → ∀ vs s s₀ r s₁,
        bindParams rt d.params.toList vs (enter s) = some s₀ →
        Exec (withCall rt R) .empty s₀ body (.returned r s₁) → R d.name vs s (leave s s₁) r) →
    R f vs s s' r

/-- Every primitive step is a closed call. -/
theorem closedCall_prim {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value} (h : prim f vs s s' r) :
    closedCall P prim enter leave f vs s s' r := fun _ hp _ => hp _ _ _ _ _ h

/-- Closed calls grow with the primitive calls, and they do not depend on the calls of the model. -/
theorem closedCall_mono {P : List (Decl .impure)} {prim wider : CallRel rt} (c : CallRel rt)
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    (le : ∀ f vs s s' r, prim f vs s s' r → wider f vs s s' r)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall P prim enter leave f vs s s' r) :
    closedCall (rt := withCall rt c) P wider enter leave f vs s s' r :=
  fun R hprim hbody => h R (fun _ _ _ _ _ step => hprim _ _ _ _ _ (le _ _ _ _ _ step))
    fun d hd body hval vs s s₀ r s₁ hb he =>
      hbody d hd body hval vs s s₀ r s₁ ((bindParams_withCall c _ _ _).trans hb) he

/-- A terminating run of a body of `P` under the closed relation is a closed call. -/
theorem closedCall_body {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {d : Decl .impure} (hd : d ∈ P) {body : Code .impure} (hval : d.value = .code body)
    {vs : List rt.Value} {s s₀ s₁ : rt.State} {r : rt.Value}
    (hb : bindParams rt d.params.toList vs (enter s) = some s₀)
    (he : Exec (withCall rt (closedCall P prim enter leave)) .empty s₀ body (.returned r s₁)) :
    closedCall P prim enter leave d.name vs s (leave s s₁) r := by
  intro R hprim hclosed
  have hmono : Exec (withCall rt R) .empty s₀ body (.returned r s₁) :=
    exec_mono (rt := withCall rt (closedCall P prim enter leave)) (c := R)
      (fun _ _ _ _ _ h => h R hprim hclosed) he
  exact hclosed d hd body hval vs s s₀ r s₁ hb hmono

/-- Inversion of a closed call: a primitive step, or a terminating run of the body of a
declaration of `P` named `f` under the closed relation, entered in `enter s` and returned to the
caller by `leave s`. -/
theorem closedCall_cases {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall P prim enter leave f vs s s' r) :
    prim f vs s s' r ∨ ∃ d ∈ P, d.name = f ∧ ∃ body, d.value = .code body ∧ ∃ s₀ s₁,
      bindParams rt d.params.toList vs (enter s) = some s₀ ∧
      Exec (withCall rt (closedCall P prim enter leave)) .empty s₀ body (.returned r s₁) ∧
      s' = leave s s₁ := by
  let U : CallRel rt := fun f vs s s' r => prim f vs s s' r ∨ ∃ d ∈ P, d.name = f ∧
    ∃ body, d.value = .code body ∧ ∃ s₀ s₁, bindParams rt d.params.toList vs (enter s) = some s₀ ∧
      Exec (withCall rt (closedCall P prim enter leave)) .empty s₀ body (.returned r s₁) ∧
      s' = leave s s₁
  have hsub : ∀ f vs s s' r, U f vs s s' r → closedCall P prim enter leave f vs s s' r := by
    rintro f vs s s' r (hp | ⟨d, hd, rfl, body, hval, s₀, s₁, hb, he, rfl⟩)
    · exact closedCall_prim hp
    · exact closedCall_body hd hval hb he
  exact h U (fun _ _ _ _ _ hp => .inl hp) fun d hd body hval vs s s₀ r s₁ hb he =>
    .inr ⟨d, hd, rfl, body, hval, s₀, s₁, hb,
      exec_mono (rt := withCall rt U) (c := (closedCall P prim enter leave : CallRel rt)) hsub he,
      rfl⟩


/-- Induction over closed calls. A call relation `T` contains `closedCall P prim enter leave` if it
contains `prim` and, for every call relation `R` contained in both `closedCall P prim enter leave`
and `T`, every terminating run under `withCall rt R` of the body of a declaration `d` of `P`,
entered in the frame `enter s` with the parameters bound, gives `T` at `d.name`, the caller state
`s`, the state `leave s s₁` and the result. -/
theorem closedCall_induction {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State} {T : CallRel rt}
    (hprim : ∀ f vs s s' r, prim f vs s s' r → T f vs s s' r)
    (hbody : ∀ R : CallRel rt,
      (∀ f vs s s' r, R f vs s s' r → closedCall P prim enter leave f vs s s' r) →
      (∀ f vs s s' r, R f vs s s' r → T f vs s s' r) →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ vs s s₀ r s₁,
        bindParams rt d.params.toList vs (enter s) = some s₀ →
        Exec (withCall rt R) .empty s₀ body (.returned r s₁) → T d.name vs s (leave s s₁) r)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall P prim enter leave f vs s s' r) : T f vs s s' r := by
  let U : CallRel rt := fun f vs s s' r => closedCall P prim enter leave f vs s s' r ∧ T f vs s s' r
  refine (h U (fun f vs s s' r hp => ⟨closedCall_prim hp, hprim f vs s s' r hp⟩) ?_).2
  intro d hd body hval vs s s₀ r s₁ hb he
  exact ⟨closedCall_body hd hval hb
      (exec_mono (rt := withCall rt U) (c := (closedCall P prim enter leave : CallRel rt))
        (fun _ _ _ _ _ h => h.1) he),
    hbody U (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.2) d hd body hval vs s s₀ r s₁ hb he⟩

end CertiLean.Source

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.Source.withCall
