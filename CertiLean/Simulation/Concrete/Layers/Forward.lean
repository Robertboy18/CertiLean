/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.ModuleBodies
public import CertiLean.Simulation.Concrete.Call.Module
public import CertiLean.Source.Exported

import all CertiLean.Source.Exported
import all Lean.Compiler.LCNF.Basic

/-!
# Source runs with calls of exported Lean functions

The certificate of a caller of an extern that a Lean function implements is a theorem about the
linked program: the caller's LCNF with the calls of the extern `f` as calls of the implementation
(`Source.redirect`), and the LCNF of the implementation. This module says what that is for the LCNF
that Lean compiled, in which `f` is still called.

* `CallRel.through to c`: the call relation in which a call of `f` is the call `to f` under `c`.
* `exportedCall to P prim enter leave`: the closed calls of the compiler's own program `P` in which a
  step of an extern `f` is a call of its implementation: the least call relation that contains the
  primitive steps, the runs of the bodies of `P` and, for `to f = some target`, the calls `target` as
  calls of `f`.
* `exec_redirect`: a run of `code` in which the calls of externs go `through to` is a run of
  `redirect to code`, from the same state to the same result.
* `exportedCall_redirect`: every such closed call of `P` is a closed call of the linked program.
* `exec_redirect_closed`: every run of a body under those calls is a run of the redirected body under
  the closed calls of the linked program.
* `exec_exportCalls`: the same at `primitives.closeCalls P`, the calls that the claims of `certify`
  start from. So a theorem about all runs of the linked program is one about all runs of the
  compiler's own program in which each step of an extern is the run of the LCNF of its
  implementation (`primitives.exportCalls to P`).

All are for every runtime model, program and `to`; `Implements` is what they ask of the program. The
Clight side needs no layer of its own: the
unit defines the C function that the call names, so `lowerTranslationUnit` gives it one internal
function and no external one.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel} {to : Name → Option ResolvedCall}

/-- The call relation in which a call of `f` is the call that `to f` describes under `c`. -/
def CallRel.through (to : Name → Option ResolvedCall) (c : CallRel rt) : CallRel rt :=
  fun f vs s s' r => match to f with
    | some target => c target.function (target.arguments vs) s s' r
    | none => c f vs s s' r

/-- `redirect` on the join points of `J`. -/
def redirectJoins (to : Name → Option ResolvedCall) (J : JoinEnv) : JoinEnv :=
  fun x => (J x).map (redirectFunDecl to)

/-- Redirecting a join point keeps its identifier. -/
@[simp] theorem redirectFunDecl_fvarId (d : FunDecl .impure) :
    (redirectFunDecl to d).fvarId = d.fvarId := by
  cases d; rfl

/-- Redirecting a join point keeps its parameters. -/
@[simp] theorem redirectFunDecl_params (d : FunDecl .impure) :
    (redirectFunDecl to d).params = d.params := by
  cases d; rfl

/-- The body of a redirected join point is its redirected body. -/
@[simp] theorem redirectFunDecl_value (d : FunDecl .impure) :
    (redirectFunDecl to d).value = redirect to d.value := by
  cases d; rfl

/-- Redirecting a `cases` keeps its discriminant. -/
@[simp] theorem redirectCases_discr (cs : Cases .impure) :
    (redirectCases to cs).discr = cs.discr := by
  cases cs; rfl

/-- Redirecting the join points of `J` with `d` inserted inserts the redirected `d`. -/
theorem redirectJoins_insert (J : JoinEnv) (d : FunDecl .impure) :
    redirectJoins to (J.insert d) = (redirectJoins to J).insert (redirectFunDecl to d) := by
  funext x
  simp only [redirectJoins, JoinEnv.insert, redirectFunDecl_fvarId]
  split <;> rfl

/-- The constructor alternative found among redirected alternatives is the redirected one. -/
theorem findCtorBody?_redirect (tag : Nat) :
    ∀ alts : List (Alt .impure),
      findCtorBody? tag (redirectAltList to alts) = (findCtorBody? tag alts).map (redirect to)
  | [] => rfl
  | .ctorAlt info k _ :: alts => by
      simp only [redirectAltList, redirectAlt, findCtorBody?]
      split
      · rfl
      · exact findCtorBody?_redirect tag alts
  | .default _ :: alts => by
      simp only [redirectAltList, redirectAlt, findCtorBody?]
      exact findCtorBody?_redirect tag alts

/-- The default alternative of redirected alternatives is the redirected one. -/
theorem findDefaultBody?_redirect :
    ∀ alts : List (Alt .impure),
      findDefaultBody? (redirectAltList to alts) = (findDefaultBody? alts).map (redirect to)
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by
      simp only [redirectAltList, redirectAlt, findDefaultBody?]
      exact findDefaultBody?_redirect alts
  | .default _ :: _ => rfl

/-- Selecting an alternative commutes with `redirect`. -/
theorem selectAlt?_redirect (tag : Nat) (cs : Cases .impure) :
    selectAlt? tag (redirectCases to cs).alts.toList =
      (selectAlt? tag cs.alts.toList).map (redirect to) := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  show selectAlt? tag (redirectAltList to alts) = (selectAlt? tag alts).map (redirect to)
  unfold selectAlt?
  rw [findCtorBody?_redirect]
  cases findCtorBody? tag alts with
  | some _ => rfl
  | none => exact findDefaultBody?_redirect alts

/-- The arguments passed evaluate to the values passed. -/
theorem evalArgs_select {s : rt.State} :
    ∀ {dropped : List Bool} {as : List (Arg .impure)} {vs : List rt.Value}, EvalArgs rt s as vs →
      EvalArgs rt s (ResolvedCall.select dropped as) (ResolvedCall.select dropped vs)
  | [], _, _, h => by simpa [ResolvedCall.select] using h
  | _ :: _, _, _, .nil => by simpa [ResolvedCall.select] using .nil
  | true :: _, _, _, .cons _ t => by simpa [ResolvedCall.select] using evalArgs_select t
  | false :: _, _, _, .cons h t => by simpa [ResolvedCall.select] using .cons h (evalArgs_select t)

/-- A `let` value evaluated with its calls `through to` is the redirected value evaluated under
`c`. -/
theorem evalLet_redirect {c : CallRel rt} {s s' : rt.State} {ty : Expr} {lv : LetValue .impure}
    {v : rt.Value} :
    EvalLet (withCall rt (c.through to)) s ty lv s' v →
      EvalLet (withCall rt c) s ty (redirectValue to lv) s' v
  | .literal h => .literal h
  | .erased => .erased
  | .closureApply h1 h2 h3 =>
      .closureApply h1 (evalArgs_withCall (rt := withCall rt (c.through to)) h2) h3
  | .constructor h1 h2 =>
      .constructor (evalArgs_withCall (rt := withCall rt (c.through to)) h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply (functionName := f) (args := args) (values := values) h1 h2 => by
      have h1 := evalArgs_withCall (rt := withCall rt (c.through to)) (c := c) h1
      change CallRel.through to c f values s s' v at h2
      unfold CallRel.through at h2
      unfold redirectValue
      cases target : to f with
      | none =>
        simp only [target] at h2 ⊢
        exact .fullApply h1 h2
      | some target =>
        simp only [target] at h2 ⊢
        refine .fullApply ?_ h2
        rw [List.toList_toArray]
        exact evalArgs_select (rt := withCall rt c) h1
  | .partialApply h1 h2 =>
      .partialApply (evalArgs_withCall (rt := withCall rt (c.through to)) h1) h2
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 =>
      .reuse h1 (evalArgs_withCall (rt := withCall rt (c.through to)) h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 h2

/-- **A run of code whose extern calls go `through to` is a run of the redirected code**, from the
same state to the same result, with the redirected join points. -/
theorem exec_redirect {c : CallRel rt} : ∀ {J : JoinEnv} {s : rt.State} {code : Code .impure}
    {res : ExecResult (withCall rt (c.through to))},
    Exec (withCall rt (c.through to)) J s code res →
      Exec (withCall rt c) (redirectJoins to J) s (redirect to code)
        (ExecResult.withCall (withCall rt (c.through to)) c res)
  | _, _, _, _, .letStep hv hn => .letStep (evalLet_redirect hv) (exec_redirect hn)
  | _, _, _, _, .joinPoint hn => by
      have ih := exec_redirect hn
      rw [redirectJoins_insert] at ih
      exact .joinPoint ih
  | J, s, _, _, .jump (decl := decl) (values := values) (state' := s') (fvarId := x) hj ha hb
      hbody => by
      have hj' : redirectJoins to J x = some (redirectFunDecl to decl) := by
        simp only [redirectJoins, hj, Option.map_some]
      have hb' : bindParams (withCall rt c) (redirectFunDecl to decl).params.toList values s =
          some s' := by
        rw [redirectFunDecl_params]
        exact (bindParams_withCall (rt := rt) c _ _ _).trans
          ((bindParams_withCall (rt := rt) (c.through to) _ _ _).symm.trans hb)
      have ih := exec_redirect hbody
      rw [← redirectFunDecl_value] at ih
      exact .jump hj' (evalArgs_withCall (rt := withCall rt (c.through to)) ha) hb' ih
  | _, _, _, _, .cases (cases := cs) (body := body) hd ht hs hbody => by
      refine .cases (cases := redirectCases to cs) (body := redirect to body) ?_ ht ?_
        (exec_redirect hbody)
      · rw [redirectCases_discr]; exact hd
      · rw [selectAlt?_redirect, hs]; rfl
  | _, _, _, _, .return hv => .return hv
  | _, _, _, _, .unreachable => .unreachable
  | _, _, _, _, .objectSet h1 h2 h3 hn =>
      .objectSet h1 (evalArg_withCall (rt := withCall rt (c.through to)) h2) h3 (exec_redirect hn)
  | _, _, _, _, .usizeSet h1 h2 h3 hn => .usizeSet h1 h2 h3 (exec_redirect hn)
  | _, _, _, _, .scalarSet h1 h2 h3 hn => .scalarSet h1 h2 h3 (exec_redirect hn)
  | _, _, _, _, .setTag h1 h2 hn => .setTag h1 h2 (exec_redirect hn)
  | _, _, _, _, .increment h1 h2 hn => .increment h1 h2 (exec_redirect hn)
  | _, _, _, _, .decrement h1 h2 hn => .decrement h1 h2 (exec_redirect hn)
  | _, _, _, _, .delete h1 h2 hn => .delete h1 h2 (exec_redirect hn)

/-- The closed calls of the compiler's own program `P` in which a step of an extern is a call of its
implementation: the least call relation that contains `prim`, every terminating run of a body of `P`
(entered in the frame `enter s`, returned to the caller by `leave s`) and, for every `f` with
`to f = some target`, the calls that `target` describes as calls of `f`. -/
def exportedCall (to : Name → Option ResolvedCall) (P : List (Decl .impure)) (prim : CallRel rt)
    (enter : rt.State → rt.State) (leave : rt.State → rt.State → rt.State) : CallRel rt :=
  fun f vs s s' r => ∀ R : CallRel rt,
    (∀ f vs s s' r, prim f vs s s' r → R f vs s s' r) →
    (∀ d ∈ P, ∀ body, d.value = .code body → ∀ vs s s₀ r s₁,
        bindParams rt d.params.toList vs (enter s) = some s₀ →
        Exec (withCall rt R) .empty s₀ body (.returned r s₁) → R d.name vs s (leave s s₁) r) →
    (∀ f target, to f = some target → ∀ vs s s' r,
        R target.function (target.arguments vs) s s' r → R f vs s s' r) →
    R f vs s s' r

/-- What the linker's choice of implementations satisfies: `P` declares every implementation and no
redirected extern, and no redirected extern is a primitive of the source model. -/
structure Implements (to : Name → Option ResolvedCall) (P : List (Decl .impure)) (prim : CallRel rt) :
    Prop where
  /-- Every implementation is a declaration of `P`. -/
  declared : ∀ f target, to f = some target → ∃ d ∈ P, d.name = target.function
  /-- A declaration of `P` is not redirected. -/
  kept : ∀ d ∈ P, to d.name = none
  /-- A redirected extern has no primitive step. -/
  unmodeled : ∀ f target, to f = some target → ∀ vs s s' r, ¬ prim f vs s s' r

/-- **Every closed call of the compiler's own program, with each extern step the run of its
implementation, is a closed call of the linked program**: of the function itself, or of the
implementation when the function called is a redirected extern. -/
theorem exportedCall_redirect {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    (implements : Implements to P prim)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : exportedCall to P prim enter leave f vs s s' r) :
    CallRel.through to (closedCall (P.map (mapBody (redirect to))) prim enter leave) f vs s s' r := by
  refine h _ ?_ ?_ ?_
  · intro f vs s s' r step
    unfold CallRel.through
    cases target : to f with
    | none => exact closedCall_prim step
    | some target' => exact absurd step (implements.unmodeled f target' target vs s s' r)
  · intro d hd body hval vs s s₀ r s₁ hb he
    unfold CallRel.through
    rw [implements.kept d hd]
    exact closedCall_body (d := mapBody (redirect to) d) (List.mem_map_of_mem hd)
      (by simp [mapBody, hval]) hb (exec_redirect he)
  · intro f target found vs s s' r call
    obtain ⟨d, hd, named⟩ := implements.declared f target found
    unfold CallRel.through at call ⊢
    rw [← named, implements.kept d hd] at call
    simpa only [found, named] using call

/-- **A run of a body of the compiler's own program, with each extern step the run of its
implementation, is a run of the redirected body in the linked program**, from the same state to the
same value and state. -/
theorem exec_redirect_closed {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    (implements : Implements to P prim) {s t : rt.State} {body : Code .impure} {v : rt.Value}
    (run : Exec (withCall rt (exportedCall to P prim enter leave)) .empty s body (.returned v t)) :
    Exec (withCall rt (closedCall (P.map (mapBody (redirect to))) prim enter leave)) .empty s
      (redirect to body) (.returned v t) :=
  exec_redirect (exec_mono (rt := withCall rt (exportedCall to P prim enter leave))
    (c := CallRel.through (rt := rt) to
      (closedCall (rt := rt) (P.map (mapBody (redirect to))) prim enter leave))
    (fun _ _ _ _ _ call => exportedCall_redirect implements call) run)

end CertiLean.Source

namespace CertiLean.Runtime

open Source

/-- The primitives of `primitives` with the calls of the compiler's own program `P`, in which a step
of an extern `f`, `to f = some target`, is a call of its implementation (`Source.exportedCall`), and
with the partial applications of `Primitives.closeCalls P`. -/
def Primitives.exportCalls (to : Name → Option ResolvedCall) (P : List (Decl .impure))
    (primitives : Primitives) : Primitives :=
  { primitives.withPartialApply (GlobalInfo.ofDecls P) with
    call := exportedCall (rt := model (primitives.withPartialApply (GlobalInfo.ofDecls P))) to P
      primitives.call Source.Model.enter Source.Model.leave }

/-- **The linked program runs what the compiler's own program runs.** Every terminating run of `body`
at the calls of the compiler's own program `P`, each step of an extern the run of its implementation,
is a run of the redirected body at the calls of the linked program. -/
theorem exec_exportCalls {to : Name → Option ResolvedCall} {P : List (Decl .impure)}
    {primitives : Primitives} (implements : Implements
      (rt := model (primitives.withPartialApply (GlobalInfo.ofDecls P))) to P primitives.call)
    {s t : State} {body : Code .impure} {v : Value}
    (run : Exec (model (primitives.exportCalls to P)) .empty s body (.returned v t)) :
    Exec (model (primitives.closeCalls (P.map (mapBody (redirect to))))) .empty s
      (redirect to body) (.returned v t) := by
  unfold Primitives.closeCalls
  rw [mapBody_globals]
  exact exec_redirect_closed implements run

/-- Binding the parameters does not depend on the calls. -/
theorem bindParams_exportCalls (to : Name → Option ResolvedCall) (P : List (Decl .impure))
    (primitives : Primitives) (parameters : List (Param .impure)) (values : List Value) (s : State) :
    bindParams (model (primitives.exportCalls to P)) parameters values s =
      bindParams (model (primitives.closeCalls (P.map (mapBody (redirect to))))) parameters values
        s := by
  induction parameters generalizing values s with
  | nil => cases values <;> rfl
  | cons _ _ step => cases values with
    | nil => rfl
    | cons => exact step _ _

end CertiLean.Runtime
