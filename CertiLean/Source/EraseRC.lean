/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim

import all Lean.Compiler.LCNF.Basic

/-!
# Reference-counting erasure

Lean's default compiler pipeline inserts reference-counting instructions (`inc`, `dec`, `del`) into
impure LCNF. This module relates a recorded program with those instructions to its erasure, the
program with every `inc`, `dec` and `del` removed, which is the form `certilean_eq`, `validate` and
the guard of `Source.Guard` work on.

* `eraseRC`, `eraseRCDecl`, `Program.eraseRC`: the erasure of code, of a declaration and of a
  program. It removes `inc`, `dec` and `del` and changes nothing else.
* `ghostRC rt`: the model `rt` in which `inc`, `dec` and `del` keep the state. They still read
  their variable, as in `Exec`; nothing else changes.
* `exec_eraseRC_of_ghost`: every run of code under `ghostRC rt` is a run of its erasure under `rt`,
  with the same result, for every runtime model `rt`. `closedCall_eraseRC_of_ghost` is the same
  statement for the closed relation of a program, for every primitive relation and frame.
* `rcScoped c B`: a Boolean check that every variable `inc`, `dec` or `del` reads in `c` is bound
  (a parameter of the declaration or of an enclosing join point, or a `let` before it), with `let`
  values restricted to literals, full applications and `erased`, and no `fun`, `oset`, `uset`,
  `sset` or `setTag`.
* `exec_ghost_of_eraseRC`: the converse. If `rcScoped c B` holds, the variables of `B` are bound
  and the steps of `rt` keep bound variables bound (`LocalsGrow`), every run of the erasure under
  `rt` is a run of `c` under `ghostRC rt`. `closedCall_ghost_of_eraseRC` is the closed form on the
  concrete model `Source.Model` (`Model.localsGrow` is the instance of `LocalsGrow`).
* `sourceRunRC P f`: the closed run of `f` in `P` on `ghostRC Model.rt`. `sourceRunRC_imp` and
  `sourceRun_eraseRC_imp` relate it to `sourceRun P.eraseRC f`; `PartialCorrect.ofEraseRC` (level
  2) and `ReturnsCorrectly.ofEraseRC` (the existential form) move these claims of `Source.Claim`
  from the erasure to `P`. Total correctness is
  not stated at the source: it is about the executions of a transition system (`Claim.StepSystem`),
  and `sourceRun` and `sourceRunRC` are big-step relations.

Scope: the source model `Model.rt` steps `dec` and `del` by the concrete reference effects
(`Model.prims`, `Runtime.ReferenceDecrement`, `Runtime.DeleteObject`), but the claims here are about
`ghostRC Model.rt`, where the reference-counting instructions keep the state; they say nothing about
reference counts. Partial correctness for a default-pipeline recording is therefore partial correctness of its erasure, at
the source with reference counting treated as ghost. It is not composed with the bottom half, whose runtime counts
references; the missing link is that the Clight run of the default-pipeline output, with counted
`inc` and `dec`, refines the `ghostRC` source run on the returned value. Its parts so far are over
the concrete runtime model `Runtime.model`, not `Model.rt`: the closed calls of a counted module
step on Clight (`CountedModule.heapBoundary_of_closedCall`) and are closed calls of the erased
module with the same result (`CountedModule.eraseRC_of_closedCall`), and counted call-free code
has a `ghostRC` run with the same result (`CountErasable.ghost`); all three are compiler IR → C refinement.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean.Runtime

namespace CertiLean.Source

/-! ## The erasure -/

mutual
/-- `c` with every `inc`, `dec` and `del` removed. -/
def eraseRC : Code .impure → Code .impure
  | .let d k => .let d (eraseRC k)
  | .fun d k h => .fun d k h
  | .jp d k => .jp (eraseRCFunDecl d) (eraseRC k)
  | .jmp x args => .jmp x args
  | .cases cs => .cases (eraseRCCases cs)
  | .return x => .return x
  | .unreach ty => .unreach ty
  | .oset x i y k h => .oset x i y (eraseRC k) h
  | .uset x i y k h => .uset x i y (eraseRC k) h
  | .sset x i o y ty k h => .sset x i o y ty (eraseRC k) h
  | .setTag x t k h => .setTag x t (eraseRC k) h
  | .inc _ _ _ _ k _ => eraseRC k
  | .dec _ _ _ _ _ k _ => eraseRC k
  | .del _ k _ => eraseRC k
  termination_by structural c => c

/-- A join point with its body erased. -/
def eraseRCFunDecl : FunDecl .impure → FunDecl .impure
  | .mk x n ps ty b => .mk x n ps ty (eraseRC b)
  termination_by structural d => d

/-- A `cases` with its alternatives erased. -/
def eraseRCCases : Cases .impure → Cases .impure
  | .mk tn rty d alts => .mk tn rty d (eraseRCAlts alts)
  termination_by structural cs => cs

/-- An array of alternatives with their code erased. -/
def eraseRCAlts : Array (Alt .impure) → Array (Alt .impure)
  | ⟨alts⟩ => ⟨eraseRCAltList alts⟩
  termination_by structural alts => alts

/-- `eraseRCAlts` on a list. -/
def eraseRCAltList : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: alts => eraseRCAlt a :: eraseRCAltList alts
  termination_by structural alts => alts

/-- An alternative with its code erased. -/
def eraseRCAlt : Alt .impure → Alt .impure
  | .alt n ps k h => .alt n ps k h
  | .ctorAlt info k h => .ctorAlt info (eraseRC k) h
  | .default k => .default (eraseRC k)
  termination_by structural a => a
end

/-- A declaration with its code erased. -/
def eraseRCDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
      | .code c => .code (eraseRC c)
      | .extern e => .extern e }

/-- The erasure of every declaration of `P`. -/
def Program.eraseRC (P : Program) : Program := ⟨P.decls.map eraseRCDecl, P.prims⟩

/-- The join points of `J`, erased. -/
def eraseRCJoins (J : JoinEnv) : JoinEnv := fun x => (J x).map eraseRCFunDecl

/-- Erasing a join point keeps its identifier. -/
@[simp] theorem eraseRCFunDecl_fvarId (d : FunDecl .impure) :
    (eraseRCFunDecl d).fvarId = d.fvarId := by
  cases d; rfl

/-- Erasing a join point keeps its parameters. -/
@[simp] theorem eraseRCFunDecl_params (d : FunDecl .impure) :
    (eraseRCFunDecl d).params = d.params := by
  cases d; rfl

/-- The body of an erased join point is the erasure of its body. -/
@[simp] theorem eraseRCFunDecl_value (d : FunDecl .impure) :
    (eraseRCFunDecl d).value = eraseRC d.value := by
  cases d; rfl

/-- Erasing a `cases` keeps its discriminant. -/
@[simp] theorem eraseRCCases_discr (cs : Cases .impure) : (eraseRCCases cs).discr = cs.discr := by
  cases cs; rfl

/-- Erasing the join points of `J` with `d` inserted is inserting the erased `d` into the erased
join points of `J`. -/
theorem eraseRCJoins_insert (J : JoinEnv) (d : FunDecl .impure) :
    eraseRCJoins (J.insert d) = (eraseRCJoins J).insert (eraseRCFunDecl d) := by
  funext x
  simp only [eraseRCJoins, JoinEnv.insert, eraseRCFunDecl_fvarId]
  split <;> rfl

/-- The erasure of the empty join environment is empty. -/
theorem eraseRCJoins_empty : eraseRCJoins .empty = .empty := rfl

/-- The body that `findCtorBody? tag` finds in the erased alternatives is the erasure of the body it
finds in the alternatives. -/
theorem findCtorBody?_eraseRC (tag : Nat) :
    ∀ alts : List (Alt .impure),
      findCtorBody? tag (eraseRCAltList alts) = (findCtorBody? tag alts).map eraseRC
  | [] => rfl
  | .ctorAlt info k _ :: alts => by
      simp only [eraseRCAltList, eraseRCAlt, findCtorBody?]
      split
      · rfl
      · exact findCtorBody?_eraseRC tag alts
  | .default _ :: alts => by
      simp only [eraseRCAltList, eraseRCAlt, findCtorBody?]
      exact findCtorBody?_eraseRC tag alts

/-- The default body of the erased alternatives is the erasure of the default body. -/
theorem findDefaultBody?_eraseRC :
    ∀ alts : List (Alt .impure),
      findDefaultBody? (eraseRCAltList alts) = (findDefaultBody? alts).map eraseRC
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by
      simp only [eraseRCAltList, eraseRCAlt, findDefaultBody?]
      exact findDefaultBody?_eraseRC alts
  | .default _ :: _ => rfl

/-- Selecting an alternative commutes with the erasure. -/
theorem selectAlt?_eraseRC (tag : Nat) (cs : Cases .impure) :
    selectAlt? tag (eraseRCCases cs).alts.toList = (selectAlt? tag cs.alts.toList).map eraseRC := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  show selectAlt? tag (eraseRCAltList alts) = (selectAlt? tag alts).map eraseRC
  unfold selectAlt?
  rw [findCtorBody?_eraseRC]
  cases findCtorBody? tag alts with
  | some _ => rfl
  | none => exact findDefaultBody?_eraseRC alts

/-! ## The model with reference counting as no-ops -/

/-- `rt` with `inc`, `dec` and `del` keeping the state. -/
def ghostRC (rt : RuntimeModel) : RuntimeModel :=
  { rt with
    increment := fun _ _ _ _ s s' => s' = s
    decrement := fun _ _ _ _ _ s s' => s' = s
    delete := fun _ s s' => s' = s }

section Generic

variable {rt : RuntimeModel}

/-- A result of `ghostRC rt`, read in `rt` (the two models share values and states). -/
def _root_.CertiLean.ExecResult.ofGhost : ExecResult (ghostRC rt) → ExecResult rt
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- A result of `rt`, read in `ghostRC rt`. -/
def _root_.CertiLean.ExecResult.toGhost : ExecResult rt → ExecResult (ghostRC rt)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- An argument evaluation under `ghostRC rt` is one under `rt`. -/
theorem evalArg_ofGhost {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg (ghostRC rt) s a v → EvalArg rt s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- An argument evaluation under `rt` is one under `ghostRC rt`. -/
theorem evalArg_toGhost {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg rt s a v → EvalArg (ghostRC rt) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- An evaluation of an argument list under `ghostRC rt` is one under `rt`. -/
theorem evalArgs_ofGhost {s : rt.State} {as : List (Arg .impure)} {vs : List rt.Value} :
    EvalArgs (ghostRC rt) s as vs → EvalArgs rt s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_ofGhost h) (evalArgs_ofGhost t)

/-- An evaluation of an argument list under `rt` is one under `ghostRC rt`. -/
theorem evalArgs_toGhost {s : rt.State} {as : List (Arg .impure)} {vs : List rt.Value} :
    EvalArgs rt s as vs → EvalArgs (ghostRC rt) s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_toGhost h) (evalArgs_toGhost t)

/-- An evaluation of a `let` value under `ghostRC rt` is one under `rt`, with the same state and
value: no `let` value uses the reference-counting relations. -/
theorem evalLet_ofGhost {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value} :
    EvalLet (ghostRC rt) s ty lv s' v → EvalLet rt s ty lv s' v
  | .literal h => .literal h
  | .erased => .erased
  | .closureApply h1 h2 h3 => .closureApply h1 (evalArgs_ofGhost h2) h3
  | .constructor h1 h2 => .constructor (evalArgs_ofGhost h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply h1 h2 => .fullApply (evalArgs_ofGhost h1) h2
  | .partialApply h1 h2 => .partialApply (evalArgs_ofGhost h1) h2
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 => .reuse h1 (evalArgs_ofGhost h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 h2

/-- An evaluation of a `let` value under `rt` is one under `ghostRC rt`, with the same state and
value. -/
theorem evalLet_toGhost {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value} :
    EvalLet rt s ty lv s' v → EvalLet (ghostRC rt) s ty lv s' v
  | .literal h => .literal h
  | .erased => .erased
  | .closureApply h1 h2 h3 => .closureApply h1 (evalArgs_toGhost h2) h3
  | .constructor h1 h2 => .constructor (evalArgs_toGhost h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply h1 h2 => .fullApply (evalArgs_toGhost h1) h2
  | .partialApply h1 h2 => .partialApply (evalArgs_toGhost h1) h2
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 => .reuse h1 (evalArgs_toGhost h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 h2

/-- Parameter binding does not depend on the reference-counting relations. -/
theorem bindParams_ghostRC :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s : rt.State),
      bindParams (ghostRC rt) ps vs s = bindParams rt ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bindParams_ghostRC ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-! ## From a run with no-op reference counting to a run of the erasure -/

/-- **Erasure is sound for `ghostRC`.** Every run of `c` under `ghostRC rt` with the join points
`J` is a run of `eraseRC c` under `rt` with the erased join points, with the same result. -/
theorem exec_eraseRC_of_ghost : ∀ {J : JoinEnv} {s : rt.State} {c : Code .impure}
    {res : ExecResult (ghostRC rt)}, Exec (ghostRC rt) J s c res →
      Exec rt (eraseRCJoins J) s (eraseRC c) res.ofGhost
  | _, _, _, _, .letStep hv hn => .letStep (evalLet_ofGhost hv) (exec_eraseRC_of_ghost hn)
  | _, _, _, _, .joinPoint hn => by
      have ih := exec_eraseRC_of_ghost hn
      rw [eraseRCJoins_insert] at ih
      exact .joinPoint ih
  | J, s, _, _, .jump (decl := decl) (values := values) (state' := s') (fvarId := x) hj ha hb
      hbody => by
      have hj' : eraseRCJoins J x = some (eraseRCFunDecl decl) := by
        simp only [eraseRCJoins, hj, Option.map_some]
      have hb' : bindParams rt (eraseRCFunDecl decl).params.toList values s = some s' := by
        rw [eraseRCFunDecl_params]
        exact (bindParams_ghostRC (rt := rt) decl.params.toList values s).symm.trans hb
      have ih := exec_eraseRC_of_ghost hbody
      rw [← eraseRCFunDecl_value] at ih
      exact .jump hj' (evalArgs_ofGhost ha) hb' ih
  | _, _, _, _, .cases (cases := cs) (body := body) hd ht hs hbody => by
      refine .cases (cases := eraseRCCases cs) (body := eraseRC body) ?_ ht ?_
        (exec_eraseRC_of_ghost hbody)
      · rw [eraseRCCases_discr]; exact hd
      · rw [selectAlt?_eraseRC, hs]; rfl
  | _, _, _, _, .return hv => .return hv
  | _, _, _, _, .unreachable => .unreachable
  | _, _, _, _, .objectSet h1 h2 h3 hn =>
      .objectSet h1 (evalArg_ofGhost h2) h3 (exec_eraseRC_of_ghost hn)
  | _, _, _, _, .usizeSet h1 h2 h3 hn => .usizeSet h1 h2 h3 (exec_eraseRC_of_ghost hn)
  | _, _, _, _, .scalarSet h1 h2 h3 hn => .scalarSet h1 h2 h3 (exec_eraseRC_of_ghost hn)
  | _, _, _, _, .setTag h1 h2 hn => .setTag h1 h2 (exec_eraseRC_of_ghost hn)
  | _, _, _, _, .increment _ hinc hn => by
      have ih := exec_eraseRC_of_ghost hn; have e : _ = _ := hinc; subst e; exact ih
  | _, _, _, _, .decrement _ hdec hn => by
      have ih := exec_eraseRC_of_ghost hn; have e : _ = _ := hdec; subst e; exact ih
  | _, _, _, _, .delete _ hdel hn => by
      have ih := exec_eraseRC_of_ghost hn; have e : _ = _ := hdel; subst e; exact ih

/-- **Erasure is sound for closed calls.** Every closed call of `P` under `ghostRC rt` is a closed
call of the erased declarations under `rt`, for every primitive relation, entry and exit. -/
theorem closedCall_eraseRC_of_ghost {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall (rt := ghostRC rt) P prim enter leave f vs s s' r) :
    closedCall (rt := rt) (P.map eraseRCDecl) prim enter leave f vs s s' r := by
  refine closedCall_induction (rt := ghostRC rt)
    (T := (closedCall (rt := rt) (P.map eraseRCDecl) prim enter leave : CallRel rt))
    (fun _ _ _ _ _ hp => closedCall_prim hp) ?_ h
  intro R _ hRT d hd body hval vs s s₀ r s₁ hb he
  have he' : Exec (withCall rt R) .empty s₀ (eraseRC body) (.returned r s₁) :=
    exec_eraseRC_of_ghost (rt := withCall rt R) he
  have hval' : (eraseRCDecl d).value = .code (eraseRC body) := by
    simp only [eraseRCDecl, hval]
  refine closedCall_body (d := eraseRCDecl d) (List.mem_map_of_mem hd) hval' ?_
    (exec_mono (rt := withCall rt R) hRT he')
  exact (bindParams_ghostRC (rt := rt) d.params.toList vs (enter s)).symm.trans hb

/-! ## Scoped reference counting -/

/-- The `let` values of the scope check: literals, full applications and `erased`. -/
def letScoped : LetValue .impure → Bool
  | .lit _ | .fap .. | .erased => true
  | _ => false

mutual
/-- `rcScoped c B`: every variable that an `inc`, `dec` or `del` of `c` reads is in `B` or bound
before it in `c` (by a `let`, or as a parameter of an enclosing join point); every `let` value is a
literal, a full application or `erased`; `c` has no `fun`, `oset`, `uset`, `sset` or `setTag`. -/
def rcScoped : Code .impure → List FVarId → Bool
  | .let d k, B => letScoped d.value && rcScoped k (d.fvarId :: B)
  | .jp d k, B => rcScopedFunDecl d B && rcScoped k B
  | .jmp .., _ => true
  | .cases cs, B => rcScopedCases cs B
  | .return _, _ => true
  | .unreach _, _ => true
  | .inc x _ _ _ k _, B => B.contains x && rcScoped k B
  | .dec x _ _ _ _ k _, B => B.contains x && rcScoped k B
  | .del x k _, B => B.contains x && rcScoped k B
  | .fun .., _ | .oset .., _ | .uset .., _ | .sset .., _ | .setTag .., _ => false
  termination_by structural c _ => c

/-- `rcScoped` for the body of a join point, with its parameters bound. -/
def rcScopedFunDecl : FunDecl .impure → List FVarId → Bool
  | .mk _ _ ps _ b, B => rcScoped b (ps.toList.map (·.fvarId) ++ B)
  termination_by structural d _ => d

/-- `rcScoped` for every alternative of a `cases`. -/
def rcScopedCases : Cases .impure → List FVarId → Bool
  | .mk _ _ _ alts, B => rcScopedAlts alts B
  termination_by structural cs _ => cs

/-- `rcScoped` for an array of alternatives. -/
def rcScopedAlts : Array (Alt .impure) → List FVarId → Bool
  | ⟨alts⟩, B => rcScopedAltList alts B
  termination_by structural alts _ => alts

/-- `rcScopedAlts` on a list. -/
def rcScopedAltList : List (Alt .impure) → List FVarId → Bool
  | [], _ => true
  | a :: alts, B => rcScopedAlt a B && rcScopedAltList alts B
  termination_by structural alts _ => alts

/-- `rcScoped` for one alternative; the pure form `alt` fails. -/
def rcScopedAlt : Alt .impure → List FVarId → Bool
  | .alt .., _ => false
  | .ctorAlt _ k _, B => rcScoped k B
  | .default k, B => rcScoped k B
  termination_by structural a _ => a
end

/-- Every declaration of `P` with code passes `rcScoped` with its parameters. -/
def Program.rcScopedDecls (P : Program) : Bool :=
  P.decls.all fun d => match d.value with
    | .code b => rcScoped b (d.params.toList.map (·.fvarId))
    | .extern _ => true

/-- If `P` passes `rcScopedDecls`, the body of every declaration of `P` with code passes `rcScoped`
with its parameters. -/
theorem Program.rcScopedDecls_sound {P : Program} (h : P.rcScopedDecls = true) :
    ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      rcScoped body (d.params.toList.map (·.fvarId)) = true := by
  intro d hd body hv
  have := List.all_eq_true.1 h d hd
  rw [hv] at this
  exact this

/-- The body that `findCtorBody? tag` finds in alternatives that pass `rcScopedAltList` with `B`
passes `rcScoped` with `B`. -/
theorem rcScoped_of_findCtorBody? {B : List FVarId} {tag : Nat} :
    ∀ {alts : List (Alt .impure)} {body : Code .impure}, rcScopedAltList alts B = true →
      findCtorBody? tag alts = some body → rcScoped body B = true
  | [], _, _, h => by cases h
  | .ctorAlt info k _ :: alts, body, hs, h => by
      simp only [rcScopedAltList, rcScopedAlt, Bool.and_eq_true] at hs
      simp only [findCtorBody?] at h
      split at h
      · cases h; exact hs.1
      · exact rcScoped_of_findCtorBody? hs.2 h
  | .default _ :: alts, body, hs, h => by
      simp only [rcScopedAltList, Bool.and_eq_true] at hs
      simp only [findCtorBody?] at h
      exact rcScoped_of_findCtorBody? hs.2 h

/-- The default body of alternatives that pass `rcScopedAltList` with `B` passes `rcScoped` with
`B`. -/
theorem rcScoped_of_findDefaultBody? {B : List FVarId} :
    ∀ {alts : List (Alt .impure)} {body : Code .impure}, rcScopedAltList alts B = true →
      findDefaultBody? alts = some body → rcScoped body B = true
  | [], _, _, h => by cases h
  | .ctorAlt _ _ _ :: alts, body, hs, h => by
      simp only [rcScopedAltList, Bool.and_eq_true] at hs
      simp only [findDefaultBody?] at h
      exact rcScoped_of_findDefaultBody? hs.2 h
  | .default k :: alts, body, hs, h => by
      simp only [rcScopedAltList, rcScopedAlt, Bool.and_eq_true] at hs
      simp only [findDefaultBody?, Option.some.injEq] at h
      subst h; exact hs.1

/-- The alternative a scoped `cases` selects is scoped. -/
theorem rcScoped_of_selectAlt? {B : List FVarId} {tag : Nat} {cs : Cases .impure}
    {body : Code .impure} (hs : rcScopedCases cs B = true)
    (h : selectAlt? tag cs.alts.toList = some body) : rcScoped body B = true := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  have hs' : rcScopedAltList alts B = true := hs
  change selectAlt? tag alts = some body at h
  unfold selectAlt? at h
  split at h
  · next code hc => cases h; exact rcScoped_of_findCtorBody? hs' hc
  · exact rcScoped_of_findDefaultBody? hs' h

/-! ## From a run of the erasure back to a run with no-op reference counting -/

/-- Every variable of `B` is bound in `s`. -/
def Readable (rt : RuntimeModel) (B : List FVarId) (s : rt.State) : Prop :=
  ∀ y ∈ B, (rt.read s y).isSome

/-- Every variable bound in `s` is bound in `s'`. -/
def ReadsKept (rt : RuntimeModel) (s s' : rt.State) : Prop :=
  ∀ y, (rt.read s y).isSome → (rt.read s' y).isSome

/-- `ReadsKept` is reflexive. -/
theorem ReadsKept.refl (s : rt.State) : ReadsKept rt s s := fun _ h => h

/-- `ReadsKept` is transitive. -/
theorem ReadsKept.trans {s₁ s₂ s₃ : rt.State} (h₁ : ReadsKept rt s₁ s₂) (h₂ : ReadsKept rt s₂ s₃) :
    ReadsKept rt s₁ s₃ := fun y h => h₂ y (h₁ y h)

/-- If the variables of `B` are bound in `s` and `ReadsKept rt s s'`, they are bound in `s'`. -/
theorem Readable.mono {B : List FVarId} {s s' : rt.State} (hk : ReadsKept rt s s')
    (h : Readable rt B s) : Readable rt B s' := fun y hy => hk y (h y hy)

/-- The steps of `rt` that scoped code takes keep bound variables bound, and a written variable is
bound. -/
structure LocalsGrow (rt : RuntimeModel) : Prop where
  write : ∀ s x v, ReadsKept rt s (rt.write s x v)
  write_self : ∀ s x v, (rt.read (rt.write s x v) x).isSome
  literal : ∀ l s s' v, rt.literal l s s' v → ReadsKept rt s s'
  call : ∀ f vs s s' v, rt.call f vs s s' v → ReadsKept rt s s'

/-- The join points of `J` are scoped: each body passes `rcScoped` with its parameters and
variables bound in `s`. -/
def ScopedJoins (rt : RuntimeModel) (J : JoinEnv) (s : rt.State) : Prop :=
  ∀ x decl, J x = some decl → ∃ B, Readable rt B s ∧ rcScopedFunDecl decl B = true

/-- `ScopedJoins` passes from `s` to `s'` when `ReadsKept rt s s'`. -/
theorem ScopedJoins.mono {J : JoinEnv} {s s' : rt.State} (hk : ReadsKept rt s s')
    (h : ScopedJoins rt J s) : ScopedJoins rt J s' := fun x decl hx =>
  let ⟨B, hr, hs⟩ := h x decl hx
  ⟨B, hr.mono hk, hs⟩

/-- Under `LocalsGrow rt`, a successful `bindParams` keeps bound variables bound and binds every
parameter. -/
theorem bindParams_readable (hg : LocalsGrow rt) :
    ∀ {ps : List (Param .impure)} {vs : List rt.Value} {s s' : rt.State},
      bindParams rt ps vs s = some s' → ReadsKept rt s s' ∧ Readable rt (ps.map (·.fvarId)) s'
  | [], [], s, s', h => by
      cases h; exact ⟨ReadsKept.refl s, fun _ hy => by cases hy⟩
  | p :: ps, v :: vs, s, s', h => by
      have ⟨hk, hr⟩ := bindParams_readable hg (ps := ps) (vs := vs) h
      refine ⟨(hg.write s p.fvarId v).trans hk, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hk _ (hg.write_self s p.fvarId v)
      · exact hr y hy
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

/-- Under `LocalsGrow rt`, the evaluation of a `let` value that passes `letScoped` (a literal, a
full application or `erased`) keeps bound variables bound. -/
theorem evalLet_readsKept (hg : LocalsGrow rt) {s s' : rt.State} {ty : Expr}
    {lv : LetValue .impure} {v : rt.Value} (hl : letScoped lv = true)
    (h : EvalLet rt s ty lv s' v) : ReadsKept rt s s' := by
  cases h with
  | literal h => exact hg.literal _ _ _ _ h
  | erased => exact ReadsKept.refl _
  | fullApply _ h => exact hg.call _ _ _ _ _ h
  | _ => simp [letScoped] at hl

/-- `c` is not an `inc`, `dec` or `del`. -/
def NotRC : Code .impure → Prop
  | .inc .. | .dec .. | .del .. => False
  | _ => True

/-- The reference-counting prefix of scoped code with its variables bound: a run of what follows
it under `ghostRC rt` is a run of the code. -/
theorem ghost_prefix {J : JoinEnv} {s : rt.State} {res : ExecResult (ghostRC rt)} {B : List FVarId}
    (hr : Readable rt B s) {c' : Code .impure}
    (H : ∀ c₀, NotRC c₀ → eraseRC c₀ = c' → rcScoped c₀ B = true → Exec (ghostRC rt) J s c₀ res) :
    ∀ c, eraseRC c = c' → rcScoped c B = true → Exec (ghostRC rt) J s c res
  | .inc x _ _ _ k _, he, hs => by
      simp only [rcScoped, Bool.and_eq_true, List.contains_iff_mem] at hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr x hs.1)
      exact .increment hv rfl (ghost_prefix hr H k he hs.2)
  | .dec x _ _ _ _ k _, he, hs => by
      simp only [rcScoped, Bool.and_eq_true, List.contains_iff_mem] at hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr x hs.1)
      exact .decrement hv rfl (ghost_prefix hr H k he hs.2)
  | .del x k _, he, hs => by
      simp only [rcScoped, Bool.and_eq_true, List.contains_iff_mem] at hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr x hs.1)
      exact .delete hv rfl (ghost_prefix hr H k he hs.2)
  | .let .., he, hs => H _ trivial he hs
  | .fun .., he, hs => H _ trivial he hs
  | .jp .., he, hs => H _ trivial he hs
  | .jmp .., he, hs => H _ trivial he hs
  | .cases .., he, hs => H _ trivial he hs
  | .return .., he, hs => H _ trivial he hs
  | .unreach .., he, hs => H _ trivial he hs
  | .oset .., he, hs => H _ trivial he hs
  | .uset .., he, hs => H _ trivial he hs
  | .sset .., he, hs => H _ trivial he hs
  | .setTag .., he, hs => H _ trivial he hs
  termination_by structural c => c

/-- Inversion of the erasure of code that is not reference counting, and of the scope check. -/
macro "erase_rc_inv " c:ident hn:ident he:ident hs:ident : tactic =>
  `(tactic| (cases $c:ident <;>
    (try exact absurd $hn:ident id) <;>
    (try simp only [eraseRC, reduceCtorEq] at $he:ident) <;>
    (try simp only [rcScoped, reduceCtorEq, Bool.false_eq_true, Bool.and_eq_true] at $hs:ident)))

/-- **Erasure is complete for `ghostRC`.** If `rcScoped c B` holds, the variables of `B` are bound
in `s`, the join points `J` are scoped and the steps of `rt` keep bound variables bound, every run
of `eraseRC c` under `rt` with the erased join points is a run of `c` under `ghostRC rt` with the
same result. -/
theorem exec_ghost_of_eraseRC (hg : LocalsGrow rt) {J' : JoinEnv} {s : rt.State}
    {c' : Code .impure} {res : ExecResult rt} (h : Exec rt J' s c' res) :
    ∀ {J : JoinEnv} {B : List FVarId} {c : Code .impure}, J' = eraseRCJoins J → eraseRC c = c' →
      rcScoped c B = true → Readable rt B s → ScopedJoins rt J s →
        Exec (ghostRC rt) J s c res.toGhost := by
  induction h with
  | @letStep s s₁ v J' next res decl hv _ ih =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      obtain ⟨rfl, rfl⟩ := he
      have hk := evalLet_readsKept hg hs.1 hv
      have hk' := hk.trans (hg.write s₁ decl.fvarId v)
      refine .letStep (evalLet_toGhost hv) (ih hJ rfl hs.2 ?_ (hj.mono hk'))
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hg.write_self s₁ _ v
      · exact hk' y (hr y hy)
  | @joinPoint s next res J' decl' _ ih =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      rename_i decl k
      obtain ⟨rfl, rfl⟩ := he
      refine .joinPoint (ih (by rw [hJ, eraseRCJoins_insert]) rfl hs.2 hr ?_)
      intro x d hx
      simp only [JoinEnv.insert] at hx
      split at hx
      · cases hx; exact ⟨B, hr, hs.1⟩
      · exact hj x d hx
  | @jump J' decl' s vs s' res x args hjoin ha hb _ ih =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      obtain ⟨rfl, rfl⟩ := he
      rw [hJ] at hjoin
      simp only [eraseRCJoins, Option.map_eq_some_iff] at hjoin
      obtain ⟨decl, hx, rfl⟩ := hjoin
      obtain ⟨B₀, hr₀, hs₀⟩ := hj _ _ hx
      rw [eraseRCFunDecl_params] at hb
      have ⟨hk, hp⟩ := bindParams_readable hg hb
      obtain ⟨fx, fn, ps, ty, b⟩ := decl
      refine .jump hx (evalArgs_toGhost ha) ((bindParams_ghostRC _ _ _).trans hb)
        (ih hJ rfl hs₀ ?_ (hj.mono hk))
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hp y hy
      · exact hk y (hr₀ y hy)
  | @cases s discr tag body' J' res cs' hd ht hsel _ ih =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      rename_i cs
      have he := Code.cases.inj he
      subst he
      rw [selectAlt?_eraseRC, Option.map_eq_some_iff] at hsel
      obtain ⟨body, hsel, rfl⟩ := hsel
      rw [eraseRCCases_discr] at hd
      exact .cases hd ht hsel (ih hJ rfl (rcScoped_of_selectAlt? hs hsel) hr hj)
  | «return» hv =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      have he := Code.return.inj he
      subst he
      exact .return hv
  | unreachable =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
      have he := Code.unreach.inj he
      subst he
      exact .unreachable
  | objectSet =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | usizeSet =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | scalarSet =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | setTag =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | increment =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | decrement =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs
  | delete =>
      intro J B c hJ he hs hr hj
      refine ghost_prefix hr (fun c₀ hn he hs => ?_) c he hs
      erase_rc_inv c₀ hn he hs

end Generic

/-! ## The concrete model -/

namespace Model

/-- A literal of the concrete model keeps the locals. -/
theorem literal_locals {l : LitValue} {s s' : State} {v : Value} (h : rt.literal l s s' v) :
    State.locals s' = State.locals s := by
  have h := literal?_iff.2 h
  cases l <;> simp only [literal?] at h <;>
    have h := congrArg (fun p : State × Value => State.locals p.1) (Option.some.inj h)
  case nat => exact h.symm.trans (natResult?_locals s _)
  all_goals exact h.symm

/-- **The instance of `LocalsGrow`.** The concrete model with a call relation that keeps the
caller's locals keeps bound variables bound. -/
theorem localsGrow (R : CallRel rt)
    (hR : ∀ f vs s s' v, R f vs s s' v → State.locals s' = State.locals s) :
    LocalsGrow (withCall rt R) where
  write s x v y h := by
    show (State.read (State.write s x v) y).isSome
    simp only [State.read, State.write]
    split
    · rfl
    · exact h
  write_self s x v := by
    show (State.read (State.write s x v) x).isSome
    simp [State.read, State.write, Option.isSome]
  literal l s s' v h y hy := by
    show (State.locals s' y).isSome
    rw [literal_locals h]; exact hy
  call f vs s s' v h y hy := by
    show (State.locals s' y).isSome
    rw [hR f vs s s' v h]; exact hy

/-- **Erasure is complete for closed calls on the concrete model.** If every declaration of `P`
passes `rcScoped` with its parameters, every closed call of the erased declarations on `Model.rt`
is a closed call of `P` on `ghostRC Model.rt`. -/
theorem closedCall_ghost_of_eraseRC {P : List (Decl .impure)}
    (hP : ∀ d ∈ P, ∀ body, d.value = .code body →
      rcScoped body (d.params.toList.map (·.fvarId)) = true)
    {f : Name} {vs : List Value} {s s' : State} {r : Value}
    (h : closedCall (P.map eraseRCDecl) prim enter leave f vs s s' r) :
    closedCall (rt := ghostRC rt) P prim enter leave f vs s s' r := by
  refine closedCall_induction (rt := rt)
    (T := (closedCall (rt := ghostRC rt) P prim enter leave : CallRel rt))
    (fun _ _ _ _ _ hp => closedCall_prim hp) ?_ h
  intro R hRc hRT d' hd' body' hval' vs s s₀ r s₁ hb he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  have hcode : ∃ body, d.value = .code body ∧ eraseRC body = body' := by
    revert hval'
    simp only [eraseRCDecl]
    split
    · next c hc => intro h; cases h; exact ⟨c, hc, rfl⟩
    · intro h; cases h
  obtain ⟨body, hval, rfl⟩ := hcode
  have hg : LocalsGrow (withCall rt R) :=
    localsGrow R fun _ _ _ _ _ h => closedCall_locals (hRc _ _ _ _ _ h)
  have hb₀ : bindParams (withCall rt R) d.params.toList vs (enter s) = some s₀ :=
    (bindParams_withCall R _ _ _).trans hb
  have hr := (bindParams_readable hg hb₀).2
  have he' : Exec (withCall (ghostRC rt) R) .empty s₀ body (.returned r s₁) :=
    exec_ghost_of_eraseRC (rt := withCall rt R) hg he (J := .empty) rfl rfl (hP d hd body hval) hr
      fun _ _ h => by cases h
  exact closedCall_body hd hval ((bindParams_ghostRC _ _ _).trans hb)
    (exec_mono (rt := withCall (ghostRC rt) R) hRT he')

end Model

/-! ## The kinds of proof -/

namespace Claim

open Model

variable {A B : Type}

/-- The closed run of the declaration named `f` of `P` on `ghostRC Model.rt`, the concrete model
in which `inc`, `dec` and `del` keep the state: from the call `x` it ends in the state `y.1` with
the result `y.2`. -/
def sourceRunRC (P : Program) (f : Name) (x : SourceCall) (y : State × Value) : Prop :=
  closedCall (rt := ghostRC Model.rt) P.decls Model.prim Model.enter Model.leave f x.args x.state
    y.1 y.2

/-- Every run of `P` with no-op reference counting is a run of its erasure. -/
theorem sourceRunRC_imp {P : Program} {f : Name} {x : SourceCall} {y : State × Value}
    (h : sourceRunRC P f x y) : sourceRun P.eraseRC f x y :=
  closedCall_eraseRC_of_ghost h

/-- If `P` passes `rcScopedDecls`, every run of its erasure is a run of `P` with no-op reference
counting. -/
theorem sourceRun_eraseRC_imp {P : Program} (hP : P.rcScopedDecls = true) {f : Name}
    {x : SourceCall} {y : State × Value} (h : sourceRun P.eraseRC f x y) : sourceRunRC P f x y :=
  Model.closedCall_ghost_of_eraseRC (Program.rcScopedDecls_sound hP) h

variable {I : Inputs A SourceCall} {O : Outputs SourceCall B (State × Value)}

/-- Partial correctness moves from the erasure of `P` to `P` with no-op reference counting. -/
theorem PartialCorrect.ofEraseRC {P : Program} {f : Name} {g : A → B}
    (h : PartialCorrect (sourceRun P.eraseRC f) I O g) : PartialCorrect (sourceRunRC P f) I O g :=
  fun a x hx y hy => h a x hx y (sourceRunRC_imp hy)

/-- The existential form moves from the erasure of `P` to `P` with no-op reference counting, when
`P` passes `rcScopedDecls`. -/
theorem ReturnsCorrectly.ofEraseRC {P : Program} (hP : P.rcScopedDecls = true) {f : Name}
    {g : A → B} (h : ReturnsCorrectly (sourceRun P.eraseRC f) I O g) :
    ReturnsCorrectly (sourceRunRC P f) I O g :=
  fun a x hx => let ⟨y, hy, ho⟩ := h a x hx; ⟨y, sourceRun_eraseRC_imp hP hy, ho⟩

end Claim

end CertiLean.Source
