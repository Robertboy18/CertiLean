/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Inversion
public import CertiLean.Source.Model

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic

/-!
# Readback: a denotation of impure LCNF and its adequacy

`denote σ c J s` is the result of the impure code `c` from the state `s` of a runtime model `rt`,
as a partial function: `some (r, s')` when `c` returns `r` in the state `s'`. It interprets `let`
of a literal or of a full application, `cases`, `return`, join-point declarations and jumps (the
fragment of `Source.CodeInFragment`), and `let` of an erased value, a constructor or a boxing.
Other forms yield `none`. Callees, literals, constructors and boxings are open: they are the fields of
`Summaries`, parameters of the denotation; the constructors and boxings answer nothing by default,
and each carries its proof that it answers only steps of `rt`. A join point is a
local function, the closure of its body over the join points of its definition site (`JoinDen`).
The denotation is structural on the code; it uses no fuel. It is defined from the code and `rt`
alone, independently of any specification.

* `denote_sound`: every `some` result of `denote` is a run of `Exec`, when the summaries answer
  only literal steps of `rt` and calls of a call relation `c`.
* `denote_complete`: every run of `Exec` in the fragment, with lexically scoped join points
  (`JoinScoped`), is a result of `denote`, for a family of summaries `σ m` that eventually
  answers every literal step and every call of `c`.
* `closedSummaries P base enter leave n`: the summaries of a closed program at fuel `n`. A call
  is answered by `base` (the primitives), or by the denotation of the body of the declaration of
  that name with the summaries at fuel `n - 1`. Fuel appears here only, where recursion
  requires it.
* `closedCall_iff`: the adequacy theorem. A call of the closed relation `Source.closedCall` is
  exactly a call that `closedSummaries` answers at some fuel. The proof is one induction over
  closed calls (`closedCall_induction`) for one direction and one induction on fuel for the
  other, both through `denote_sound` and `denote_complete`.
* `semCall c`: the fuel-free semantic summary of a call relation `c`, the unique result of `c`
  when it has one (`semCall_eq_some_iff`, for a deterministic `c`). `semCall_closedCall` is the
  fixed-point equation of the closed relation: `semCall` answers a primitive by `base` and a
  declaration by the denotation of its body with `semCall` itself as callee summary. Recursive
  calls are then proved by induction on the arguments, with no fuel.

Proof scope: these are statements about the source semantics (`Source.closedCall`), the top half
of the RC-free model of `Source.DropRC`; nothing here is about the emitted C.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source.Readback

variable {rt : RuntimeModel}

/-- Open summaries: the steps that the denotation does not interpret itself. `literal l s` is the
post-state and value of the literal `l` from `s`, and `call f vs s` the post-state and result of a
full application of `f` to `vs` from `s`, both partial. `ctor info vs s` and `box ty v s` are the
post-state and value of a constructor allocation and of a boxing, each with its proof that it
answers only steps of `rt`; by default they answer nothing. -/
structure Summaries (rt : RuntimeModel) where
  literal : LitValue → rt.State → Option (rt.State × rt.Value)
  call : Name → List rt.Value → rt.State → Option (rt.State × rt.Value)
  /-- The post-state and value of the allocation of a constructor `info` with the fields `vs`. -/
  ctor : CtorInfo → List rt.Value → rt.State → Option (rt.State × rt.Value) := fun _ _ _ => none
  /-- `ctor` answers only constructor allocations of `rt`. -/
  ctor_sound : ∀ info vs s s' v, ctor info vs s = some (s', v) → rt.allocCtor info vs s s' v := by
    intro _ _ _ _ _ h; nomatch h
  /-- The post-state and value of boxing the value `v` of the type `ty`. -/
  box : Expr → rt.Value → rt.State → Option (rt.State × rt.Value) := fun _ _ _ => none
  /-- `box` answers only boxings of `rt`. -/
  box_sound : ∀ ty v s s' r, box ty v s = some (s', r) → rt.box ty v s s' r := by
    intro _ _ _ _ _ h; nomatch h

/-- The value of an impure argument: the erased value, or the value of a local. -/
def evalArg? (rt : RuntimeModel) (s : rt.State) : Arg .impure → Option rt.Value
  | .erased => some rt.erased
  | .fvar x => rt.read s x

/-- The values of a list of impure arguments, when every one has a value. -/
def evalArgs? (rt : RuntimeModel) (s : rt.State) : List (Arg .impure) → Option (List rt.Value)
  | [] => some []
  | a :: as =>
    match evalArg? rt s a, evalArgs? rt s as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The post-state and value of a `let` value: a literal by `σ.literal`, a full application by
`σ.call` on the argument values, a constructor by `σ.ctor` on the argument values, a boxing by
`σ.box` on the value of the local, an erased binding by `rt.erased` without changing the state,
and every other form by `none`. -/
def evalLet? (σ : Summaries rt) (s : rt.State) : LetValue .impure → Option (rt.State × rt.Value)
  | .lit l => σ.literal l s
  | .fap f args _ =>
    match evalArgs? rt s args.toList with
    | some vs => σ.call f vs s
    | none => none
  | .ctor info args _ =>
    match evalArgs? rt s args.toList with
    | some vs => σ.ctor info vs s
    | none => none
  | .box ty x _ =>
    match rt.read s x with
    | some v => σ.box ty v s
    | none => none
  | .erased => some (s, rt.erased)
  | .fvar .. | .oproj .. | .uproj .. | .sproj .. | .pap .. | .reset ..
  | .reuse .. | .unbox .. | .isShared .. => none

/-- A join-point denotation: the join points in scope as functions from argument values and the
state at the jump to the result. -/
abbrev JoinDen (rt : RuntimeModel) :=
  FVarId → Option (List rt.Value → rt.State → Option (rt.Value × rt.State))

/-- No join points. -/
def JoinDen.empty : JoinDen rt := fun _ => none

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `J` with the join point `x` denoted by `g`. The variables are compared by the UTF-8 bytes of their names
(`EmitC.Utf8.FVarId.bytesBEq`). -/
def JoinDen.insert (J : JoinDen rt) (x : FVarId)
    (g : List rt.Value → rt.State → Option (rt.Value × rt.State)) : JoinDen rt :=
  fun y => if y == x then some g else J y

end ByteComparisons

mutual
/-- The denotation of impure code: `some (r, s')` when the code returns `r` in the state `s'`.
`let` evaluates its value with the summaries `σ`; `jp` binds the closure of its body over the
join points `J` of the definition site, with the parameters bound by `bindParams`; `jmp` applies
that closure to the argument values; `cases` reads the discriminant, takes its tag and denotes the
alternative `selectAlt?` picks (`denote_cases`); `return` reads its variable. The forms outside
the fragment denote `none`. -/
def denote (σ : Summaries rt) : Code .impure → JoinDen rt → rt.State → Option (rt.Value × rt.State)
  | .let d k, J, s =>
    match evalLet? σ s d.value with
    | some (s', v) => denote σ k J (rt.write s' d.fvarId v)
    | none => none
  | .jp (.mk x _ ps _ b) k, J, s =>
    denote σ k (J.insert x fun vs s' =>
      match bindParams rt ps.toList vs s' with
      | some s₀ => denote σ b J s₀
      | none => none) s
  | .jmp x args, J, s =>
    match J x, evalArgs? rt s args.toList with
    | some g, some vs => g vs s
    | _, _ => none
  | .cases ⟨_, _, d, alts⟩, J, s =>
    match rt.read s d with
    | some v =>
      match rt.tag v s with
      | some t =>
        match denoteAlts σ t alts J s with
        | (some r, _) => r
        | (none, some r) => r
        | (none, none) => none
      | none => none
    | none => none
  | .return x, _, s =>
    match rt.read s x with
    | some v => some (v, s)
    | none => none
  | .fun .., _, _ | .unreach .., _, _ | .oset .., _, _ | .uset .., _, _ | .sset .., _, _
  | .setTag .., _, _ | .inc .., _, _ | .dec .., _, _ | .del .., _, _ => none
  termination_by structural c _ _ => c

/-- The alternatives of a `cases` on the tag `t`: the denotation of the first constructor
alternative for `t` and of the first default alternative, each when there is one. -/
def denoteAlts (σ : Summaries rt) (t : Nat) :
    Array (Alt .impure) → JoinDen rt → rt.State →
      Option (Option (rt.Value × rt.State)) × Option (Option (rt.Value × rt.State))
  | ⟨alts⟩, J, s => denoteAltList σ t alts J s
  termination_by structural alts _ _ => alts

/-- `denoteAlts` on a list of alternatives. -/
def denoteAltList (σ : Summaries rt) (t : Nat) :
    List (Alt .impure) → JoinDen rt → rt.State →
      Option (Option (rt.Value × rt.State)) × Option (Option (rt.Value × rt.State))
  | [], _, _ => (none, none)
  | a :: alts, J, s =>
    ((denoteAlt σ t a J s).1.or (denoteAltList σ t alts J s).1,
      (denoteAlt σ t a J s).2.or (denoteAltList σ t alts J s).2)
  termination_by structural alts _ _ => alts

/-- `denoteAlts` on one alternative. -/
def denoteAlt (σ : Summaries rt) (t : Nat) :
    Alt .impure → JoinDen rt → rt.State →
      Option (Option (rt.Value × rt.State)) × Option (Option (rt.Value × rt.State))
  | .alt .., _, _ => (none, none)
  | .ctorAlt info k _, J, s => (if info.cidx = t then some (denote σ k J s) else none, none)
  | .default k, J, s => (none, some (denote σ k J s))
  termination_by structural alt _ _ => alt
end

/-! ## Equations -/

section Equations

variable (σ : Summaries rt) (J : JoinDen rt) (s : rt.State)

/-- `denote` on `let`. -/
theorem denote_let (d : LetDecl .impure) (k : Code .impure) :
    denote σ (.let d k) J s =
      (evalLet? σ s d.value).bind fun p => denote σ k J (rt.write p.1 d.fvarId p.2) := by
  simp only [denote]
  cases evalLet? σ s d.value <;> rfl

/-- `denote` on a join-point declaration. -/
theorem denote_jp (x : FVarId) (n : Name) (ps : Array (Param .impure)) (ty : Expr)
    (b k : Code .impure) :
    denote σ (.jp (.mk x n ps ty b) k) J s =
      denote σ k (J.insert x fun vs s' => (bindParams rt ps.toList vs s').bind (denote σ b J))
        s := by
  simp only [denote]
  congr
  funext vs s'
  cases bindParams rt ps.toList vs s' <;> rfl

/-- `denote` on a jump. -/
theorem denote_jmp (x : FVarId) (args : Array (Arg .impure)) :
    denote σ (.jmp x args) J s = (J x).bind fun g => (evalArgs? rt s args.toList).bind (g · s) := by
  simp only [denote]
  cases J x <;> cases evalArgs? rt s args.toList <;> rfl

/-- `denote` on `return`. -/
theorem denote_return (x : FVarId) :
    denote σ (.return x) J s = (rt.read s x).map (·, s) := by
  simp only [denote]
  cases rt.read s x <;> rfl

/-- `denoteAltList` is the denotation of the bodies `findCtorBody?` and `findDefaultBody?` pick. -/
theorem denoteAltList_eq (t : Nat) :
    ∀ alts : List (Alt .impure), denoteAltList σ t alts J s =
      ((findCtorBody? t alts).map (denote σ · J s), (findDefaultBody? alts).map (denote σ · J s))
  | [] => rfl
  | .alt _ _ _ h :: _ => nomatch h
  | .ctorAlt info k _ :: alts => by
    have ih := denoteAltList_eq t alts
    simp only [denoteAltList, denoteAlt, findCtorBody?, findDefaultBody?, ih]
    by_cases hc : info.cidx = t <;> simp [hc]
  | .default k :: alts => by
    have ih := denoteAltList_eq t alts
    simp only [denoteAltList, denoteAlt, findCtorBody?, findDefaultBody?, ih]
    simp

/-- `denote` on `cases`: read the discriminant, take its tag and denote the alternative that
`selectAlt?` picks. -/
theorem denote_cases (tn : Name) (ty : Expr) (d : FVarId) (alts : Array (Alt .impure)) :
    denote σ (.cases ⟨tn, ty, d, alts⟩) J s =
      (rt.read s d).bind fun v => (rt.tag v s).bind fun t =>
        (selectAlt? t alts.toList).bind fun b => denote σ b J s := by
  obtain ⟨alts⟩ := alts
  simp only [denote, denoteAlts, denoteAltList_eq]
  cases h₁ : rt.read s d with
  | none => simp
  | some v =>
    cases h₂ : rt.tag v s with
    | none => simp [h₂]
    | some t =>
      cases h₃ : findCtorBody? t alts <;> cases h₄ : findDefaultBody? alts <;>
        simp [h₂, h₃, h₄, selectAlt?]

end Equations

/-! ## Arguments and `let` values -/

/-- `evalArgs?` computes `EvalArgs`. -/
theorem evalArgs?_sound {s : rt.State} :
    ∀ {as : List (Arg .impure)} {vs : List rt.Value}, evalArgs? rt s as = some vs →
      EvalArgs rt s as vs
  | [], vs, h => by cases h; exact .nil
  | a :: as, vs, h => by
    simp only [evalArgs?] at h
    cases ha : evalArg? rt s a with
    | none => simp [ha] at h
    | some v =>
      cases has : evalArgs? rt s as with
      | none => simp [ha, has] at h
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at h
        subst h
        refine .cons ?_ (evalArgs?_sound has)
        cases a with
        | erased => cases ha; exact .erased
        | fvar x => exact .fvar ha
        | type _ h => cases h

/-- Every `EvalArgs` derivation is computed by `evalArgs?`. -/
theorem evalArgs?_of_evalArgs {s : rt.State} {as : List (Arg .impure)} {vs : List rt.Value}
    (h : EvalArgs rt s as vs) : evalArgs? rt s as = some vs := by
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    cases ha with
    | erased => simp only [evalArgs?, evalArg?, ih]
    | fvar hx => simp only [evalArgs?, evalArg?, ih, hx]

/-- Every `EvalArgs` derivation, in `rt` with any call relation, is computed by `evalArgs?`. -/
theorem evalArgs?_complete {c : CallRel rt} {s : rt.State} {as : List (Arg .impure)}
    {vs : List rt.Value} (h : EvalArgs (withCall rt c) s as vs) : evalArgs? rt s as = some vs :=
  evalArgs?_of_evalArgs (rt := rt) (evalArgs_withCall (rt := withCall rt c) (c := rt.call) h)

/-- A `let` value that `evalLet?` evaluates is an `EvalLet` step of `withCall rt c`, when the
summaries answer only literal steps of `rt` and calls of `c` (constructors and boxings by
`Summaries.ctor_sound` and `Summaries.box_sound`). -/
theorem evalLet?_sound {σ : Summaries rt} {c : CallRel rt}
    (hlit : ∀ l s s' v, σ.literal l s = some (s', v) → rt.literal l s s' v)
    (hcall : ∀ f vs s s' v, σ.call f vs s = some (s', v) → c f vs s s' v)
    {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value}
    (h : evalLet? σ s lv = some (s', v)) : EvalLet (withCall rt c) s ty lv s' v := by
  cases lv with
  | erased =>
    -- Erasure returns the model's distinguished value and preserves the state.
    cases h
    exact .erased
  | lit l => exact .literal (hlit _ _ _ _ h)
  | fap f args _ =>
    simp only [evalLet?] at h
    cases ha : evalArgs? rt s args.toList with
    | none => simp [ha] at h
    | some vs =>
      simp only [ha] at h
      exact .fullApply (evalArgs_withCall (evalArgs?_sound ha)) (hcall _ _ _ _ _ h)
  | ctor info args _ =>
    simp only [evalLet?] at h
    cases ha : evalArgs? rt s args.toList with
    | none => simp [ha] at h
    | some vs =>
      simp only [ha] at h
      exact .constructor (evalArgs_withCall (evalArgs?_sound ha)) (σ.ctor_sound _ _ _ _ _ h)
  | box ty x _ =>
    simp only [evalLet?] at h
    cases hx : rt.read s x with
    | none => simp [hx] at h
    | some w =>
      simp only [hx] at h
      exact .box hx (σ.box_sound _ _ _ _ _ h)
  | _ => first | contradiction | simp [evalLet?] at h

/-- An `EvalLet` step of a literal or of a full application is computed by `evalLet?`, from some
fuel on, for a family of summaries that eventually answers every literal step of `rt` and every
call of `c`. -/
theorem evalLet?_complete {σ : Nat → Summaries rt} {c : CallRel rt} {callable : Name → Prop}
    (hlit : ∀ l s s' v, rt.literal l s s' v → ∀ m, (σ m).literal l s = some (s', v))
    (hcall : ∀ f vs s s' v, c f vs s s' v → ∃ n, ∀ m, n ≤ m → (σ m).call f vs s = some (s', v))
    {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value}
    (hf : LetInFragment callable lv) (h : EvalLet (withCall rt c) s ty lv s' v) :
    ∃ n, ∀ m, n ≤ m → evalLet? (σ m) s lv = some (s', v) := by
  cases hf with
  | lit _ =>
    exact ⟨0, fun m _ => hlit _ _ _ _ (EvalLet.literal_inv (rt := withCall rt c) h) m⟩
  | fap _ =>
    obtain ⟨vs, hargs, hc⟩ := evalLet_fap_inv h
    obtain ⟨n, hn⟩ := hcall _ _ _ _ _ hc
    refine ⟨n, fun m hm => ?_⟩
    simp only [evalLet?, evalArgs?_complete hargs]
    exact hn m hm

/-! ## Soundness -/

/-- The join-point denotation `J` realizes the join environment `Jx` on the join points of
`scope`: each one is denoted in `J` and declared in `Jx`, and every result of its denotation
binds the parameters and is a run of its body under `withCall rt c`, in every environment that
agrees with `Jx` on `scope`. -/
def JoinsRealize (c : CallRel rt) (scope : List Name) (J : JoinDen rt) (Jx : JoinEnv) : Prop :=
  ∀ y : FVarId, y.name ∈ scope → ∃ g decl, J y = some g ∧ Jx y = some decl ∧
    ∀ vs s r s', g vs s = some (r, s') → ∃ s₀, bindParams rt decl.params.toList vs s = some s₀ ∧
      ∀ Jx' : JoinEnv, (∀ z : FVarId, z.name ∈ scope → Jx' z = Jx z) →
        Exec (withCall rt c) Jx' s₀ decl.value (.returned r s')

/-- No join points are in the empty scope. -/
theorem JoinsRealize.nil (c : CallRel rt) (J : JoinDen rt) (Jx : JoinEnv) :
    JoinsRealize c [] J Jx := fun _ h => nomatch h

/-- `JoinsRealize` only depends on the environment on `scope`. -/
theorem JoinsRealize.agree {c : CallRel rt} {scope : List Name} {J : JoinDen rt}
    {Jx Jx' : JoinEnv} (h : JoinsRealize c scope J Jx)
    (ha : ∀ z : FVarId, z.name ∈ scope → Jx' z = Jx z) : JoinsRealize c scope J Jx' := by
  intro y hy
  obtain ⟨g, decl, hJ, hx, hr⟩ := h y hy
  refine ⟨g, decl, hJ, (ha y hy).trans hx, fun vs s r s' hg => ?_⟩
  obtain ⟨s₀, hb, he⟩ := hr vs s r s' hg
  exact ⟨s₀, hb, fun Jx'' ha' => he Jx'' fun z hz => (ha' z hz).trans (ha z hz)⟩

/-- Inserting a join point whose name is not in `scope` keeps the environment on `scope`. -/
theorem insert_of_not_mem {scope : List Name} {decl : FunDecl .impure} {Jx : JoinEnv}
    (hfresh : decl.fvarId.name ∉ scope) :
    ∀ z : FVarId, z.name ∈ scope → (Jx.insert decl) z = Jx z := by
  intro z hz
  have hne : z ≠ decl.fvarId := fun he => hfresh (he ▸ hz)
  simp [JoinEnv.insert, hne]

/-- Soundness of the denotation: a result of `denote σ` on lexically scoped code is a run of
`Exec` under `withCall rt c`, when the summaries answer only literal steps of `rt` and calls of
`c` and the join-point denotation realizes the join environment on the scope. -/
theorem denote_sound {σ : Summaries rt} {c : CallRel rt}
    (hlit : ∀ l s s' v, σ.literal l s = some (s', v) → rt.literal l s s' v)
    (hcall : ∀ f vs s s' v, σ.call f vs s = some (s', v) → c f vs s s' v)
    {scope : List Name} {code : Code .impure} (hs : JoinScoped scope code) :
    ∀ {J : JoinDen rt} {Jx : JoinEnv} {s : rt.State} {r : rt.Value} {s' : rt.State},
      JoinsRealize c scope J Jx → denote σ code J s = some (r, s') →
      Exec (withCall rt c) Jx s code (.returned r s') := by
  induction hs with
  | «let» _ ih =>
    intro J Jx s r s' hJ h
    rw [denote_let] at h
    obtain ⟨⟨s₁, v⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
    exact .letStep (evalLet?_sound hlit hcall hl) (ih hJ h)
  | @cases scope cs _ ih =>
    obtain ⟨tn, ty, d, alts⟩ := cs
    intro J Jx s r s' hJ h
    rw [denote_cases] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hb
    exact .cases hv ht hb (ih alt hmem hJ h)
  | «return» x =>
    intro J Jx s r s' hJ h
    rw [denote_return] at h
    obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact .return hv
  | @jp scope decl k hfresh _ _ ihb ihk =>
    obtain ⟨x, n, ps, ty, b⟩ := decl
    intro J Jx s r s' hJ h
    rw [denote_jp] at h
    refine .joinPoint (ihk ?_ h)
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      refine ⟨fun vs s' => (bindParams rt ps.toList vs s').bind (denote σ b J), .mk y n ps ty b,
        by simp [JoinDen.insert], by simp [JoinEnv.insert, FunDecl.fvarId], ?_⟩
      intro vs s₁ r₁ s₁' hg
      obtain ⟨s₀, hbp, hg⟩ := Option.bind_eq_some_iff.1 hg
      refine ⟨s₀, hbp, fun Jx' ha => ihb (hJ.agree fun z hz => ?_) hg⟩
      rw [ha z (List.mem_cons_of_mem _ hz)]
      exact insert_of_not_mem hfresh z hz
    · have hy' : y.name ∈ scope :=
        (List.mem_cons.1 hy).resolve_left fun he =>
          hyx (EmitC.SemanticBridge.fvarId_eq_of_name_eq he)
      obtain ⟨g, decl, hJy, hxy, hr⟩ := hJ y hy'
      refine ⟨g, decl, by simp [JoinDen.insert, hyx, hJy], ?_, ?_⟩
      · rw [insert_of_not_mem hfresh y hy']; exact hxy
      · intro vs s₁ r₁ s₁' hg
        obtain ⟨s₀, hbp, he⟩ := hr vs s₁ r₁ s₁' hg
        refine ⟨s₀, hbp, fun Jx' ha => he Jx' fun z hz => ?_⟩
        rw [ha z (List.mem_cons_of_mem _ hz)]
        exact insert_of_not_mem hfresh z hz
  | @jmp scope x args hx =>
    intro J Jx s r s' hJ h
    obtain ⟨g, decl, hJx, hxx, hr⟩ := hJ x hx
    rw [denote_jmp, hJx, Option.bind_some] at h
    obtain ⟨vs, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s₀, hbp, he⟩ := hr vs s r s' h
    exact .jump hxx (evalArgs_withCall (evalArgs?_sound ha))
      ((bindParams_withCall _ _ _ _).trans hbp) (he Jx fun _ _ => rfl)

/-! ## Completeness -/

/-- The family of join-point denotations `J m` eventually denotes the join environment `Jx` on
the join points of `scope`: each one is declared in `Jx`, and every run of its body under
`withCall rt c` with the parameters bound, in an environment that agrees with `Jx` on `scope`,
is a result of its denotation in `J m` from some `m` on. -/
def Joins (c : CallRel rt) (scope : List Name) (J : Nat → JoinDen rt) (Jx : JoinEnv) :
    Prop :=
  ∀ y : FVarId, y.name ∈ scope → ∃ decl, Jx y = some decl ∧
    ∀ vs s s₀ r s', bindParams rt decl.params.toList vs s = some s₀ →
      ∀ Jx' : JoinEnv, (∀ z : FVarId, z.name ∈ scope → Jx' z = Jx z) →
        Exec (withCall rt c) Jx' s₀ decl.value (.returned r s') →
        ∃ n, ∀ m, n ≤ m → ∃ g, J m y = some g ∧ g vs s = some (r, s')

/-- No join points are in the empty scope. -/
theorem Joins.nil (c : CallRel rt) (J : Nat → JoinDen rt) (Jx : JoinEnv) :
    Joins c [] J Jx := fun _ h => nomatch h

/-- `Joins` only depends on the environment on `scope`. -/
theorem Joins.agree {c : CallRel rt} {scope : List Name} {J : Nat → JoinDen rt}
    {Jx Jx' : JoinEnv} (h : Joins c scope J Jx)
    (ha : ∀ z : FVarId, z.name ∈ scope → Jx' z = Jx z) : Joins c scope J Jx' := by
  intro y hy
  obtain ⟨decl, hx, hr⟩ := h y hy
  exact ⟨decl, (ha y hy).trans hx, fun vs s s₀ r s' hb Jx'' ha' he =>
    hr vs s s₀ r s' hb Jx'' (fun z hz => (ha' z hz).trans (ha z hz)) he⟩

/-- Completeness of the denotation: every run of `Exec` under `withCall rt c` of lexically
scoped code in the fragment is a result of `denote (σ m)` from some `m` on, when `σ m` answers
every literal step of `rt`, eventually answers every call of `c`, and the join-point
denotations eventually denote the join environment on the scope. -/
theorem denote_complete {σ : Nat → Summaries rt} {c : CallRel rt} {callable : Name → Prop}
    (hlit : ∀ l s s' v, rt.literal l s s' v → ∀ m, (σ m).literal l s = some (s', v))
    (hcall : ∀ f vs s s' v, c f vs s s' v → ∃ n, ∀ m, n ≤ m → (σ m).call f vs s = some (s', v))
    {scope : List Name} {code : Code .impure} (hs : JoinScoped scope code) :
    CodeInFragment callable code →
    ∀ {J : Nat → JoinDen rt} {Jx : JoinEnv} {s : rt.State} {r : rt.Value} {s' : rt.State},
      Joins c scope J Jx → Exec (withCall rt c) Jx s code (.returned r s') →
      ∃ n, ∀ m, n ≤ m → denote (σ m) code (J m) s = some (r, s') := by
  induction hs with
  | «let» _ ih =>
    intro hf J Jx s r s' hJ he
    cases hf with
    | «let» hv hk =>
      obtain ⟨s₁, v, hev, hk'⟩ := (Exec.let_iff _ _ _ _ _ _).1 he
      obtain ⟨n₁, h₁⟩ := evalLet?_complete hlit hcall hv hev
      obtain ⟨n₂, h₂⟩ := ih hk hJ hk'
      refine ⟨max n₁ n₂, fun m hm => ?_⟩
      rw [denote_let, h₁ m (Nat.le_trans (Nat.le_max_left _ _) hm), Option.bind_some]
      exact h₂ m (Nat.le_trans (Nat.le_max_right _ _) hm)
  | @cases scope cs _ ih =>
    obtain ⟨tn, ty, d, alts⟩ := cs
    intro hf J Jx s r s' hJ he
    cases hf with
    | cases halts =>
      obtain ⟨v, t, body, hd, ht, hsel, hb⟩ := (Exec.cases_iff _ _ _ _ _).1 he
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hsel
      obtain ⟨n, hn⟩ := ih alt hmem (halts alt hmem) hJ hb
      refine ⟨n, fun m hm => ?_⟩
      rw [denote_cases, show rt.read s d = some v from hd]
      show (rt.tag v s).bind _ = _
      rw [show rt.tag v s = some t from ht]
      show (selectAlt? t alts.toList).bind _ = _
      rw [show selectAlt? t alts.toList = some _ from hsel]
      exact hn m hm
  | «return» x =>
    intro _ J Jx s r s' _ he
    obtain ⟨v, hv, hres⟩ := (Exec.return_iff _ _ _ _ _).1 he
    cases hres
    exact ⟨0, fun m _ => by rw [denote_return, show rt.read s x = _ from hv]; rfl⟩
  | @jp scope decl k hfresh _ _ ihb ihk =>
    obtain ⟨x, n, ps, ty, b⟩ := decl
    intro hf J Jx s r s' hJ he
    cases hf with
    | jp hbf hkf =>
      have he := (Exec.joinPoint_iff _ _ _ _ _ _).1 he
      ·
        let J' : Nat → JoinDen rt := fun m => (J m).insert x fun vs s' =>
          (bindParams rt ps.toList vs s').bind (denote (σ m) b (J m))
        have hJ' : Joins c (x.name :: scope) J' (Jx.insert (.mk x n ps ty b)) := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            refine ⟨.mk y n ps ty b, by simp [JoinEnv.insert, FunDecl.fvarId], ?_⟩
            intro vs s₁ s₀ r₁ s₁' hbp Jx' ha hex
            have hagree : ∀ z : FVarId, z.name ∈ scope → Jx' z = Jx z := fun z hz => by
              rw [ha z (List.mem_cons_of_mem _ hz)]
              exact insert_of_not_mem hfresh z hz
            obtain ⟨n₀, hn₀⟩ := ihb hbf (hJ.agree hagree) hex
            refine ⟨n₀, fun m hm =>
              ⟨fun vs s' => (bindParams rt ps.toList vs s').bind (denote (σ m) b (J m)),
                by simp [J', JoinDen.insert], ?_⟩⟩
            simp only [show bindParams rt ps.toList vs s₁ = some s₀ from hbp, Option.bind_some]
            exact hn₀ m hm
          · have hy' : y.name ∈ scope :=
              (List.mem_cons.1 hy).resolve_left fun he =>
                hyx (EmitC.SemanticBridge.fvarId_eq_of_name_eq he)
            obtain ⟨decl, hxy, hr⟩ := hJ y hy'
            refine ⟨decl, by rw [insert_of_not_mem hfresh y hy']; exact hxy, ?_⟩
            intro vs s₁ s₀ r₁ s₁' hbp Jx' ha hex
            obtain ⟨n₀, hn₀⟩ := hr vs s₁ s₀ r₁ s₁' hbp Jx' (fun z hz => by
              rw [ha z (List.mem_cons_of_mem _ hz)]
              exact insert_of_not_mem hfresh z hz) hex
            exact ⟨n₀, fun m hm => by simpa [J', JoinDen.insert, hyx] using hn₀ m hm⟩
        obtain ⟨n₀, hn₀⟩ := ihk hkf hJ' he
        exact ⟨n₀, fun m hm => by rw [denote_jp]; exact hn₀ m hm⟩
  | @jmp scope x args hx =>
    intro _ J Jx s r s' hJ he
    obtain ⟨decl', vs, s₀, hjoin, hargs, hbind, hbody⟩ := (Exec.jump_iff _ _ _ _ _ _).1 he
    · obtain ⟨decl, hxx, hr⟩ := hJ x hx
      rw [hjoin] at hxx
      cases hxx
      obtain ⟨n₀, hn₀⟩ := hr _ s _ r s' ((bindParams_withCall c _ _ _).symm.trans hbind) Jx
        (fun _ _ => rfl) hbody
      refine ⟨n₀, fun m hm => ?_⟩
      obtain ⟨g, hg, hgv⟩ := hn₀ m hm
      rw [denote_jmp, hg, Option.bind_some, evalArgs?_complete hargs]
      exact hgv

/-! ## Closed programs -/

/-- The denotation of a call of the declaration `d` on `vs` from the caller state `s`: the body
runs in the frame `enter s` with the parameters bound and no join points, and returns to the
caller in `leave s`. An extern declaration denotes `none`. -/
def declDenote (σ : Summaries rt) (enter : rt.State → rt.State)
    (leave : rt.State → rt.State → rt.State) (d : Decl .impure) (vs : List rt.Value)
    (s : rt.State) : Option (rt.State × rt.Value) :=
  match d.value with
  | .code body =>
    match bindParams rt d.params.toList vs (enter s) with
    | some s₀ =>
      match denote σ body JoinDen.empty s₀ with
      | some (r, s₁) => some (leave s s₁, r)
      | none => none
    | none => none
  | .extern _ => none

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The summaries of the closed program `P` at fuel `n`: the literals, constructors and boxings of
`base`, and a call answered by `base` (the primitives) or else by the denotation of the first
declaration of `P` with that name, with the summaries at fuel `n - 1`. At fuel `0` only `base`
answers. The names are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def closedSummaries (P : List (Decl .impure)) (base : Summaries rt) (enter : rt.State → rt.State)
    (leave : rt.State → rt.State → rt.State) : Nat → Summaries rt
  | 0 => base
  | n + 1 =>
    { base with
      call := fun f vs s =>
        match base.call f vs s with
        | some p => some p
        | none =>
          match P.find? (·.name == f) with
          | some d => declDenote (closedSummaries P base enter leave n) enter leave d vs s
          | none => none }

end ByteComparisons

section Closed

variable {P : List (Decl .impure)} {base : Summaries rt} {enter : rt.State → rt.State}
  {leave : rt.State → rt.State → rt.State}

/-- The literals of `closedSummaries` are those of `base` at every fuel. -/
theorem closedSummaries_literal (n : Nat) :
    (closedSummaries P base enter leave n).literal = base.literal := by
  cases n <;> rfl

/-- `closedSummaries` at fuel `n + 1` on a call. -/
theorem closedSummaries_call_succ (n : Nat) (f : Name) (vs : List rt.Value) (s : rt.State) :
    (closedSummaries P base enter leave (n + 1)).call f vs s =
      (base.call f vs s).or ((P.find? (·.name == f)).bind fun d =>
        declDenote (closedSummaries P base enter leave n) enter leave d vs s) := by
  simp only [closedSummaries]
  rw [EmitC.Utf8.Name.bytesBEq_eq]
  cases base.call f vs s <;> cases P.find? (·.name == f) <;> rfl

/-- `declDenote` on a declaration with code. -/
theorem declDenote_code (σ : Summaries rt) (d : Decl .impure) {body : Code .impure}
    (hv : d.value = .code body) (vs : List rt.Value) (s : rt.State) :
    declDenote σ enter leave d vs s =
      (bindParams rt d.params.toList vs (enter s)).bind fun s₀ =>
        (denote σ body JoinDen.empty s₀).map fun p => (leave s p.2, p.1) := by
  simp only [declDenote, hv]
  cases bindParams rt d.params.toList vs (enter s) with
  | none => rfl
  | some s₀ =>
    simp only [Option.bind_some]
    cases h : denote σ body JoinDen.empty s₀ <;> simp

/-- Soundness of the closed summaries: a call that `closedSummaries` answers at some fuel is a
call of the closed relation, when `base` answers only literal steps of `rt` and calls of `prim`
and the bodies of `P` have lexically scoped join points. -/
theorem closedSummaries_sound {prim : CallRel rt}
    (hlit : ∀ l s s' v, base.literal l s = some (s', v) → rt.literal l s s' v)
    (hprim : ∀ f vs s s' v, base.call f vs s = some (s', v) → prim f vs s s' v)
    (hscoped : ∀ d ∈ P, ∀ body, d.value = .code body → JoinScoped [] body) :
    ∀ n f vs s s' v, (closedSummaries P base enter leave n).call f vs s = some (s', v) →
      closedCall P prim enter leave f vs s s' v := by
  intro n
  induction n with
  | zero => exact fun f vs s s' v h => closedCall_prim (hprim f vs s s' v h)
  | succ n ih =>
    intro f vs s s' v h
    rw [closedSummaries_call_succ] at h
    cases hb : base.call f vs s with
    | some p =>
      rw [hb, Option.some_or] at h
      exact closedCall_prim (hprim f vs s s' v (hb.trans h))
    | none =>
      rw [hb, Option.none_or] at h
      obtain ⟨d, hfind, hdd⟩ := Option.bind_eq_some_iff.1 h
      have hd : d ∈ P := List.mem_of_find?_eq_some hfind
      have hname : d.name = f := by simpa using List.find?_some hfind
      subst hname
      cases hv : d.value with
      | extern _ => simp [declDenote, hv] at hdd
      | code body =>
        rw [declDenote_code _ d hv] at hdd
        obtain ⟨s₀, hbp, hdd⟩ := Option.bind_eq_some_iff.1 hdd
        obtain ⟨⟨r, s₁⟩, hden, hdd⟩ := Option.map_eq_some_iff.1 hdd
        cases hdd
        refine closedCall_body hd hv hbp ?_
        refine denote_sound (σ := closedSummaries P base enter leave n) ?_ ih
          (hscoped d hd body hv) (JoinsRealize.nil _ _ _) hden
        rw [closedSummaries_literal]
        exact hlit

/-- With unique names, `find?` by name finds every declaration of `P`. -/
theorem find?_name_of_mem (hnodup : (P.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ P) :
    P.find? (·.name == d.name) = some d := by
  induction P with
  | nil => cases hd
  | cons a P ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.1 hd with rfl | h
    · simp
    · have hne : a.name ≠ d.name := fun he => hnodup.1 ⟨d, h, he.symm⟩
      simp [hne, ih hnodup.2 h]

/-- Completeness of the closed summaries: every call of the closed relation is answered by
`closedSummaries` from some fuel on, when `base` answers every literal step of `rt` and every
call of `prim`, answers no call of a declaration name of `P`, the names of `P` are unique and
every body of `P` has lexically scoped join points and is in the fragment. -/
theorem closedSummaries_complete {prim : CallRel rt} {callable : Name → Prop}
    (hlit : ∀ l s s' v, rt.literal l s s' v → base.literal l s = some (s', v))
    (hprim : ∀ f vs s s' v, prim f vs s s' v → base.call f vs s = some (s', v))
    (hnone : ∀ d ∈ P, ∀ vs s, base.call d.name vs s = none)
    (hnodup : (P.map (·.name)).Nodup)
    (hcode : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinScoped [] body ∧ CodeInFragment callable body)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : closedCall P prim enter leave f vs s s' v) :
    ∃ n, ∀ m, n ≤ m → (closedSummaries P base enter leave m).call f vs s = some (s', v) := by
  refine closedCall_induction
    (T := fun f vs s s' v =>
      ∃ n, ∀ m, n ≤ m → (closedSummaries P base enter leave m).call f vs s = some (s', v))
    (fun f vs s s' v hp => ⟨0, fun m _ => ?_⟩) ?_ h
  · cases m with
    | zero => exact hprim f vs s s' v hp
    | succ m => rw [closedSummaries_call_succ, hprim f vs s s' v hp, Option.some_or]
  · intro R _ hT d hd body hv vs s s₀ r s₁ hbp he
    obtain ⟨n, hn⟩ := denote_complete (σ := closedSummaries P base enter leave) (c := R)
      (fun l s s' v hl m => by rw [closedSummaries_literal]; exact hlit l s s' v hl) hT
      (hcode d hd body hv).1 (hcode d hd body hv).2 (J := fun _ => JoinDen.empty)
      (Joins.nil _ _ _) he
    refine ⟨n + 1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [closedSummaries_call_succ, hnone d hd, Option.none_or, find?_name_of_mem hnodup hd,
      Option.bind_some, declDenote_code _ d hv, hbp, Option.bind_some, hn k (by omega)]
    rfl

/-- Adequacy of the readback: a call of the closed relation of `P` is exactly a call that
`closedSummaries` answers at some fuel. The hypotheses are those of `closedSummaries_sound` and
`closedSummaries_complete`: `base` answers exactly the literal steps of `rt` and the calls of
`prim`, and no call of a declaration name; the names of `P` are unique; every body has lexically
scoped join points and is in the fragment. -/
theorem closedCall_iff {prim : CallRel rt} {callable : Name → Prop}
    (hlit : ∀ l s s' v, base.literal l s = some (s', v) ↔ rt.literal l s s' v)
    (hprim : ∀ f vs s s' v, base.call f vs s = some (s', v) ↔ prim f vs s s' v)
    (hnone : ∀ d ∈ P, ∀ vs s, base.call d.name vs s = none)
    (hnodup : (P.map (·.name)).Nodup)
    (hcode : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinScoped [] body ∧ CodeInFragment callable body)
    (f : Name) (vs : List rt.Value) (s s' : rt.State) (v : rt.Value) :
    closedCall P prim enter leave f vs s s' v ↔
      ∃ n, (closedSummaries P base enter leave n).call f vs s = some (s', v) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := closedSummaries_complete (fun l s s' v => (hlit l s s' v).2)
      (fun f vs s s' v => (hprim f vs s s' v).2) hnone hnodup hcode h
    exact ⟨n, hn n (Nat.le_refl n)⟩
  · rintro ⟨n, hn⟩
    exact closedSummaries_sound (fun l s s' v => (hlit l s s' v).1)
      (fun f vs s s' v => (hprim f vs s s' v).1)
      (fun d hd body hv => (hcode d hd body hv).1) n f vs s s' v hn

end Closed

/-! ## The semantic summary

`semCall c` answers a call with a result of the call relation `c`, chosen classically. When `c` is
deterministic this is the result, so the denotation with `semCall` as the call summary is exactly
`Exec` under `withCall rt c` (`denote_semCall_iff`), with no fuel: the summary of a recursive call
is the call relation itself, and a proof about it is an induction of the caller's choosing. -/

section Semantic

open Classical in
/-- The summary of the call relation `c`: a result of `c` for `f` on `vs` from `s`, chosen
classically, or `none` when `c` has none. -/
noncomputable def semCall (c : CallRel rt) (f : Name) (vs : List rt.Value) (s : rt.State) :
    Option (rt.State × rt.Value) :=
  if h : ∃ p : rt.State × rt.Value, c f vs s p.1 p.2 then some (Classical.choose h) else none

/-- Every answer of `semCall c` is a call of `c`. -/
theorem semCall_sound {c : CallRel rt} {f : Name} {vs : List rt.Value} {s s' : rt.State}
    {v : rt.Value} (h : semCall c f vs s = some (s', v)) : c f vs s s' v := by
  unfold semCall at h
  split at h
  · rename_i hex
    have hc := Classical.choose_spec hex
    rw [Option.some.injEq] at h
    rw [h] at hc
    exact hc
  · cases h

/-- For a deterministic `c`, `semCall c` answers every call of `c`. -/
theorem semCall_eq_some {c : CallRel rt} (hdet : CallRel.Det c) {f : Name} {vs : List rt.Value}
    {s s' : rt.State} {v : rt.Value} (h : c f vs s s' v) : semCall c f vs s = some (s', v) := by
  unfold semCall
  split
  · rename_i hex
    obtain ⟨h₁, h₂⟩ := hdet _ _ _ _ _ _ _ (Classical.choose_spec hex) h
    exact congrArg some (Prod.ext h₁ h₂)
  · rename_i hex
    exact absurd ⟨(s', v), h⟩ hex

/-- For a deterministic `c`, `semCall c` answers exactly the calls of `c`. -/
theorem semCall_eq_some_iff {c : CallRel rt} (hdet : CallRel.Det c) {f : Name}
    {vs : List rt.Value} {s s' : rt.State} {v : rt.Value} :
    semCall c f vs s = some (s', v) ↔ c f vs s s' v :=
  ⟨semCall_sound, semCall_eq_some hdet⟩

/-- The denotation with the literal summary `lit` and the call summary `semCall c`, on lexically
scoped code in the fragment and no join points, is exactly `Exec` under `withCall rt c`, when
`lit` answers exactly the literal steps of `rt` and `c` is deterministic. -/
theorem denote_semCall_iff
    {lit : LitValue → rt.State → Option (rt.State × rt.Value)} {c : CallRel rt}
    {callable : Name → Prop}
    (hlit : ∀ l s s' v, lit l s = some (s', v) ↔ rt.literal l s s' v) (hdet : CallRel.Det c)
    {code : Code .impure} (hs : JoinScoped [] code) (hfr : CodeInFragment callable code)
    {s : rt.State} {r : rt.Value} {s' : rt.State} :
    denote { literal := lit, call := semCall c } code JoinDen.empty s = some (r, s') ↔
      Exec (withCall rt c) .empty s code (.returned r s') := by
  constructor
  · exact denote_sound (σ := { literal := lit, call := semCall c })
      (fun l s s' v => (hlit l s s' v).1) (fun _ _ _ _ _ => semCall_sound) hs
      (JoinsRealize.nil _ _ _)
  · intro he
    obtain ⟨n, hn⟩ :=
      denote_complete (σ := fun _ => { literal := lit, call := semCall c }) (c := c)
        (fun l s s' v hl _ => (hlit l s s' v).2 hl)
        (fun _ _ _ _ _ h => ⟨0, fun _ _ => semCall_eq_some hdet h⟩) hs hfr
        (J := fun _ => JoinDen.empty) (Joins.nil _ _ _) he
    exact hn n (Nat.le_refl n)

variable {P : List (Decl .impure)} {base : Summaries rt} {enter : rt.State → rt.State}
  {leave : rt.State → rt.State → rt.State}

/-- **The fixed-point equation of the readback.** The semantic summary of the closed relation of
`P` answers a call by `base` (the primitives) or else by the denotation of the declaration of that
name, whose own calls are answered by the semantic summary. The hypotheses are those of
`closedCall_iff`, every declaration has code, and the closed relation is deterministic. -/
theorem semCall_closedCall {prim : CallRel rt} {callable : Name → Prop}
    (hlit : ∀ l s s' v, base.literal l s = some (s', v) ↔ rt.literal l s s' v)
    (hprim : ∀ f vs s s' v, base.call f vs s = some (s', v) ↔ prim f vs s s' v)
    (hnone : ∀ d ∈ P, ∀ vs s, base.call d.name vs s = none)
    (hnodup : (P.map (·.name)).Nodup)
    (hcode : ∀ d ∈ P, ∀ body, d.value = .code body →
      JoinScoped [] body ∧ CodeInFragment callable body)
    (hall : ∀ d ∈ P, ∃ body, d.value = .code body)
    (hdet : CallRel.Det (closedCall P prim enter leave))
    (f : Name) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P prim enter leave) f vs s =
      (base.call f vs s).or ((P.find? (·.name == f)).bind fun d =>
        declDenote { literal := base.literal, call := semCall (closedCall P prim enter leave) }
          enter leave d vs s) := by
  have hbody : ∀ d ∈ P, ∀ body, d.value = .code body → ∀ {s₀ r s₁},
      denote { literal := base.literal, call := semCall (closedCall P prim enter leave) } body
          JoinDen.empty s₀ =
          some (r, s₁) ↔
        Exec (withCall rt (closedCall P prim enter leave)) .empty s₀ body (.returned r s₁) :=
    fun d hd body hv => denote_semCall_iff hlit hdet (hcode d hd body hv).1 (hcode d hd body hv).2
  apply Option.ext
  rintro ⟨s', v⟩
  rw [semCall_eq_some_iff hdet]
  constructor
  · intro h
    rcases closedCall_cases h with hp | ⟨d, hd, rfl, body, hv, s₀, s₁, hb, he, rfl⟩
    · rw [(hprim _ _ _ _ _).2 hp, Option.some_or]
    · rw [hnone d hd, Option.none_or, find?_name_of_mem hnodup hd, Option.bind_some,
        declDenote_code _ d hv, hb, Option.bind_some, (hbody d hd body hv).2 he]
      rfl
  · intro h
    cases hq : base.call f vs s with
    | some p =>
      rw [hq, Option.some_or] at h
      exact closedCall_prim ((hprim _ _ _ _ _).1 (hq.trans h))
    | none =>
      rw [hq, Option.none_or] at h
      obtain ⟨d, hfind, hdd⟩ := Option.bind_eq_some_iff.1 h
      have hd : d ∈ P := List.mem_of_find?_eq_some hfind
      have hname : d.name = f := by simpa using List.find?_some hfind
      subst hname
      obtain ⟨body, hv⟩ := hall d hd
      rw [declDenote_code _ d hv] at hdd
      obtain ⟨s₀, hbp, hdd⟩ := Option.bind_eq_some_iff.1 hdd
      obtain ⟨⟨r, s₁⟩, hden, hdd⟩ := Option.map_eq_some_iff.1 hdd
      cases hdd
      exact closedCall_body hd hv hbp ((hbody d hd body hv).1 hden)

end Semantic

end CertiLean.Source.Readback

/-! ## The summaries of the concrete source model -/

namespace CertiLean.Source.Model

open CertiLean.Runtime Readback

/-- The `Nat` that `v` represents at `s` (`NatRep`): a tagged value below `bound`, or an MPZ
object of the heap at or above `bound`. -/
def natOf? (s : rt.State) : rt.Value → Option Nat
  | .tagged n => if n < bound then some n else none
  | .heap a =>
    match State.heap s a with
    | some o =>
      match o.payload with
      | .mpz (.ofNat n) => if bound ≤ n then some n else none
      | _ => none
    | none => none
  | .scalar _ => none

/-- `natOf?` decodes `NatRep`.

The proof cases on the value, the heap read and the payload directly (no `split`, `simp` or
splitter lemma) and decides each `if` by `ite_eq_left`/`ite_eq_right` at the bound hypothesis, so
no comparison with `bound` is ever evaluated. Each case first states the value of `natOf?`
as `e : x = natOf? s v`, `natOf?` on the expected side (`rfl` for an immediate, `natOf?.eq_2` and
the heap and payload equations for a heap object), and reads the hypothesis as `e.trans h`; the
hypothesis itself is never converted to an `if`. -/
theorem natOf?_iff {s : rt.State} {v : rt.Value} {n : Nat} :
    natOf? s v = some n ↔ NatRep s n v := by
  constructor
  · intro h
    cases v with
    | tagged m =>
      have e : (if m < bound then some m else none) = natOf? s (.tagged m) := rfl
      by_cases hm : m < bound
      · have h' : some m = some n := (ite_eq_left hm).symm.trans (e.trans h)
        cases h'
        exact .inl ⟨hm, rfl⟩
      · cases (ite_eq_right hm).symm.trans (e.trans h)
    | heap a =>
      cases ho : State.heap s a with
      | none =>
        have e : (none : Option Nat) = natOf? s (.heap a) := by rw [natOf?.eq_2, ho]
        cases e.trans h
      | some o =>
        cases hp : o.payload
        case mpz i =>
          cases i with
          | ofNat k =>
            have e : (if bound ≤ k then some k else none) = natOf? s (.heap a) := by
              rw [natOf?.eq_2, ho]
              dsimp only
              rw [hp]
            by_cases hk : bound ≤ k
            · have h' : some k = some n := (ite_eq_left hk).symm.trans (e.trans h)
              cases h'
              exact .inr ⟨hk, a, o, rfl, ho, hp⟩
            · cases (ite_eq_right hk).symm.trans (e.trans h)
          | negSucc k =>
            have e : (none : Option Nat) = natOf? s (.heap a) := by
              rw [natOf?.eq_2, ho]
              dsimp only
              rw [hp]
            cases e.trans h
        all_goals
          have e : (none : Option Nat) = natOf? s (.heap a) := by
            rw [natOf?.eq_2, ho]
            dsimp only
            rw [hp]
          cases e.trans h
    | scalar _ => cases h
  · rintro (⟨h, rfl⟩ | ⟨h, a, o, rfl, ho, hp⟩)
    · exact ite_eq_left h
    · rw [natOf?.eq_2, ho]
      dsimp only
      rw [hp]
      exact ite_eq_left h

/-- The `Int` that `v` represents at `s` (`IntRep`): a tagged value whose payload is below `2^32`,
read as `lean_scalar_to_int` reads it (`intOfPayload`), or an MPZ object of the heap that holds an
`Int` outside `IntSmall`. -/
def intOf? (s : rt.State) : rt.Value → Option Int
  | .tagged n => if n < 2 ^ 32 then some (intOfPayload n) else none
  | .heap a =>
    match State.heap s a with
    | some o =>
      match o.payload with
      | .mpz i => if IntSmall i then none else some i
      | _ => none
    | none => none
  | .scalar _ => none

/-- `intOf?` decodes `IntRep`.

As in `natOf?_iff`, the proof cases on the value, the heap read and the payload directly (no
`split`, `simp` or splitter lemma) and decides each `if` by `ite_eq_left`/`ite_eq_right` at its
hypothesis, so neither `n < 2 ^ 32` nor `IntSmall` is ever evaluated. The tagged case states
its unfolding as `rfl : (if ..) = intOf? ..`, with `intOf?` on the expected side, not the other way
round (`(ite_eq_left hm).symm.trans h`, or `intOf?.eq_1`). -/
theorem intOf?_iff {s : rt.State} {v : rt.Value} {i : Int} :
    intOf? s v = some i ↔ IntRep s i v := by
  constructor
  · intro h
    cases v with
    | tagged m =>
      have e : (if m < 2 ^ 32 then some (intOfPayload m) else none) = intOf? s (.tagged m) := rfl
      have h0 := e.trans h
      by_cases hm : m < 2 ^ 32
      · have h' : some (intOfPayload m) = some i := (ite_eq_left hm).symm.trans h0
        cases h'
        obtain ⟨small, payload⟩ := intPayload_intOfPayload hm
        exact .inl ⟨small, by rw [payload]⟩
      · have h' : (none : Option Int) = some i := (ite_eq_right hm).symm.trans h0
        cases h'
    | heap a =>
      rw [intOf?.eq_2] at h
      revert h
      cases ho : State.heap s a with
      | none => intro h; cases h
      | some o =>
        intro h
        dsimp only at h
        revert h
        cases hp : o.payload
        case mpz k =>
          intro h
          by_cases hk : IntSmall k
          · have h' : (none : Option Int) = some i := (ite_eq_left hk).symm.trans h
            cases h'
          · have h' : some k = some i := (ite_eq_right hk).symm.trans h
            cases h'
            exact .inr ⟨hk, a, o, rfl, ho, hp⟩
        all_goals intro h; cases h
    | scalar _ => cases h
  · rintro (⟨h, rfl⟩ | ⟨h, a, o, rfl, ho, hp⟩)
    · show (if intPayload i < 2 ^ 32 then some (intOfPayload (intPayload i)) else none) = some i
      rw [ite_eq_left (intPayload_lt i), intOfPayload_intPayload h]
    · rw [intOf?.eq_2, ho]
      dsimp only
      rw [hp]
      exact ite_eq_right h

/-- The post-state and value of a `Nat`-valued result `n` from `s`, as the `Nat` literal rule
(`Runtime.LiteralEvaluation`) gives them. -/
def natResult? (s : rt.State) (n : Nat) : rt.State × rt.Value :=
  if n < bound then (s, .tagged n) else State.allocate s (HeapObject.initialMPZ n)

/-- `natResult?` computes the `Nat` literal rule. -/
theorem natResult?_iff {s s' : rt.State} {n : Nat} {v : rt.Value} :
    natResult? s n = (s', v) ↔ LiteralEvaluation RuntimeLimits.lean64 (.nat n) s s' v := by
  unfold natResult?
  by_cases hn : n < bound
  · simp only [hn, ↓reduceIte]
    constructor
    · intro h
      cases h
      exact .natImmediate hn
    · intro h
      cases h with
      | natImmediate => rfl
      | natMPZ h => exact absurd h (Nat.not_le.2 hn)
  · simp only [hn, ↓reduceIte]
    constructor
    · intro h
      have h₁ : s' = (State.allocate s (HeapObject.initialMPZ n)).1 := (congrArg Prod.fst h).symm
      have h₂ : v = (State.allocate s (HeapObject.initialMPZ n)).2 := (congrArg Prod.snd h).symm
      subst h₁ h₂
      exact .natMPZ (Nat.le_of_not_lt hn)
    · intro h
      cases h with
      | natImmediate h => exact absurd h hn
      | natMPZ => rfl

/-- The post-state and value of `Int.ofNat` on `v`, which represents `n` (`IntOfNatResult`): one
fresh MPZ object for `n` from `2^31` below `bound`, otherwise `v` with the state kept. -/
def intOfNatResult? (s : rt.State) (n : Nat) (v : rt.Value) : rt.State × rt.Value :=
  if 2 ^ 31 ≤ n ∧ n < bound then State.allocate s (HeapObject.initialMPZ n) else (s, v)

/-- `intOfNatResult?` computes `IntOfNatResult`.

The two cases of the bound are decided by `ite_eq_left`/`ite_eq_right` and the side conditions
come from `Nat.not_lt` and `Nat.lt_or_ge`, without `simp` or `omega`, so no proof term holds
`2 ^ 31` or `bound` as a literal. -/
theorem intOfNatResult?_iff {s s' : rt.State} {n : Nat} {v r : rt.Value} :
    intOfNatResult? s n v = (s', r) ↔ IntOfNatResult s n v s' r := by
  unfold IntOfNatResult
  by_cases hn : 2 ^ 31 ≤ n ∧ n < bound
  · rw [show intOfNatResult? s n v = State.allocate s (HeapObject.initialMPZ n) from ite_eq_left hn]
    constructor
    · intro h
      exact .inr ⟨hn.1, hn.2, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · rintro (⟨h, -⟩ | ⟨-, -, rfl, rfl⟩)
      · exact h.elim (fun h => absurd h (Nat.not_lt.2 hn.1)) (fun h => absurd hn.2 (Nat.not_lt.2 h))
      · rfl
  · rw [show intOfNatResult? s n v = (s, v) from ite_eq_right hn]
    constructor
    · intro h
      cases h
      exact .inl ⟨(Nat.lt_or_ge n (2 ^ 31)).imp_right fun h1 => Nat.not_lt.1 fun h2 => hn ⟨h1, h2⟩,
        rfl, rfl⟩
    · rintro (⟨-, rfl, rfl⟩ | ⟨h, h', -⟩)
      · rfl
      · exact absurd ⟨h, h'⟩ hn

/-- The post-state and value of an `Int`-valued extern whose value is `i` (`IntResult`): the
state kept and the tagged payload of a small `i`, otherwise one fresh MPZ object of `i`. -/
def intResult? (s : rt.State) (i : Int) : rt.State × rt.Value :=
  if IntSmall i then (s, .tagged (intPayload i)) else State.allocate s (intObject i)

/-- `intResult?` computes `IntResult`. -/
theorem intResult?_iff {s s' : rt.State} {i : Int} {r : rt.Value} :
    intResult? s i = (s', r) ↔ IntResult s i s' r := by
  unfold IntResult
  by_cases small : IntSmall i
  · rw [show intResult? s i = (s, .tagged (intPayload i)) from ite_eq_left small]
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inl ⟨small, rfl, rfl⟩
    · rintro (⟨-, rfl, rfl⟩ | ⟨big, -, -⟩)
      · rfl
      · exact absurd small big
  · rw [show intResult? s i = State.allocate s (intObject i) from ite_eq_right small]
    constructor
    · intro h
      exact .inr ⟨small, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · rintro (⟨k, -, -⟩ | ⟨-, rfl, rfl⟩)
      · exact absurd k small
      · rfl

/-- The `Int`s that the values `vs` represent at `s`, one by one (`intOf?`, `IntReps`). -/
def intsOf? (s : rt.State) : List rt.Value → Option (List Int)
  | [] => some []
  | v :: vs => (intOf? s v).bind fun i => (intsOf? s vs).map (i :: ·)

/-- `intsOf?` decodes `IntReps`. -/
theorem intsOf?_iff {s : rt.State} : ∀ {vs : List rt.Value} {is : List Int},
    intsOf? s vs = some is ↔ IntReps s is vs
  | [], is => by
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact .nil
    · intro h
      cases h
      rfl
  | v :: vs, is => by
    constructor
    · intro h
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨is', his, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons (intOf?_iff.1 hi) (intsOf?_iff.1 his)
    · intro h
      cases h with
      | cons head tail =>
        simp only [intsOf?, intOf?_iff.2 head, intsOf?_iff.2 tail, Option.bind_some,
          Option.map_some]

/-- The operation of `IntOp` whose extern is `f`, if any. -/
def intOp? (f : Name) : Option IntOp :=
  IntOp.all.find? fun op => decide (op.name = f)

/-- The operation found for a name has that name as its extern. -/
theorem intOp?_name {f : Name} {op : IntOp} (h : intOp? f = some op) : op.name = f := by
  have found := List.find?_some h
  exact of_decide_eq_true found

/-- A name outside `IntOp.names` has no operation. -/
theorem intOp?_eq_none {f : Name} (h : f ∉ IntOp.names) : intOp? f = none :=
  List.find?_eq_none.2 fun op _ same => h (of_decide_eq_true same ▸ IntOp.mem_names op)

/-- The extern of every operation finds that operation. -/
theorem intOp?_of_name (op : IntOp) : intOp? op.name = some op := by
  cases op <;> decide

/-- The post-state and value of the step of `op` on `vs` whose value is `i` (`IntOp.Result`): the
retained argument `.heap a` with its count incremented by one when `op.retained? vs = some a` and
the object is present, otherwise the built result `intResult? s i`. -/
def intStep? (op : IntOp) (vs : List rt.Value) (s : rt.State) (i : Int) :
    Option (rt.State × rt.Value) :=
  match op.retained? vs with
  | some a => (s.heap a).map fun o =>
      (State.replaceObject s a (o.withReferences (o.header.references.increment 1)), .heap a)
  | none => some (intResult? s i)

/-- `intStep?` computes `IntOp.Result`. -/
theorem intStep?_iff {op : IntOp} {vs : List rt.Value} {s s' : rt.State} {i : Int}
    {r : rt.Value} : intStep? op vs s i = some (s', r) ↔ op.Result vs s i s' r := by
  unfold intStep? IntOp.Result
  cases op.retained? vs with
  | some a =>
    dsimp only
    constructor
    · intro h
      obtain ⟨o, found, same⟩ := Option.map_eq_some_iff.1 h
      cases same
      exact ⟨rfl, .heap found⟩
    · rintro ⟨rfl, step⟩
      cases step with
      | heap found => rw [found, Option.map_some]
  | none =>
    dsimp only
    rw [Option.some.injEq]
    exact intResult?_iff

/-- The post-state and value of the step of `Nat.mod` on `va` and `vb` whose value is `n`
(`NatModResult`): the retained argument `.heap a` with its count incremented by one when
`natModRetained? va vb = some a` and the object is present, otherwise `natResult? s n`. -/
def natModStep? (va vb : rt.Value) (s : rt.State) (n : Nat) : Option (rt.State × rt.Value) :=
  match natModRetained? va vb with
  | some a => (s.heap a).map fun o =>
      (State.replaceObject s a (o.withReferences (o.header.references.increment 1)), .heap a)
  | none => some (natResult? s n)

/-- `natModStep?` computes `NatModResult`. -/
theorem natModStep?_iff {va vb : rt.Value} {s s' : rt.State} {n : Nat} {r : rt.Value} :
    natModStep? va vb s n = some (s', r) ↔ NatModResult va vb s n s' r := by
  unfold natModStep? NatModResult
  cases natModRetained? va vb with
  | some a =>
    dsimp only
    constructor
    · intro h
      obtain ⟨o, found, same⟩ := Option.map_eq_some_iff.1 h
      cases same
      exact ⟨rfl, .heap found⟩
    · rintro ⟨rfl, step⟩
      cases step with
      | heap found => rw [found, Option.map_some]
  | none =>
    dsimp only
    rw [Option.some.injEq]
    exact natResult?_iff

/-- The state after the reference of `lean_nat_abs` to the argument `va` of `Int.natAbs` on `i`
(`NatAbsKept`): for a nonnegative heap argument whose object is present and whose count, once
incremented, drops without a release, the state with that count; otherwise the state. -/
def natAbsKept? (i : Int) (va : rt.Value) (s : rt.State) : Option rt.State :=
  match va with
  | .heap a =>
    if 0 ≤ i then
      (s.heap a).bind fun o =>
        (o.header.references.increment 1).decrementNonfinal.map fun references =>
          State.replaceObject
            (State.replaceObject s a (o.withReferences (o.header.references.increment 1))) a
            ((o.withReferences (o.header.references.increment 1)).withReferences references)
    else some s
  | _ => some s

/-- `natAbsKept?` computes `NatAbsKept`. -/
theorem natAbsKept?_iff {i : Int} {va : rt.Value} {s kept : rt.State} :
    natAbsKept? i va s = some kept ↔ NatAbsKept i va s kept := by
  cases va with
  | heap a =>
    by_cases nonnegative : 0 ≤ i
    · simp only [natAbsKept?, NatAbsKept, nonnegative, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨o, found, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨references, decrement, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨_, .heap found, .heap (by simp [State.replaceObject, Heap.insert]) decrement⟩
      · rintro ⟨_, increment, drop⟩
        cases increment with
        | heap found =>
          cases drop with
          | heap lookup decrement =>
            simp only [State.replaceObject, Heap.insert, ↓reduceIte, Option.some.injEq] at lookup
            subst lookup
            rw [found, Option.bind_some]
            exact Option.map_eq_some_iff.2 ⟨_, decrement, rfl⟩
    · simp only [natAbsKept?, NatAbsKept, nonnegative, ↓reduceIte, Option.some.injEq]
      exact eq_comm
  | _ =>
    simp only [natAbsKept?, NatAbsKept, Option.some.injEq]
    exact eq_comm

/-- The state of `natAbsKept?` has the locals of `s`. -/
theorem natAbsKept?_locals {i : Int} {va : rt.Value} {s kept : rt.State}
    (h : natAbsKept? i va s = some kept) : State.locals kept = State.locals s := by
  unfold natAbsKept? at h
  split at h
  · split at h
    · obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨references, -, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      rfl
    · cases h
      rfl
  · cases h
    rfl

/-- The post-state and value of the `Int` arithmetic extern `op` on `vs` (`Model.Prim.intArith`):
the `IntOp.Result` (`intStep?`) of the meaning `op.eval` on the `Int`s that the arguments
represent. -/
def intArith? (op : IntOp) (vs : List rt.Value) (s : rt.State) : Option (rt.State × rt.Value) :=
  (intsOf? s vs).bind fun is => (op.eval is).bind (intStep? op vs s)

/-- The literal summary of the 64-bit runtime (`LiteralEvaluation`). -/
def literal? : LitValue → rt.State → Option (rt.State × rt.Value)
  | .nat n, s => some (natResult? s n)
  | .str t, s => some (State.allocate s (HeapObject.initialString t))
  | .uint8 v, s => some (s, .scalar (.uint8 v))
  | .uint16 v, s => some (s, .scalar (.uint16 v))
  | .uint32 v, s => some (s, .scalar (.uint32 v))
  | .uint64 v, s => some (s, .scalar (.uint64 v))
  | .usize v, s => some (s, .scalar (.usize v))

/-- `literal?` computes the literal relation of the source model. -/
theorem literal?_iff {l : LitValue} {s s' : rt.State} {v : rt.Value} :
    literal? l s = some (s', v) ↔ rt.literal l s s' v := by
  show _ ↔ LiteralEvaluation RuntimeLimits.lean64 l s s' v
  constructor
  · intro h
    cases l with
    | nat n => exact natResult?_iff.1 (Option.some.inj h)
    | str t =>
      have h := Option.some.inj h
      have h₁ : s' = (State.allocate s (HeapObject.initialString t)).1 := by rw [h]
      have h₂ : v = (State.allocate s (HeapObject.initialString t)).2 := by rw [h]
      subst h₁ h₂
      exact .string
    | _ =>
      simp only [literal?, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      first | exact .uint8 | exact .uint16 | exact .uint32 | exact .uint64 | exact .usize
  · intro h
    cases h with
    | natImmediate hn => exact congrArg some (natResult?_iff.2 (.natImmediate hn))
    | natMPZ hn => exact congrArg some (natResult?_iff.2 (.natMPZ hn))
    | _ => rfl

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

-- The equation lemmas of the thirty-six name patterns (`primBase?.eq_1`, …, generated at their
-- first use) take more than the default heartbeats.
set_option maxHeartbeats 600000 in
/-- The primitive summary of the externs outside the header table: each `Nat` extern, `Int`
comparison and `Int.ofNat` by its kernel function on the represented arguments, `USize.toNat`
and `UInt64.toNat` on a word below `bound` by the tagged `Nat` of the word, `UInt8.toNat`,
`UInt16.toNat` and `UInt32.toNat` on every word by the tagged `Nat` of the word, `UInt8.ofNat`,
`UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat`, `USize.ofNat`, `Int8.ofNat`, `Int16.ofNat`,
`Int32.ofNat`, `Int64.ofNat` and `ISize.ofNat` on a tagged `Nat` below `bound` by the unboxed word
of the `Nat`, `Int8.ofInt`, `Int16.ofInt`, `Int32.ofInt`, `Int64.ofInt` and `ISize.ofInt` on a
tagged payload below `2 ^ 32` by the unboxed word of its small `Int` (`intOfPayload`),
`UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec` and `USize.ofBitVec` on
a tagged `Nat` below `bound` by the unboxed word of the `Nat`, `getObjTagNat` by the tagged constructor tag of
its second argument (`objectTag?`, `Model.Prim`), every other call
`none`. The string components of the name are compared by their UTF-8 bytes (`EmitC.Utf8.decEq`,
which is `instDecidableEqString` by `EmitC.Utf8.decEq_eq`). -/
def primBase? : Name → List rt.Value → rt.State → Option (rt.State × rt.Value)
  | ``Nat.add, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a + b)
  | ``Nat.sub, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a - b)
  | ``Nat.mul, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a * b)
  | ``Nat.decEq, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (s, boolVal (decide (a = b)))
  | ``Nat.decLt, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (s, boolVal (decide (a < b)))
  | ``Nat.decLe, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => (s, boolVal (decide (a ≤ b)))
  | ``Int.decEq, [va, vb], s =>
    (intOf? s va).bind fun a => (intOf? s vb).map fun b => (s, boolVal (decide (a = b)))
  | ``Int.decLt, [va, vb], s =>
    (intOf? s va).bind fun a => (intOf? s vb).map fun b => (s, boolVal (decide (a < b)))
  | ``Int.decLe, [va, vb], s =>
    (intOf? s va).bind fun a => (intOf? s vb).map fun b => (s, boolVal (decide (a ≤ b)))
  | ``Int.ofNat, [va], s => (natOf? s va).map fun n => intOfNatResult? s n va
  | ``USize.toNat, [.scalar (.usize n)], s =>
    if n.toNat < bound then some (s, .tagged n.toNat) else none
  | ``UInt8.toNat, [.scalar (.uint8 w)], s => some (s, .tagged w.toNat)
  | ``UInt16.toNat, [.scalar (.uint16 w)], s => some (s, .tagged w.toNat)
  | ``UInt32.toNat, [.scalar (.uint32 w)], s => some (s, .tagged w.toNat)
  | ``UInt64.toNat, [.scalar (.uint64 n)], s =>
    if n.toNat < bound then some (s, .tagged n.toNat) else none
  | ``UInt8.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint8 (UInt8.ofNat n))) else none
  | ``UInt16.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint16 (UInt16.ofNat n))) else none
  | ``UInt32.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint32 (UInt32.ofNat n))) else none
  | ``UInt64.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint64 (UInt64.ofNat n))) else none
  | ``USize.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.usize (UInt64.ofNat n))) else none
  | ``Int8.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint8 (UInt8.ofNat n))) else none
  | ``Int16.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint16 (UInt16.ofNat n))) else none
  | ``Int32.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint32 (UInt32.ofNat n))) else none
  | ``Int64.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint64 (UInt64.ofNat n))) else none
  | ``ISize.ofNat, [.tagged n], s =>
    if n < bound then some (s, .scalar (.usize (UInt64.ofNat n))) else none
  | ``Int8.ofInt, [.tagged p], s =>
    if p < 2 ^ 32 then some (s, .scalar (.uint8 (ScalarKind.uint8.ofIntWord (intOfPayload p))))
    else none
  | ``Int16.ofInt, [.tagged p], s =>
    if p < 2 ^ 32 then some (s, .scalar (.uint16 (ScalarKind.uint16.ofIntWord (intOfPayload p))))
    else none
  | ``Int32.ofInt, [.tagged p], s =>
    if p < 2 ^ 32 then some (s, .scalar (.uint32 (ScalarKind.uint32.ofIntWord (intOfPayload p))))
    else none
  | ``Int64.ofInt, [.tagged p], s =>
    if p < 2 ^ 32 then some (s, .scalar (.uint64 (ScalarKind.uint64.ofIntWord (intOfPayload p))))
    else none
  | ``ISize.ofInt, [.tagged p], s =>
    if p < 2 ^ 32 then some (s, .scalar (.usize (ScalarKind.usize.ofIntWord (intOfPayload p))))
    else none
  | ``UInt8.ofBitVec, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint8 (UInt8.ofNat n))) else none
  | ``UInt16.ofBitVec, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint16 (UInt16.ofNat n))) else none
  | ``UInt32.ofBitVec, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint32 (UInt32.ofNat n))) else none
  | ``UInt64.ofBitVec, [.tagged n], s =>
    if n < bound then some (s, .scalar (.uint64 (UInt64.ofNat n))) else none
  | ``USize.ofBitVec, [.tagged n], s =>
    if n < bound then some (s, .scalar (.usize (UInt64.ofNat n))) else none
  | ``getObjTagNat, [_, v], s =>
    (objectTag? s v).map fun t => (s, .tagged t)
  | _, _, _ => none

/-- The primitive summary of the externs outside the header table and the `Int` arithmetic:
`Nat.div` on two arguments by its kernel function on the represented arguments
(`Model.Prim.natDiv`), `Nat.mod` on two arguments by `natModStep?` (`Model.Prim.natMod`),
`Int.natAbs` on one argument by its kernel function on the represented argument after
`natAbsKept?` (`Model.Prim.intNatAbs`), `Nat.land`, `Nat.lor` and `Nat.xor` on two arguments by
their kernel functions on the represented arguments (`Model.Prim.natLand`, `natLor`, `natXor`),
`Nat.shiftRight` on two arguments by its kernel function on the represented arguments whose
shift is below `2 ^ 32` or whose result is `0` (`Model.Prim.natShiftRight`), every other call
by `primBase?`. The string components of the name are compared by their UTF-8 bytes, as in
`primBase?`. -/
def primNat? : Name → List rt.Value → rt.State → Option (rt.State × rt.Value)
  | ``Nat.div, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a / b)
  | ``Nat.mod, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).bind fun b => natModStep? va vb s (a % b)
  | ``Int.natAbs, [va], s =>
    (intOf? s va).bind fun i => (natAbsKept? i va s).map fun kept => natResult? kept i.natAbs
  | ``Nat.land, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a &&& b)
  | ``Nat.lor, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a ||| b)
  | ``Nat.xor, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).map fun b => natResult? s (a ^^^ b)
  | ``Nat.shiftRight, [va, vb], s =>
    (natOf? s va).bind fun a => (natOf? s vb).bind fun b =>
      if b < 2 ^ 32 ∨ a >>> b = 0 then some (natResult? s (a >>> b)) else none
  | f, vs, s => primBase? f vs s

end ByteComparisons

/-- The primitive summary of the externs without a header row: the `Int` arithmetic of `IntOp`
by `intArith?`, the others by `primNat?`. -/
def primExtern? (f : Name) (vs : List rt.Value) (s : rt.State) : Option (rt.State × rt.Value) :=
  match intOp? f with
  | some op => intArith? op vs s
  | none => primNat? f vs s

/-- The primitive summary: each modeled extern by its kernel function on the represented
arguments (`Model.Prim`): a header-row extern by its row (`rowCall?`), the others by
`primExtern?` at the extern of their C function (`canonical`); every other call `none`. -/
def prim? (f : Name) (vs : List rt.Value) (s : rt.State) : Option (rt.State × rt.Value) :=
  match rowCall? f vs with
  | some r => some (s, r)
  | none => primExtern? (canonical f) vs s

/-- `primBase?` answers only primitive steps. -/
theorem prim_of_primBase? {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : primBase? f vs s = some (s', v)) : prim f vs s s' v := by
  unfold primBase? at h
  split at h
  all_goals first
    | (obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
       first
         | exact .natAdd (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
         | exact .natSub (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
         | exact .natMul (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
         | (cases h
            first
              | exact .natDecEq (natOf?_iff.1 ha) (natOf?_iff.1 hb)
              | exact .natDecLt (natOf?_iff.1 ha) (natOf?_iff.1 hb)
              | exact .natDecLe (natOf?_iff.1 ha) (natOf?_iff.1 hb)
              | exact .intDecEq (intOf?_iff.1 ha) (intOf?_iff.1 hb)
              | exact .intDecLt (intOf?_iff.1 ha) (intOf?_iff.1 hb)
              | exact .intDecLe (intOf?_iff.1 ha) (intOf?_iff.1 hb)))
    | (obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
       exact .intOfNat (natOf?_iff.1 hn) (intOfNatResult?_iff.1 h))
    | (obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h
       cases h
       exact .objTagNat ht)
    | (split at h
       · cases h
         first
           | exact .usizeToNat ‹_›
           | exact .uint64ToNat ‹_›
           | exact .uintOfNat (kind := .uint8) (signed := false) rfl ‹_›
           | exact .uintOfNat (kind := .uint16) (signed := false) rfl ‹_›
           | exact .uintOfNat (kind := .uint32) (signed := false) rfl ‹_›
           | exact .uintOfNat (kind := .uint64) (signed := false) rfl ‹_›
           | exact .uintOfNat (kind := .usize) (signed := false) rfl ‹_›
           | exact .uintOfNat (kind := .uint8) (signed := true) rfl ‹_›
           | exact .uintOfNat (kind := .uint16) (signed := true) rfl ‹_›
           | exact .uintOfNat (kind := .uint32) (signed := true) rfl ‹_›
           | exact .uintOfNat (kind := .uint64) (signed := true) rfl ‹_›
           | exact .uintOfNat (kind := .usize) (signed := true) rfl ‹_›
           | exact .intOfInt_tagged (kind := .uint8) rfl ‹_›
           | exact .intOfInt_tagged (kind := .uint16) rfl ‹_›
           | exact .intOfInt_tagged (kind := .uint32) rfl ‹_›
           | exact .intOfInt_tagged (kind := .uint64) rfl ‹_›
           | exact .intOfInt_tagged (kind := .usize) rfl ‹_›
           | exact .uintOfBitVec (kind := .uint8) rfl ‹_›
           | exact .uintOfBitVec (kind := .uint16) rfl ‹_›
           | exact .uintOfBitVec (kind := .uint32) rfl ‹_›
           | exact .uintOfBitVec (kind := .uint64) rfl ‹_›
           | exact .uintOfBitVec (kind := .usize) rfl ‹_›
       · cases h)
    | (cases h
       first
         | exact .uintToNat (kind := .uint8) rfl rfl
         | exact .uintToNat (kind := .uint16) rfl rfl
         | exact .uintToNat (kind := .uint32) rfl rfl)
    | cases h

/-- A primitive step of a name without a row call, outside the `Int` arithmetic (`IntOp.names`)
and other than `Nat.div`, `Nat.mod`, `Int.natAbs`, `Nat.land`, `Nat.lor`, `Nat.xor` and
`Nat.shiftRight`, that is its own canonical name is answered by `primBase?`. -/
theorem primBase?_of_prim {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : prim f vs s s' v) (same : f = canonical f) (row : rowCall? f vs = none)
    (int : f ∉ IntOp.names) (div : f ≠ ``Nat.div) (mod : f ≠ ``Nat.mod)
    (abs : f ≠ ``Int.natAbs) (land : f ≠ ``Nat.land) (lor : f ≠ ``Nat.lor)
    (xor : f ≠ ``Nat.xor) (shiftRight : f ≠ ``Nat.shiftRight) :
    primBase? f vs s = some (s', v) := by
  cases h with
  | row call => rw [row] at call; cases call
  | cAlias named ne _ => exact absurd (same.trans named) ne
  | intArith => exact absurd (IntOp.mem_names _) int
    | natAdd ha hb hr =>
      exact (primBase?.eq_1 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | natSub ha hb hr =>
      exact (primBase?.eq_2 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | natMul ha hb hr =>
      exact (primBase?.eq_3 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | natDecEq ha hb =>
      exact (primBase?.eq_4 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | natDecLt ha hb =>
      exact (primBase?.eq_5 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | natDecLe ha hb =>
      exact (primBase?.eq_6 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | intDecEq ha hb =>
      exact (primBase?.eq_7 _ _ _).trans (by
        simp only [intOf?_iff.2 ha, intOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | intDecLt ha hb =>
      exact (primBase?.eq_8 _ _ _).trans (by
        simp only [intOf?_iff.2 ha, intOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | intDecLe ha hb =>
      exact (primBase?.eq_9 _ _ _).trans (by
        simp only [intOf?_iff.2 ha, intOf?_iff.2 hb, Option.bind_some, Option.map_some])
    | intOfNat ha hr =>
      exact (primBase?.eq_10 _ _).trans (by
        simp only [natOf?_iff.2 ha, Option.map_some, intOfNatResult?_iff.2 hr])
    | usizeToNat small => exact (primBase?.eq_11 _ _).trans (ite_eq_left small)
    | uintToNat named word =>
      obtain rfl := Source.ScalarKind.scalar_of_word? word
      rcases Source.ScalarKind.narrowToNat?_eq_some named with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact primBase?.eq_12 _ _
      · exact primBase?.eq_13 _ _
      · exact primBase?.eq_14 _ _
    | uint64ToNat small => exact (primBase?.eq_15 _ _).trans (ite_eq_left small)
    | @uintOfNat _ kind _ _ signed named small =>
      subst named
      cases kind <;> cases signed
      · exact (primBase?.eq_16 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_21 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_17 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_22 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_18 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_23 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_19 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_24 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_20 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_25 _ _).trans (ite_eq_left small)
    | @intOfInt _ kind _ i named small =>
      subst named
      have payload := intOfPayload_intPayload small
      cases kind
      · exact (primBase?.eq_26 _ _).trans
          ((ite_eq_left (intPayload_lt i)).trans (by rw [payload]; rfl))
      · exact (primBase?.eq_27 _ _).trans
          ((ite_eq_left (intPayload_lt i)).trans (by rw [payload]; rfl))
      · exact (primBase?.eq_28 _ _).trans
          ((ite_eq_left (intPayload_lt i)).trans (by rw [payload]; rfl))
      · exact (primBase?.eq_29 _ _).trans
          ((ite_eq_left (intPayload_lt i)).trans (by rw [payload]; rfl))
      · exact (primBase?.eq_30 _ _).trans
          ((ite_eq_left (intPayload_lt i)).trans (by rw [payload]; rfl))
    | @uintOfBitVec _ kind _ _ named small =>
      subst named
      cases kind
      · exact (primBase?.eq_31 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_32 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_33 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_34 _ _).trans (ite_eq_left small)
      · exact (primBase?.eq_35 _ _).trans (ite_eq_left small)
    | objTagNat read => exact (primBase?.eq_36 _ _ _).trans (by simp only [read, Option.map_some])
  | natDiv => exact absurd rfl div
  | natMod => exact absurd rfl mod
  | intNatAbs => exact absurd rfl abs
  | natLand => exact absurd rfl land
  | natLor => exact absurd rfl lor
  | natXor => exact absurd rfl xor
  | natShiftRight => exact absurd rfl shiftRight

/-- `primNat?` answers only primitive steps. -/
theorem prim_of_primNat? {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : primNat? f vs s = some (s', v)) : prim f vs s s' v := by
  unfold primNat? at h
  split at h
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
    exact .natDiv (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    exact .natMod (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natModStep?_iff.1 h)
  · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨kept, hk, h⟩ := Option.map_eq_some_iff.1 h
    exact .intNatAbs (intOf?_iff.1 hi) (natAbsKept?_iff.1 hk) (natResult?_iff.1 h)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
    exact .natLand (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
    exact .natLor (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
    exact .natXor (natOf?_iff.1 ha) (natOf?_iff.1 hb) (natResult?_iff.1 h)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · exact .natShiftRight (natOf?_iff.1 ha) (natOf?_iff.1 hb) ‹_›
        (natResult?_iff.1 (Option.some.inj h))
    · cases h
  · exact prim_of_primBase? h

/-- A primitive step of a name without a row call, outside the `Int` arithmetic (`IntOp.names`),
that is its own canonical name is answered by `primNat?`. -/
theorem primNat?_of_prim {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : prim f vs s s' v) (same : f = canonical f) (row : rowCall? f vs = none)
    (int : f ∉ IntOp.names) : primNat? f vs s = some (s', v) := by
  by_cases div : f = ``Nat.div
  · subst div
    generalize named : ``Nat.div = g at h
    cases h with
    | natDiv ha hb hr =>
      exact (primNat?.eq_1 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases mod : f = ``Nat.mod
  · subst mod
    generalize named : ``Nat.mod = g at h
    cases h with
    | natMod ha hb hr =>
      exact (primNat?.eq_2 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, natModStep?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases abs : f = ``Int.natAbs
  · subst abs
    generalize named : ``Int.natAbs = g at h
    cases h with
    | intNatAbs ha hk hr =>
      exact (primNat?.eq_3 _ _).trans (by
        simp only [intOf?_iff.2 ha, Option.bind_some, natAbsKept?_iff.2 hk]
        exact congrArg some (natResult?_iff.2 hr))
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases land : f = ``Nat.land
  · subst land
    generalize named : ``Nat.land = g at h
    cases h with
    | natLand ha hb hr =>
      exact (primNat?.eq_4 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases lor : f = ``Nat.lor
  · subst lor
    generalize named : ``Nat.lor = g at h
    cases h with
    | natLor ha hb hr =>
      exact (primNat?.eq_5 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases xor : f = ``Nat.xor
  · subst xor
    generalize named : ``Nat.xor = g at h
    cases h with
    | natXor ha hb hr =>
      exact (primNat?.eq_6 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, Option.map_some,
          natResult?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  by_cases shiftRight : f = ``Nat.shiftRight
  · subst shiftRight
    generalize named : ``Nat.shiftRight = g at h
    cases h with
    | natShiftRight ha hb guard hr =>
      exact (primNat?.eq_7 _ _ _).trans (by
        simp only [natOf?_iff.2 ha, natOf?_iff.2 hb, Option.bind_some, ite_eq_left guard,
          natResult?_iff.2 hr])
    | row call => subst named; rw [row] at call; cases call
    | cAlias c ne _ => subst named; exact absurd (same.trans c) ne
    | intArith => exact (int (named ▸ IntOp.mem_names _)).elim
    | @uintToNat _ kind _ _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfNat _ kind _ _ signed k _ =>
      subst named; cases kind <;> cases signed <;> exact absurd k (by decide)
    | @intOfInt _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | @uintOfBitVec _ kind _ _ k _ => subst named; cases kind <;> exact absurd k (by decide)
    | _ => exact absurd named (by decide)
  · unfold primNat?
    split
    · exact absurd rfl div
    · exact absurd rfl mod
    · exact absurd rfl abs
    · exact absurd rfl land
    · exact absurd rfl lor
    · exact absurd rfl xor
    · exact absurd rfl shiftRight
    · exact primBase?_of_prim h same row int div mod abs land lor xor shiftRight

/-- `primExtern?` answers only primitive steps. -/
theorem prim_of_primExtern? {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : primExtern? f vs s = some (s', v)) : prim f vs s s' v := by
  unfold primExtern? at h
  cases found : intOp? f with
  | none => rw [found] at h; exact prim_of_primNat? h
  | some op =>
    rw [found] at h
    obtain rfl := intOp?_name found
    obtain ⟨is, his, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    exact .intArith (intsOf?_iff.1 his) hi (intStep?_iff.1 h)

/-- A primitive step of a name without a row call that is its own canonical name is answered by
`primExtern?`. -/
theorem primExtern?_of_prim {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : prim f vs s s' v) (same : f = canonical f) (row : rowCall? f vs = none) :
    primExtern? f vs s = some (s', v) := by
  unfold primExtern?
  by_cases int : f ∈ IntOp.names
  · obtain ⟨op, -, rfl⟩ := List.mem_map.1 int
    obtain ⟨is, i, reps, eval, hr⟩ := Prim.intArith_inv h
    rw [intOp?_of_name op]
    show (intsOf? s vs).bind _ = _
    rw [intsOf?_iff.2 reps, Option.bind_some, eval, Option.bind_some, intStep?_iff.2 hr]
  · rw [intOp?_eq_none int]
    exact primNat?_of_prim h same row int

/-- `prim?` computes the primitive relation of the source model.

Both directions case on `rowCall? f vs` and state the value of `prim?` in each case from the
computed side, as `e : x = prim? f vs s` (`unfold prim?` and the row equation) or by rewriting the
goal; the hypothesis `prim? f vs s = some (s', v)` is never unfolded or split. The row case takes the equation
`some (s, r) = some (s', v)` apart with `Option.some.inj` and `Prod.mk.inj` instead of `cases`,
so the term holds no `noConfusion` or `HEq` step. -/
theorem prim?_iff {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value} :
    prim? f vs s = some (s', v) ↔ prim f vs s s' v := by
  constructor
  · intro h
    cases row : rowCall? f vs with
    | some r =>
      have e : some (s, r) = prim? f vs s := by
        unfold prim?
        rw [row]
        rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.trans h))
      exact .row row
    | none =>
      have e : primExtern? (canonical f) vs s = prim? f vs s := by
        unfold prim?
        rw [row]
      have step := prim_of_primExtern? (e.trans h)
      by_cases same : canonical f = f
      · exact same ▸ step
      · exact .cAlias rfl (Ne.symm same) step
  · intro h
    cases row : rowCall? f vs with
    | some r =>
      obtain ⟨rfl, rfl⟩ := Prim.of_rowCall? h row
      unfold prim?
      rw [row]
    | none =>
      have e : primExtern? (canonical f) vs s = prim? f vs s := by
        unfold prim?
        rw [row]
      refine e.symm.trans ?_
      by_cases same : f = canonical f
      · rw [← same]
        exact primExtern?_of_prim h same row
      · obtain ⟨member, idem⟩ := canonical_of_ne same
        exact primExtern?_of_prim (Prim.of_canonical h rfl same) idem.symm
          (Option.eq_none_iff_forall_ne_some.2 fun _ call =>
            not_mem_rowNames_of_mem_externNames _ member (rowCall?_mem call))

/-- The summaries of the source model: `literal?` and `prim?`. -/
def summaries : Summaries rt := { literal := literal?, call := prim? }

/-- Adequacy of the readback on the concrete source model, for every program accepted by the
guard: a call of the closed relation of `P` is exactly a call that the closed summaries of `P`
over `summaries` answer at some fuel. -/
theorem _root_.CertiLean.Source.Program.closedCall_iff_readback {P : Program}
    (hP : Guard.check P = true) (f : Name) (vs : List rt.Value) (s s' : rt.State) (v : rt.Value) :
    closedCall P.decls prim enter leave f vs s s' v ↔
      ∃ n, (closedSummaries P.decls summaries enter leave n).call f vs s = some (s', v) := by
  obtain ⟨hwf, hfrag⟩ := Guard.check_sound hP
  refine Readback.closedCall_iff (rt := rt) (prim := prim) (fun _ _ _ _ => literal?_iff)
    (fun _ _ _ _ _ => prim?_iff)
    (fun d hd vs s => ?_) hwf.names_nodup
    (fun d hd body hv => ⟨hwf.joins_scoped d hd body hv, hfrag.code d hd body hv⟩) f vs s s' v
  cases h : prim? d.name vs s with
  | none => exact h
  | some p => exact absurd (Prim.mem_primNames (prim?_iff.1 h)) (hwf.name_not_mem_primNames d hd)

/-! ## The semantic summaries of a program -/

/-- The semantic summaries of `P`: the literals of the model and `semCall` of the closed relation
of `P`. -/
noncomputable def semSummaries (P : Program) : Summaries rt :=
  { literal := literal?, call := semCall (closedCall P.decls prim enter leave) }

/-- The calls of `semSummaries P`. -/
theorem semSummaries_call (P : Program) :
    (semSummaries P).call = semCall (closedCall P.decls prim enter leave) := rfl

/-- The literals of `semSummaries P`. -/
theorem semSummaries_literal (P : Program) : (semSummaries P).literal = literal? := rfl

/-- **The fixed-point equation of the readback.** On a program accepted by the guard, the
semantic summary of a call is the primitive summary `prim?` or else the denotation of the
declaration of that name, whose own calls are answered by the semantic summaries. With
`semCall_eq_some_iff`, the call is a closed call exactly when this answers it. -/
theorem _root_.CertiLean.Source.Program.semCall_eq {P : Program} (hP : Guard.check P = true)
    (f : Name) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P.decls prim enter leave) f vs s =
      (prim? f vs s).or ((P.decls.find? (·.name == f)).bind fun d =>
        declDenote (semSummaries P) enter leave d vs s) := by
  obtain ⟨hwf, hfrag⟩ := Guard.check_sound hP
  refine Readback.semCall_closedCall (rt := rt) (prim := prim) (base := summaries)
    (fun _ _ _ _ => literal?_iff) (fun _ _ _ _ _ => prim?_iff) (fun d hd vs s => ?_)
    hwf.names_nodup (fun d hd body hv => ⟨hwf.joins_scoped d hd body hv, hfrag.code d hd body hv⟩)
    hwf.code (fun _ _ _ _ _ _ _ h₁ h₂ => Program.det hP h₁ h₂) f vs s
  cases h : prim? d.name vs s with
  | none => exact h
  | some p => exact absurd (Prim.mem_primNames (prim?_iff.1 h)) (hwf.name_not_mem_primNames d hd)

/-- A call of a modeled extern in a program accepted by the guard is its primitive
summary. -/
theorem _root_.CertiLean.Source.Program.semCall_prim {P : Program} (hP : Guard.check P = true)
    {f : Name} (hf : f ∈ primNames) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P.decls prim enter leave) f vs s = prim? f vs s := by
  obtain ⟨hwf, -⟩ := Guard.check_sound hP
  have hfind : P.decls.find? (·.name == f) = none := by
    rw [List.find?_eq_none]
    intro d hd he
    exact hwf.name_not_mem_primNames d hd (by simpa using (beq_iff_eq.1 he) ▸ hf)
  rw [Program.semCall_eq hP, hfind]
  cases prim? f vs s <;> rfl

/-- A call of the declaration `d` of a program accepted by the guard is the denotation of `d`
with the semantic summaries. -/
theorem _root_.CertiLean.Source.Program.semCall_decl {P : Program} (hP : Guard.check P = true)
    {d : Decl .impure} (hd : d ∈ P.decls) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P.decls prim enter leave) d.name vs s =
      declDenote (semSummaries P) enter leave d vs s := by
  obtain ⟨hwf, -⟩ := Guard.check_sound hP
  have hnone : prim? d.name vs s = none := by
    cases hq : prim? d.name vs s with
    | none => rfl
    | some p =>
      exact absurd (Prim.mem_primNames (prim?_iff.1 hq)) (hwf.name_not_mem_primNames d hd)
  rw [Program.semCall_eq hP, hnone, Option.none_or, find?_name_of_mem hwf.names_nodup hd]
  rfl

/-- A call of the name `f` that `find?` resolves to the declaration `d` of a program accepted by
the guard is the denotation of `d` with the semantic summaries. -/
theorem _root_.CertiLean.Source.Program.semCall_of_find? {P : Program}
    (hP : Guard.check P = true) {f : Name} {d : Decl .impure}
    (hfind : P.decls.find? (·.name == f) = some d) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P.decls prim enter leave) f vs s =
      declDenote (semSummaries P) enter leave d vs s := by
  have hd := List.mem_of_find?_eq_some hfind
  have hn : d.name = f := by simpa using List.find?_some hfind
  subst hn
  exact Program.semCall_decl hP hd vs s

/-- **The body equation of a call.** If `find?` resolves `f` to a declaration of a program accepted
by the guard with body `body` and parameters `ps`, a call of `f` binds `ps` to the arguments in a
fresh frame, denotes `body` with the semantic summaries and returns in `leave s`. -/
theorem _root_.CertiLean.Source.Program.semCall_body {P : Program} (hP : Guard.check P = true)
    {f : Name} {d : Decl .impure} {body : Code .impure} {ps : List (Param .impure)}
    (hfind : P.decls.find? (·.name == f) = some d) (hv : d.value = .code body)
    (hps : d.params = ps.toArray) (vs : List rt.Value) (s : rt.State) :
    semCall (closedCall P.decls prim enter leave) f vs s =
      (bindParams rt ps vs (enter s)).bind fun s₀ =>
        (denote (semSummaries P) body JoinDen.empty s₀).map fun p =>
          ((leave s p.2, p.1) : rt.State × rt.Value) := by
  rw [Program.semCall_of_find? hP hfind]
  refine (declDenote_code (rt := rt) (enter := enter) (leave := leave) _ d hv vs s).trans ?_
  rw [hps, List.toList_toArray] <;> rfl

/-- The post-state of `natResult?` has the locals of `s`. -/
theorem natResult?_locals (s : rt.State) (n : Nat) :
    State.locals (natResult? s n).1 = State.locals s := by
  unfold natResult?
  by_cases hn : n < bound
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    rfl

/-- The post-state of `intOfNatResult?` has the locals of `s`. -/
theorem intOfNatResult?_locals (s : rt.State) (n : Nat) (v : rt.Value) :
    State.locals (intOfNatResult? s n v).1 = State.locals s := by
  unfold intOfNatResult?
  by_cases hn : 2 ^ 31 ≤ n ∧ n < bound
  · simp only [hn, and_self, ↓reduceIte]
    rfl
  · simp only [hn, ↓reduceIte]

/-- The post-state of `intResult?` has the locals of `s`. -/
theorem intResult?_locals (s : rt.State) (i : Int) :
    State.locals (intResult? s i).1 = State.locals s := by
  unfold intResult?
  by_cases small : IntSmall i
  · simp only [small, ↓reduceIte]
  · simp only [small, ↓reduceIte]
    rfl

/-- The post-state of `intStep?` has the locals of `s`. -/
theorem intStep?_locals {op : IntOp} {vs : List rt.Value} {s s' : rt.State} {i : Int}
    {v : rt.Value} (h : intStep? op vs s i = some (s', v)) : State.locals s' = State.locals s := by
  unfold intStep? at h
  split at h
  · obtain ⟨o, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rfl
  · exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1)
      (Option.some.inj h)).symm.trans (intResult?_locals s i)

/-- The post-state of `natModStep?` has the locals of `s`. -/
theorem natModStep?_locals {va vb : rt.Value} {s s' : rt.State} {n : Nat} {v : rt.Value}
    (h : natModStep? va vb s n = some (s', v)) : State.locals s' = State.locals s := by
  unfold natModStep? at h
  split at h
  · obtain ⟨o, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rfl
  · exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1)
      (Option.some.inj h)).symm.trans (natResult?_locals s n)

/-- The primitive summary keeps the locals. -/
theorem prim?_locals {f : Name} {vs : List rt.Value} {s s' : rt.State} {v : rt.Value}
    (h : prim? f vs s = some (s', v)) : State.locals s' = State.locals s := by
  unfold prim? at h
  split at h
  · cases h
    rfl
  generalize canonical f = g at h
  unfold primExtern? at h
  split at h
  · unfold intArith? at h
    obtain ⟨is, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact intStep?_locals h
  unfold primNat? at h
  split at h
  · obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
    exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1) h).symm.trans
      (natResult?_locals s _)
  · obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact natModStep?_locals h
  · obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨kept, hk, h⟩ := Option.map_eq_some_iff.1 h
    exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1) h).symm.trans
      ((natResult?_locals kept _).trans (natAbsKept?_locals hk))
  iterate 3
    · obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
      exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1) h).symm.trans
        (natResult?_locals s _)
  · obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1)
        (Option.some.inj h)).symm.trans (natResult?_locals s _)
    · cases h
  unfold primBase? at h
  split at h
  all_goals first
    | (obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
       first
         | exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1) h).symm.trans
             (natResult?_locals s _)
         | (cases h; rfl))
    | (obtain ⟨n, -, h⟩ := Option.map_eq_some_iff.1 h
       exact (congrArg (fun p : rt.State × rt.Value => State.locals p.1) h).symm.trans
         (intOfNatResult?_locals s n _))
    | (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
       cases h
       rfl)
    | (split at h
       · cases h
         rfl
       · cases h)
    | (cases h; rfl)
    | cases h

/-- A closed call keeps the caller's locals: the externs keep them and a body returns in
`leave s`. -/
theorem closedCall_locals {P : List (Decl .impure)} {f : Name} {vs : List rt.Value}
    {s s' : rt.State} {v : rt.Value} (h : closedCall P prim enter leave f vs s s' v) :
    State.locals s' = State.locals s := by
  rcases closedCall_cases h with hp | ⟨d, -, -, -, -, s₀, s₁, -, -, rfl⟩
  · exact prim?_locals (prim?_iff.2 hp)
  · rfl

/-- An answer of the semantic summary keeps the caller's locals. -/
theorem semCall_locals {P : List (Decl .impure)} {f : Name} {vs : List rt.Value}
    {s s' : rt.State} {v : rt.Value}
    (h : semCall (closedCall P prim enter leave) f vs s = some (s', v)) :
    State.locals s' = State.locals s :=
  closedCall_locals (semCall_sound h)

end CertiLean.Source.Model
