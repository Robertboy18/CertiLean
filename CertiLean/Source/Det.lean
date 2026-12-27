/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed
public import CertiLean.Source.Guard

/-!
# Determinism of closed programs of the fragment

A closed call of a program accepted by the guard has one final state and one result, provided the
primitive relation and literal evaluation of the model are deterministic and every primitive is
in `primNames`. Unique declaration names (`Program.WF.names_nodup`) and declaration names outside
`primNames` (`Program.WF.name_not_mem_primNames`) are both needed: `Source.Negative.dup_not_det`
and `Source.Negative.clash_not_det` are the counterexamples without them.

* `CallRel.Agree`, `CallRel.Det`, `LiteralDet`: agreement of two call relations, determinism of
  one, and determinism of literal evaluation.
* `evalLet_agree`, `exec_agree`: an F0⁻ `let` value and a body in `CodeInFragment` evaluate to
  the same state and result under two agreeing call relations, in a join environment whose join
  points have bodies in the fragment (`JoinsInFragment`). The proof of `exec_agree` is by
  induction on the run.
* `closedCall_det`: the closed relation is deterministic, by induction on the closed relation
  with the invariant "every other run of the same call agrees", inverted by `closedCall_cases`.
* `Program.closedCall_det`: the same for a program accepted by `Guard.check`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

variable {rt : RuntimeModel}

/-- Two call relations agree: a call of `f` on `vs` from `s` under `R₁` and the same call under
`R₂` end in the same state with the same result. -/
def CallRel.Agree (R₁ R₂ : CallRel rt) : Prop :=
  ∀ f vs s s₁ r₁ s₂ r₂, R₁ f vs s s₁ r₁ → R₂ f vs s s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂

/-- A call relation is deterministic: it agrees with itself. -/
def CallRel.Det (R : CallRel rt) : Prop := CallRel.Agree R R

/-- Literal evaluation of `rt` is deterministic. -/
def LiteralDet (rt : RuntimeModel) : Prop :=
  ∀ l s s₁ v₁ s₂ v₂, rt.literal l s s₁ v₁ → rt.literal l s s₂ v₂ → s₁ = s₂ ∧ v₁ = v₂

/-- With unique names, two declarations of `P` with the same name are equal. -/
theorem eq_of_mem_of_name_eq {P : List (Decl .impure)} (h : (P.map (·.name)).Nodup)
    {d d' : Decl .impure} (hd : d ∈ P) (hd' : d' ∈ P) (he : d.name = d'.name) : d = d' := by
  induction P with
  | nil => cases hd
  | cons a P ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 hd with rfl | h₁ <;> rcases List.mem_cons.1 hd' with rfl | h₂
    · rfl
    · exact absurd ⟨d', h₂, he.symm⟩ h.1
    · exact absurd ⟨d, h₁, he⟩ h.1
    · exact ih h.2 h₁ h₂

/-- Inversion of a full application: the arguments evaluate and the call relation answers. -/
theorem evalLet_fap_inv {s s' : rt.State} {ty : Expr} {f : Name} {args : Array (Arg .impure)}
    {v : rt.Value} (h : EvalLet rt s ty (.fap f args) s' v) :
    ∃ vs, EvalArgs rt s args.toList vs ∧ rt.call f vs s s' v := by
  cases h with
  | fullApply ha hc => exact ⟨_, ha, hc⟩

/-- An F0⁻ `let` value evaluates to the same state and value under two agreeing call
relations. -/
theorem evalLet_agree {R₁ R₂ : CallRel rt} (hlit : LiteralDet rt) (hcall : CallRel.Agree R₁ R₂)
    {callable : Name → Prop} {lv : LetValue .impure} (hv : LetInFragment callable lv)
    {s s₁ s₂ : rt.State} {ty : Expr} {v₁ v₂ : rt.Value}
    (h₁ : EvalLet (withCall rt R₁) s ty lv s₁ v₁) (h₂ : EvalLet (withCall rt R₂) s ty lv s₂ v₂) :
    s₁ = s₂ ∧ v₁ = v₂ := by
  cases hv with
  | lit _ =>
    exact hlit _ _ _ _ _ _ (EvalLet.literal_inv (rt := withCall rt R₁) h₁)
      (EvalLet.literal_inv (rt := withCall rt R₂) h₂)
  | fap _ =>
    obtain ⟨vs₁, ha₁, hc₁⟩ := evalLet_fap_inv h₁
    obtain ⟨vs₂, ha₂, hc₂⟩ := evalLet_fap_inv h₂
    have ha₁' : EvalArgs (withCall rt R₂) s _ vs₁ :=
      evalArgs_withCall (rt := withCall rt R₁) (c := R₂) ha₁
    have hv : vs₁ = vs₂ := EvalArgs.values_eq (rt := withCall rt R₂) ha₁' ha₂
    subst hv
    exact hcall _ _ _ _ _ _ _ hc₁ hc₂

/-- Every join point of `J` has a body in the fragment. -/
def JoinsInFragment (callable : Name → Prop) (J : JoinEnv) : Prop :=
  ∀ x decl, J x = some decl → CodeInFragment callable decl.value

/-- The empty join environment has no join points. -/
theorem JoinsInFragment.empty (callable : Name → Prop) : JoinsInFragment callable .empty :=
  fun _ _ h => nomatch h

/-- Binding a join point with a body in the fragment keeps `JoinsInFragment`. -/
theorem JoinsInFragment.insert {callable : Name → Prop} {J : JoinEnv} {decl : FunDecl .impure}
    (hJ : JoinsInFragment callable J) (hb : CodeInFragment callable decl.value) :
    JoinsInFragment callable (J.insert decl) := by
  intro x d h
  simp only [JoinEnv.insert] at h
  split at h
  · cases h
    exact hb
  · exact hJ x d h

/-- A body in the fragment, run from one state in a join environment whose join points have
bodies in the fragment, returns the same result in the same state under two agreeing call
relations. The proof is by induction on the first run (a jump reruns a join-point body). -/
theorem exec_agree {R : CallRel rt} (hlit : LiteralDet rt) (hcall : CallRel.Agree rt.call R)
    {callable : Name → Prop} {J : JoinEnv} {s : rt.State} {c : Code .impure}
    {res : ExecResult rt} (h₁ : Exec rt J s c res) :
    ∀ {r₁ s₁ r₂ s₂}, res = .returned r₁ s₁ → CodeInFragment callable c →
      JoinsInFragment callable J → Exec (withCall rt R) J s c (.returned r₂ s₂) →
      s₁ = s₂ ∧ r₁ = r₂ := by
  induction h₁ with
  | letStep hv₁ _ ih =>
    intro r₁ s₁ r₂ s₂ hres hc hJ h₂
    cases hc with
    | «let» hv hk =>
      obtain ⟨t₂, w₂, hv₂, hn₂⟩ := (Exec.let_iff _ _ _ _ _ _).1 h₂
      obtain ⟨ht, hw⟩ := evalLet_agree (R₁ := rt.call) hlit hcall hv hv₁ hv₂
      subst ht hw
      exact ih hres hk hJ hn₂
  | joinPoint _ ih =>
    intro r₁ s₁ r₂ s₂ hres hc hJ h₂
    cases hc with
    | jp hb hk => exact ih hres hk (hJ.insert hb) ((Exec.joinPoint_iff _ _ _ _ _ _).1 h₂)
  | jump hj₁ ha₁ hb₁ _ ih =>
    intro r₁ s₁ r₂ s₂ hres _ hJ h₂
    obtain ⟨d₂, vs₂, t₂, hj₂, ha₂, hb₂, he₂⟩ := (Exec.jump_iff _ _ _ _ _ _).1 h₂
    obtain rfl := Option.some.inj (hj₁.symm.trans hj₂)
    obtain rfl := EvalArgs.values_eq (rt := withCall rt R) (evalArgs_withCall ha₁) ha₂
    rw [bindParams_withCall] at hb₂
    obtain rfl := Option.some.inj (hb₁.symm.trans hb₂)
    exact ih hres (hJ _ _ hj₁) hJ he₂
  | cases hd₁ ht₁ hs₁ _ ih =>
    intro r₁ s₁ r₂ s₂ hres hc hJ h₂
    cases hc with
    | cases halts =>
      obtain ⟨d₂, t₂, b₂, hd₂, ht₂, hs₂, hb₂⟩ := (Exec.cases_iff _ _ _ _ _).1 h₂
      obtain rfl := Option.some.inj (hd₁.symm.trans hd₂)
      obtain rfl := Option.some.inj (ht₁.symm.trans ht₂)
      obtain rfl := Option.some.inj (hs₁.symm.trans hs₂)
      obtain ⟨alt, hm, rfl⟩ := selectAlt?_mem hs₁
      exact ih hres (halts alt hm) hJ hb₂
  | «return» hv₁ =>
    intro r₁ s₁ r₂ s₂ hres _ _ h₂
    obtain ⟨v₂, hv₂, he₂⟩ := (Exec.return_iff _ _ _ _ _).1 h₂
    obtain ⟨rfl, rfl⟩ := ExecResult.returned.inj hres
    obtain ⟨rfl, rfl⟩ := ExecResult.returned.inj he₂
    exact ⟨rfl, Option.some.inj (hv₁.symm.trans hv₂)⟩
  | _ =>
    intro _ _ _ _ _ hc
    cases hc

/-- The closed relation of `P` is deterministic when declaration names are unique, every body is
in `CodeInFragment`, `prim` and literal evaluation are deterministic, and no primitive call is to a
declaration name of `P`. -/
theorem closedCall_det {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {callable : Name → Prop} (hnodup : (P.map (·.name)).Nodup)
    (hcode : ∀ d ∈ P, ∀ body, d.value = .code body → CodeInFragment callable body)
    (hprim : CallRel.Det prim) (hdisj : ∀ f vs s s' r, prim f vs s s' r → ∀ d ∈ P, d.name ≠ f)
    (hlit : LiteralDet rt) : CallRel.Det (closedCall P prim enter leave) := by
  intro f vs s s₁ r₁ s₂ r₂ h₁ h₂
  let C : CallRel rt := closedCall P prim enter leave
  let D : CallRel rt := fun f vs s s₁ r₁ =>
    C f vs s s₁ r₁ ∧ ∀ s₂ r₂, C f vs s s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂
  refine (h₁ D ?_ ?_).2 s₂ r₂ h₂
  · intro g ws t t₁ q₁ hp
    refine ⟨closedCall_prim hp, fun t₂ q₂ h => ?_⟩
    rcases closedCall_cases h with hp' | ⟨d, hd, rfl, -⟩
    · exact hprim _ _ _ _ _ _ _ hp hp'
    · exact absurd rfl (hdisj _ _ _ _ _ hp d hd)
  · intro d hd body hval ws t t₀ q₁ t₁ hb he
    have hC : Exec (withCall rt C) .empty t₀ body (.returned q₁ t₁) :=
      exec_mono (rt := withCall rt D) (c := C) (fun _ _ _ _ _ h => h.1) he
    refine ⟨closedCall_body hd hval hb hC, fun t₂ q₂ h => ?_⟩
    rcases closedCall_cases h with hp | ⟨d', hd', hname, body', hval', t₀', t₁', hb', he', rfl⟩
    · exact absurd rfl (hdisj _ _ _ _ _ hp d hd)
    · obtain rfl : d' = d := eq_of_mem_of_name_eq hnodup hd' hd hname
      obtain rfl : body' = body := DeclValue.code.inj (hval'.symm.trans hval)
      obtain rfl : t₀' = t₀ := Option.some.inj (hb'.symm.trans hb)
      obtain ⟨rfl, rfl⟩ := exec_agree (rt := withCall rt D) (R := C) hlit
        (fun _ _ _ _ _ _ _ h₁ h₂ => (h₁ : D _ _ _ _ _).2 _ _ h₂) he rfl (hcode _ hd' _ hval')
        (.empty _) he'
      exact ⟨rfl, rfl⟩

/-- The closed relation of a program accepted by the guard is deterministic, for any
deterministic primitive relation whose calls are in `primNames` and any model with deterministic
literal evaluation. -/
theorem Program.closedCall_det {P : Program} (hP : Guard.check P = true) {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    (hprim : CallRel.Det prim) (hnamed : ∀ f vs s s' r, prim f vs s s' r → f ∈ primNames)
    (hlit : LiteralDet rt) : CallRel.Det (closedCall P.decls prim enter leave) := by
  obtain ⟨hwf, hfr⟩ := Guard.check_sound hP
  exact CertiLean.Source.closedCall_det hwf.names_nodup hfr.code hprim
    (fun _ _ _ _ _ hp d hd he => hwf.name_not_mem_primNames d hd (he ▸ hnamed _ _ _ _ _ hp)) hlit

end CertiLean.Source
