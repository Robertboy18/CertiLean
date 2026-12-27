/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.ResultCtorsCall
public import CertiLean.Source.Ownership.TypedRun

import all Lean.Compiler.LCNF.Basic

/-!
# The `cases` of the annotation fit the values of the calls

`annotateResults results` puts after every `let x := f args` whose function `results` names with
the constructor `info` a `cases x` with the one alternative of `info` (`resultCases`). For every
program, every runtime model and every condition `fit` on the alternative that runs:

* `annotateResults_inj` (with the other members of its block): the annotation is injective.
* `exec_of_annotateResults`: every run of the annotation of a code, with the annotated join
  points, is a run of the code with the same result; `closedCall_of_annotateResults`: so every
  closed call of the annotated declarations is a closed call of the declarations.
* `ReturnsCtor.cell_of_exec`: a run of the annotation of a body that returns a value of the
  constructor `info` returns a value that meets `cell`, when every allocation of `info` at a `let`
  of the body that meets `lets`, from arguments that evaluate to its fields, gives a value that
  meets `cell`, and writing a local keeps `cell`.
* `resultCells_closedCall`: so does every closed call of the annotated declarations of a function
  that `results` names, when its primitive calls do and the exit `leave` keeps `cell`.
* `CasesFit.annotate` (with `FunCasesFit.annotate`, `CasesCasesFit.annotate`,
  `AltsCasesFit.annotate`, `AltListCasesFit.annotate`, `AltCasesFit.annotate`): `CasesFit` of a
  code gives `CasesFit` of its annotation, when every call of a function that `results` names
  returns a value that meets `fit` at the alternatives of its constructor (`ResultsFit`) and `fit`
  at an alternative gives `fit` at its annotation (as for `AltValue`, `AltValue.annotate`).

In the concrete model with reference counting as no-ops (`ghostRC (model primitives)`), with the
frames of `Source.Model.enter` and `Source.Model.leave`:

* `AltValue.ofConstructorAllocation`: the value of a constructor allocation with as many fields as
  the constructor is a value of its alternatives (`AltValue`); `AltValue.of_heap`: `AltValue` reads
  only the heap and `next` of the state.
* `resultsFit_model`: every call below the closed calls of the annotated declarations meets
  `ResultsFit` at `AltValue`, when the primitive calls do, the bodies of the functions that
  `results` names return values of their constructors and the annotated bodies have typed `let`s
  (`LetTyped`); `resultsFit_resultCtors_outside`: the same at `resultCtors P`, for every program
  with distinct names whose primitive calls are of functions outside it.
* `casesFit_annotateResultCtors`: so the `cases` premise of the typed body runs (`bodies_fields`)
  at the annotation of such a program follows from the one at the program;
  `casesFit_annotateResultCtorsAt`: so does the one at a condition of the call (`bodies_fieldsAt`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

namespace CertiLean.Source.Ownership

/-! ## The annotation is injective -/

/-- The annotation of `let decl; next` is a `let` of `decl`. -/
theorem annotateLet_eq (results : List (Name × CtorInfo)) (decl : LetDecl .impure)
    (next : Code .impure) : ∃ next', annotateLet results decl next = .let decl next' := by
  unfold annotateLet
  split <;> exact ⟨_, rfl⟩

/-- `annotateLet` is injective. -/
theorem annotateLet_inj {results : List (Name × CtorInfo)} {decl decl' : LetDecl .impure}
    {next next' : Code .impure}
    (h : annotateLet results decl next = annotateLet results decl' next') :
    decl = decl' ∧ next = next' := by
  unfold annotateLet at h
  cases h₁ : resultCtor? results decl.value <;> cases h₂ : resultCtor? results decl'.value <;>
    simp only [h₁, h₂, resultCases, Code.let.injEq, Code.cases.injEq, Cases.mk.injEq] at h
  · exact h
  · obtain ⟨rfl, -⟩ := h
    rw [h₁] at h₂
    cases h₂
  · obtain ⟨rfl, -⟩ := h
    rw [h₁] at h₂
    cases h₂
  · obtain ⟨rfl, -, -, -, h⟩ := h
    exact ⟨rfl, Option.some.inj
      (congrArg (fun alts : Array (Alt .impure) => alts.toList.head?.map Alt.getCode) h)⟩

mutual
/-- **The annotation is injective.** -/
theorem annotateResults_inj (results : List (Name × CtorInfo)) :
    ∀ code code' : Code .impure,
      annotateResults results code = annotateResults results code' → code = code'
  | .let d k, c, h => by
      cases c with
      | «let» d' k' =>
          simp only [annotateResults] at h
          obtain ⟨rfl, hk⟩ := annotateLet_inj h
          rw [annotateResults_inj results _ _ hk]
      | «fun» _ _ hp => nomatch hp
      | _ =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (annotateResults results k)
          simp only [annotateResults, he] at h <;> cases h
  | .fun _ _ hp, _, _ => nomatch hp
  | .jp d k, c, h => by
      cases c with
      | jp d' k' =>
          simp only [annotateResults, Code.jp.injEq] at h
          rw [annotateResultsFunDecl_inj results _ _ h.1, annotateResults_inj results _ _ h.2]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .jmp x args, c, h => by
      cases c with
      | jmp x' args' =>
          simp only [annotateResults, Code.jmp.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .cases cs, c, h => by
      cases c with
      | cases cs' =>
          simp only [annotateResults, Code.cases.injEq] at h
          rw [annotateResultsCases_inj results _ _ h]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .return x, c, h => by
      cases c with
      | «return» x' =>
          simp only [annotateResults, Code.return.injEq] at h
          rw [h]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .unreach t, c, h => by
      cases c with
      | unreach t' =>
          simp only [annotateResults, Code.unreach.injEq] at h
          rw [h]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .oset x i y k _, c, h => by
      cases c with
      | oset x' i' y' k' =>
          simp only [annotateResults, Code.oset.injEq] at h
          obtain ⟨rfl, rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .uset x i y k _, c, h => by
      cases c with
      | uset x' i' y' k' =>
          simp only [annotateResults, Code.uset.injEq] at h
          obtain ⟨rfl, rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .sset x i o y t k _, c, h => by
      cases c with
      | sset x' i' o' y' t' k' =>
          simp only [annotateResults, Code.sset.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .setTag x t k _, c, h => by
      cases c with
      | setTag x' t' k' =>
          simp only [annotateResults, Code.setTag.injEq] at h
          obtain ⟨rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .inc x n ch p k _, c, h => by
      cases c with
      | inc x' n' ch' p' k' =>
          simp only [annotateResults, Code.inc.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .dec x n ch p o k _, c, h => by
      cases c with
      | dec x' n' ch' p' o' k' =>
          simp only [annotateResults, Code.dec.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  | .del x k _, c, h => by
      cases c with
      | del x' k' =>
          simp only [annotateResults, Code.del.injEq] at h
          obtain ⟨rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | «let» d' k' =>
          obtain ⟨_, he⟩ := annotateLet_eq results d' (annotateResults results k')
          simp only [annotateResults, he] at h <;> cases h
      | «fun» _ _ hp => nomatch hp
      | _ => simp only [annotateResults] at h <;> cases h
  termination_by structural code => code
/-- `annotateResults_inj` of a join point. -/
theorem annotateResultsFunDecl_inj (results : List (Name × CtorInfo)) :
    ∀ decl decl' : FunDecl .impure,
      annotateResultsFunDecl results decl = annotateResultsFunDecl results decl' → decl = decl'
  | .mk _ _ _ _ b, .mk _ _ _ _ b', h => by
      simp only [annotateResultsFunDecl, FunDecl.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, hb⟩ := h
      rw [annotateResults_inj results _ _ hb]
  termination_by structural decl => decl
/-- `annotateResults_inj` of a `cases`. -/
theorem annotateResultsCases_inj (results : List (Name × CtorInfo)) :
    ∀ cs cs' : Cases .impure,
      annotateResultsCases results cs = annotateResultsCases results cs' → cs = cs'
  | .mk _ _ _ alts, .mk _ _ _ alts', h => by
      simp only [annotateResultsCases, Cases.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, ha⟩ := h
      rw [annotateResultsAlts_inj results _ _ ha]
  termination_by structural cs => cs
/-- `annotateResults_inj` of an array of alternatives. -/
theorem annotateResultsAlts_inj (results : List (Name × CtorInfo)) :
    ∀ alts alts' : Array (Alt .impure),
      annotateResultsAlts results alts = annotateResultsAlts results alts' → alts = alts'
  | ⟨alts⟩, ⟨alts'⟩, h => by
      simp only [annotateResultsAlts, Array.mk.injEq] at h
      rw [annotateResultsAltList_inj results _ _ h]
  termination_by structural alts => alts
/-- `annotateResults_inj` of a list of alternatives. -/
theorem annotateResultsAltList_inj (results : List (Name × CtorInfo)) :
    ∀ alts alts' : List (Alt .impure),
      annotateResultsAltList results alts = annotateResultsAltList results alts' → alts = alts'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [annotateResultsAltList] at h <;> cases h
  | _ :: _, [], h => by simp only [annotateResultsAltList] at h <;> cases h
  | a :: alts, a' :: alts', h => by
      simp only [annotateResultsAltList, List.cons.injEq] at h
      rw [annotateResultsAlt_inj results _ _ h.1, annotateResultsAltList_inj results _ _ h.2]
  termination_by structural alts => alts
/-- `annotateResults_inj` of an alternative. -/
theorem annotateResultsAlt_inj (results : List (Name × CtorInfo)) :
    ∀ alt alt' : Alt .impure,
      annotateResultsAlt results alt = annotateResultsAlt results alt' → alt = alt'
  | .alt _ _ _ hp, _, _ => nomatch hp
  | .ctorAlt info k _, c, h => by
      cases c with
      | ctorAlt info' k' =>
          simp only [annotateResultsAlt, Alt.ctorAlt.injEq] at h
          obtain ⟨rfl, hk⟩ := h
          rw [annotateResults_inj results _ _ hk]
      | default k' => simp only [annotateResultsAlt] at h <;> cases h
      | alt _ _ _ hp => nomatch hp
  | .default k, c, h => by
      cases c with
      | default k' =>
          simp only [annotateResultsAlt, Alt.default.injEq] at h
          rw [annotateResults_inj results _ _ h]
      | ctorAlt info' k' => simp only [annotateResultsAlt] at h <;> cases h
      | alt _ _ _ hp => nomatch hp
  termination_by structural alt => alt
end

/-- `annotateResultsAltList` is the map of `annotateResultsAlt`. -/
theorem annotateResultsAltList_eq_map (results : List (Name × CtorInfo)) :
    ∀ alts : List (Alt .impure),
      annotateResultsAltList results alts = alts.map (annotateResultsAlt results)
  | [] => rfl
  | a :: alts => by
      simp only [annotateResultsAltList, List.map_cons, annotateResultsAltList_eq_map results alts]

/-- The code of the annotation of an alternative is the annotation of its code. -/
theorem getCode_annotateResultsAlt (results : List (Name × CtorInfo)) :
    ∀ alt : Alt .impure,
      (annotateResultsAlt results alt).getCode = annotateResults results alt.getCode
  | .alt _ _ _ hp => nomatch hp
  | .ctorAlt _ _ _ => by simp only [annotateResultsAlt, Alt.getCode]
  | .default _ => by simp only [annotateResultsAlt, Alt.getCode]

/-- The one alternative of `resultCases` is the only code that it selects. -/
theorem eq_of_selectAlt?_resultCases {info : CtorInfo} {next body : Code .impure}
    {h : Purity.impure = .impure} {tag : Nat}
    (hs : selectAlt? tag [Alt.ctorAlt info next h] = some body) : body = next := by
  by_cases hc : info.cidx = tag <;> simp [selectAlt?, findCtorBody?, findDefaultBody?, hc] at hs
  all_goals first | exact hs.symm | exact hs

/-- A function that `resultCtors P` names is a declaration of `P`. -/
theorem exists_of_lookup_resultCtors {P : List (Decl .impure)} {f : Name} {info : CtorInfo}
    (h : (resultCtors P).lookup f = some info) : ∃ d ∈ P, d.name = f := by
  obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 h
  obtain ⟨d, hd, hname, -⟩ := mem_resultCtors (f := f) (info := info)
    (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
  exact ⟨d, hd, hname⟩

/-! ## The values that the annotated calls return -/

variable {rt : RuntimeModel}

/-- **A run of the annotation of a body that returns a value of a constructor returns a value
that meets `cell`**, for every runtime model whose `read` reads back a `write` and every
condition `cell` on a state and a value that writing a local keeps, when every allocation of the
constructor at a `let` of the annotation that meets `lets`, from arguments that evaluate to the
fields, gives a value that meets `cell`. -/
theorem ReturnsCtor.cell_of_exec {info : CtorInfo} {code : Code .impure}
    {cell : rt.State → rt.Value → Prop} {lets : LetDecl .impure → Prop}
    {results : List (Name × CtorInfo)}
    (hcode : ReturnsCtor info code) (hlets : Invariant.LetsHold lets (annotateResults results code))
    (halloc : ∀ decl args values state state' result, lets decl →
      decl.value = .ctor info args → EvalArgs rt state args.toList values →
        rt.allocCtor info values state state' result → cell state' result)
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (hwrite : ∀ state x value, cell state value → cell (rt.write state x value) value)
    {J : JoinEnv} {state final : rt.State} {result : rt.Value}
    (h : Exec rt J state (annotateResults results code) (.returned result final)) :
    cell final result := by
  induction hcode generalizing state with
  | @ctor decl args hvalue =>
      have hnone : resultCtor? results decl.value = none := by rw [hvalue]; rfl
      simp only [annotateResults, annotateLet, hnone] at h hlets
      simp only [Invariant.LetsHold] at hlets
      cases h with
      | letStep hv hn =>
          rw [hvalue] at hv
          cases hv with
          | constructor hargs hal =>
              cases hn with
              | «return» hr =>
                  rw [hread] at hr
                  obtain rfl := Option.some.inj hr
                  exact hwrite _ _ _ (halloc decl args _ _ _ _ hlets.1 hvalue hargs hal)
  | @«let» decl next _ ih =>
      simp only [annotateResults, annotateLet] at h hlets
      cases hinfo : resultCtor? results decl.value with
      | none =>
          simp only [hinfo, Invariant.LetsHold] at h hlets
          cases h with | letStep _ hn => exact ih hlets.2 hn
      | some i =>
          simp only [hinfo, resultCases, Invariant.LetsHold, Invariant.CasesLetsHold,
            Invariant.AltsLetsHold, Invariant.AltListLetsHold, Invariant.AltLetsHold] at h hlets
          cases h with
          | letStep _ hn =>
              cases hn with
              | cases _ _ hs hbody =>
                  obtain rfl := eq_of_selectAlt?_resultCases hs
                  exact ih hlets.2.1 hbody
  | inc _ ih =>
      simp only [annotateResults, Invariant.LetsHold] at h hlets
      cases h with | increment _ _ hn => exact ih hlets hn
  | dec _ ih =>
      simp only [annotateResults, Invariant.LetsHold] at h hlets
      cases h with | decrement _ _ hn => exact ih hlets hn
  | del _ ih =>
      simp only [annotateResults, Invariant.LetsHold] at h hlets
      cases h with | delete _ _ hn => exact ih hlets hn

/-- **The values of the closed calls of the annotation.** Every closed call of the declarations of
`P` annotated with `results` of a function that `results` names with the constructor `info`
returns a value that meets `cell info`, for every runtime model whose `read` reads back a `write`,
when the primitive calls of those functions do, every body of a declaration of `P` with such a
name returns a value of the constructor (`ReturnsCtor`), every annotated body has `lets` at its
`let`s, every allocation of `info` at a `let` that meets `lets` gives a value that meets
`cell info`, and neither `write` nor `leave` changes `cell`. -/
theorem resultCells_closedCall {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {results : List (Name × CtorInfo)} {cell : CtorInfo → rt.State → rt.Value → Prop}
    {lets : LetDecl .impure → Prop}
    (halloc : ∀ info decl args values state state' result, lets decl →
      decl.value = .ctor info args → EvalArgs rt state args.toList values →
        rt.allocCtor info values state state' result → cell info state' result)
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (hwrite : ∀ info state x value, cell info state value →
      cell info (rt.write state x value) value)
    (hleave : ∀ info state final value, cell info final value →
      cell info (leave state final) value)
    (hprim : ∀ f info, results.lookup f = some info → ∀ values state state' result,
      prim f values state state' result → cell info state' result)
    (hbodies : ∀ d ∈ P, ∀ info, results.lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body)
    (hlets : ∀ d ∈ P.map (annotateResultsDecl results), ∀ body, d.value = .code body →
      Invariant.LetsHold lets body)
    {f : Name} {info : CtorInfo} (hf : results.lookup f = some info)
    {values : List rt.Value} {state state' : rt.State} {result : rt.Value}
    (h : closedCall (P.map (annotateResultsDecl results)) prim enter leave f values state state'
      result) :
    cell info state' result := by
  refine closedCall_induction
    (T := fun f _ _ state' result => ∀ info, results.lookup f = some info →
      cell info state' result)
    (fun f vs s s' r hp info hinfo => hprim f info hinfo vs s s' r hp) ?_ h info hf
  intro R _ _ d hd body hval vs s s₀ r s₁ _ he info hinfo
  have hl := hlets d hd body hval
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  cases hv₀ : d₀.value with
  | code body₀ =>
      simp only [annotateResultsDecl, hv₀, DeclValue.code.injEq] at hval
      subst hval
      exact hleave info s s₁ r ((hbodies d₀ hd₀ info hinfo body₀ hv₀).cell_of_exec
        (rt := withCall rt R) hl
        (fun decl args values state state' result hl hv ha hal =>
          halloc info decl args values state state' result hl hv
            (evalArgs_withCall (rt := withCall rt R) (c := rt.call) ha) hal)
        hread (hwrite info) he)
  | extern _ => simp only [annotateResultsDecl, hv₀] at hval <;> cases hval

/-- The annotation of a `resultCases` is the `resultCases` of the annotation of its code. -/
theorem annotateResults_resultCases (results : List (Name × CtorInfo)) (x : FVarId)
    (info : CtorInfo) (next : Code .impure) :
    Ownership.annotateResults results (resultCases x info next) =
      resultCases x info (Ownership.annotateResults results next) := by
  simp only [resultCases, Ownership.annotateResults, annotateResultsCases, annotateResultsAlts,
    List.toArray, annotateResultsAltList, annotateResultsAlt]

/-- **The annotation adds no run.** Every run of the annotation of a code `c` with the annotated
join points of `J` is a run of `c` with `J`, with the same result, for every runtime model and
every `results`: an added `cases` selects its one alternative, whose code is the code after the
`let`. -/
theorem exec_of_annotateResults {results : List (Name × CtorInfo)} {J' : JoinEnv}
    {s : rt.State} {c' : Code .impure} {res : ExecResult rt} (h : Exec rt J' s c' res) :
    ∀ (J : JoinEnv) (c : Code .impure), annotateResultsJoins results J = J' →
      Ownership.annotateResults results c = c' → Exec rt J s c res := by
  induction h with
  | letStep hv _ ih =>
      intro J c hJ hc
      cases c with
      | «let» d k =>
          simp only [Ownership.annotateResults, annotateLet] at hc
          cases hinfo : resultCtor? results d.value with
          | none =>
              simp only [hinfo, Code.let.injEq] at hc
              obtain ⟨rfl, hk⟩ := hc
              exact .letStep hv (ih J k hJ hk)
          | some info =>
              simp only [hinfo, Code.let.injEq] at hc
              obtain ⟨rfl, hk⟩ := hc
              have h1 := ih J (resultCases d.fvarId info k) hJ
                (by rw [annotateResults_resultCases]; exact hk)
              simp only [resultCases] at h1
              cases h1 with
              | cases _ _ hs hbody =>
                  obtain rfl := eq_of_selectAlt?_resultCases hs
                  exact .letStep hv hbody
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | joinPoint _ ih =>
      intro J c hJ hc
      cases c with
      | jp d k =>
          simp only [Ownership.annotateResults, Code.jp.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact .joinPoint (ih (J.insert d) k (by rw [annotateResultsJoins_insert, hJ]) rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | jump hj ha hb _ ih =>
      intro J c hJ hc
      cases c with
      | jmp x args =>
          simp only [Ownership.annotateResults, Code.jmp.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          subst hJ
          simp only [annotateResultsJoins, Option.map_eq_some_iff] at hj
          obtain ⟨d, hd, rfl⟩ := hj
          rw [annotateResultsFunDecl_params] at hb
          exact .jump hd ha hb (ih J d.value rfl (annotateResultsFunDecl_value results d).symm)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | cases hd ht hs _ ih =>
      intro J c hJ hc
      cases c with
      | cases cs =>
          simp only [Ownership.annotateResults, Code.cases.injEq] at hc
          subst hc
          rw [selectAlt?_annotateResults, Option.map_eq_some_iff] at hs
          obtain ⟨body, hs', rfl⟩ := hs
          rw [annotateResultsCases_discr] at hd
          exact .cases hd ht hs' (ih J body hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | «return» hv =>
      intro J c hJ hc
      cases c with
      | «return» x =>
          simp only [Ownership.annotateResults, Code.return.injEq] at hc
          subst hc
          exact .return hv
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | unreachable =>
      intro J c hJ hc
      cases c with
      | unreach ty =>
          simp only [Ownership.annotateResults, Code.unreach.injEq] at hc
          subst hc
          exact .unreachable
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | objectSet h1 h2 h3 _ ih =>
      intro J c hJ hc
      cases c with
      | oset x i y k _ =>
          simp only [Ownership.annotateResults, Code.oset.injEq] at hc
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
          exact .objectSet h1 h2 h3 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | usizeSet h1 h2 h3 _ ih =>
      intro J c hJ hc
      cases c with
      | uset x i y k _ =>
          simp only [Ownership.annotateResults, Code.uset.injEq] at hc
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
          exact .usizeSet h1 h2 h3 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | scalarSet h1 h2 h3 _ ih =>
      intro J c hJ hc
      cases c with
      | sset x i o y ty k _ =>
          simp only [Ownership.annotateResults, Code.sset.injEq] at hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
          exact .scalarSet h1 h2 h3 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | setTag h1 h2 _ ih =>
      intro J c hJ hc
      cases c with
      | setTag x t k _ =>
          simp only [Ownership.annotateResults, Code.setTag.injEq] at hc
          obtain ⟨rfl, rfl, rfl⟩ := hc
          exact .setTag h1 h2 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | increment h1 h2 _ ih =>
      intro J c hJ hc
      cases c with
      | inc x n ch p k _ =>
          simp only [Ownership.annotateResults, Code.inc.injEq] at hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
          exact .increment h1 h2 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | decrement h1 h2 _ ih =>
      intro J c hJ hc
      cases c with
      | dec x n ch p o k _ =>
          simp only [Ownership.annotateResults, Code.dec.injEq] at hc
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
          exact .decrement h1 h2 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc
  | delete h1 h2 _ ih =>
      intro J c hJ hc
      cases c with
      | del x k _ =>
          simp only [Ownership.annotateResults, Code.del.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact .delete h1 h2 (ih J k hJ rfl)
      | «let» d k =>
          obtain ⟨_, he⟩ := annotateLet_eq results d (Ownership.annotateResults results k)
          simp only [Ownership.annotateResults, he] at hc
          cases hc
      | «fun» _ _ hp => nomatch hp
      | _ => simp [Ownership.annotateResults] at hc

/-- **The annotation adds no closed call.** Every closed call of the declarations of `P`
annotated with `results` is a closed call of `P`, for every runtime model, primitive relation,
entry and exit (`exec_of_annotateResults` at every body run). -/
theorem closedCall_of_annotateResults {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {results : List (Name × CtorInfo)}
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall (P.map (annotateResultsDecl results)) prim enter leave f vs s s' r) :
    closedCall P prim enter leave f vs s s' r := by
  refine closedCall_induction (T := (closedCall P prim enter leave : CallRel rt))
    (fun _ _ _ _ _ hp => closedCall_prim hp) ?_ h
  intro R _ hRT d hd body hval vs s s₀ r s₁ hb he
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  cases hv₀ : d₀.value with
  | code body₀ =>
      simp only [annotateResultsDecl, hv₀, DeclValue.code.injEq] at hval
      subst hval
      have he₀ := exec_of_annotateResults he .empty body₀ (annotateResultsJoins_empty results) rfl
      exact closedCall_body (d := d₀) hd₀ hv₀ hb (exec_mono (rt := withCall rt R) hRT he₀)
  | extern _ => simp only [annotateResultsDecl, hv₀] at hval <;> cases hval

end CertiLean.Source.Ownership

namespace CertiLean.Source.Ownership.Invariant

/-! ## The `cases` of the annotation -/

section Annotate
variable {rt : RuntimeModel} {fit : rt.State → Alt .impure → rt.Value → Prop}
  {results : List (Name × CtorInfo)}

/-- `ResultsFit rt fit results`: every call of `rt` of a function that `results` names with the
constructor `info` returns a value that, written to a local and read back, meets `fit` at every
alternative of `info` in the state after the write. -/
def ResultsFit (rt : RuntimeModel) (fit : rt.State → Alt .impure → rt.Value → Prop)
    (results : List (Name × CtorInfo)) : Prop :=
  ∀ f info, results.lookup f = some info → ∀ values state state' result,
    rt.call f values state state' result → ∀ x value,
      rt.read (rt.write state' x result) x = some value → ∀ code h,
        fit (rt.write state' x result) (.ctorAlt info code h) value

mutual
/-- **`CasesFit` of the annotation.** `CasesFit` of `code` gives `CasesFit` of
`annotateResults results code`, at jumps that follow from those of `code`, when every call of a
function that `results` names meets `ResultsFit` and `fit` at an alternative gives `fit` at its
annotation: the `cases` that the annotation adds select the alternative of the constructor of the
value of the call, and every other `cases` selects the annotation of the alternative it selected
(`selectAlt?_annotateResults`, `annotateResults_inj`). -/
theorem CasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (code : Code .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      CasesFit rt fit jumps state code →
        CasesFit rt fit jumps' state (Ownership.annotateResults results code)
  | .let d k, _, _, state, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, annotateLet]
      cases hinfo : resultCtor? results d.value with
      | none =>
          simp only [CasesFit]
          exact fun state' value hv => CasesFit.annotate hcalls halt k hj (h state' value hv)
      | some info =>
          simp only [CasesFit, resultCases, CasesCasesFit, AltsCasesFit, AltListCasesFit,
            AltCasesFit]
          intro state' value hv
          obtain ⟨f, values, hf, hcall⟩ := EvalLet.call_of_resultCtor hinfo hv
          refine ⟨fun alt hmem v _ hread _ _ _ => ?_,
            CasesFit.annotate hcalls halt k hj (h state' value hv), trivial⟩
          obtain rfl := List.mem_singleton.1 hmem
          exact hcalls f info hf values state state' value hcall d.fvarId v hread _ _
  | .fun _ _ hp, _, _, _, _, _ => nomatch hp
  | .jp d k, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit, annotateResultsFunDecl_fvarId]
      refine CasesFit.annotate hcalls halt k ?_ h
      intro j args state' hjump
      by_cases hjd : (j == d.fvarId) = true
      · rw [ite_eq_left hjd] at hjump ⊢
        exact fun values hv => FunCasesFit.annotate hcalls halt d hj (hjump values hv)
      · rw [ite_eq_right hjd] at hjump ⊢
        exact hj _ _ _ hjump
  | .jmp _ _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact hj _ _ _ h
  | .cases cs, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact CasesCasesFit.annotate hcalls halt cs hj h
  | .return _, _, _, _, _, _ => by simp only [Ownership.annotateResults, CasesFit]
  | .unreach _, _, _, _, _, _ => by simp only [Ownership.annotateResults, CasesFit]
  | .oset _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun object value state' h1 h2 h3 =>
        CasesFit.annotate hcalls halt k hj (h object value state' h1 h2 h3)
  | .uset _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun object value state' h1 h2 h3 =>
        CasesFit.annotate hcalls halt k hj (h object value state' h1 h2 h3)
  | .sset _ _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun object value state' h1 h2 h3 =>
        CasesFit.annotate hcalls halt k hj (h object value state' h1 h2 h3)
  | .setTag _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun object state' h1 h2 =>
        CasesFit.annotate hcalls halt k hj (h object state' h1 h2)
  | .inc _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun value state' h1 h2 => CasesFit.annotate hcalls halt k hj (h value state' h1 h2)
  | .dec _ _ _ _ _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun value state' h1 h2 => CasesFit.annotate hcalls halt k hj (h value state' h1 h2)
  | .del _ k _, _, _, _, hj, h => by
      simp only [CasesFit] at h
      simp only [Ownership.annotateResults, CasesFit]
      exact fun value state' h1 h2 => CasesFit.annotate hcalls halt k hj (h value state' h1 h2)
  termination_by structural code => code
/-- `CasesFit.annotate` of the code of a join point. -/
theorem FunCasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (decl : FunDecl .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {values : List rt.Value} {state : rt.State},
      (∀ j args state, jumps j args state → jumps' j args state) →
      FunCasesFit rt fit jumps values state decl →
        FunCasesFit rt fit jumps' values state (annotateResultsFunDecl results decl)
  | .mk _ _ _ _ b, _, _, _, _, hj, h => by
      simp only [annotateResultsFunDecl, FunCasesFit] at h ⊢
      exact fun state' hb => CasesFit.annotate hcalls halt b hj (h state' hb)
  termination_by structural decl => decl
/-- `CasesFit.annotate` at a `cases`. -/
theorem CasesCasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (cs : Cases .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      CasesCasesFit rt fit jumps state cs →
        CasesCasesFit rt fit jumps' state (annotateResultsCases results cs)
  | .mk tn rty discr ⟨alts⟩, _, _, state, hj, h => by
      have hsel := fun tag => selectAlt?_annotateResults results tag (.mk tn rty discr ⟨alts⟩)
      simp only [CasesCasesFit] at h
      simp only [annotateResultsCases, CasesCasesFit]
      refine ⟨fun alt hmem value tag hread htag hs hidx => ?_,
        AltsCasesFit.annotate hcalls halt ⟨alts⟩ hj h.2⟩
      have hmem' : alt ∈ alts.map (annotateResultsAlt results) := by
        rw [← annotateResultsAltList_eq_map]; exact hmem
      obtain ⟨alt₀, hmem₀, rfl⟩ := List.mem_map.1 hmem'
      have hs' : (selectAlt? tag alts).map (Ownership.annotateResults results) =
          some (Ownership.annotateResults results alt₀.getCode) := by
        rw [← getCode_annotateResultsAlt]; exact (hsel tag).symm.trans hs
      obtain ⟨c, hc, hceq⟩ := Option.map_eq_some_iff.1 hs'
      obtain rfl := annotateResults_inj results _ _ hceq
      exact halt state alt₀ value (h.1 alt₀ hmem₀ value tag hread htag hc
        fun info code he => hidx info (Ownership.annotateResults results code)
          (by rw [he, annotateResultsAlt]))
  termination_by structural cs => cs
/-- `CasesFit.annotate` of the alternatives in an array. -/
theorem AltsCasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (alts : Array (Alt .impure)) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltsCasesFit rt fit jumps state alts →
        AltsCasesFit rt fit jumps' state (annotateResultsAlts results alts)
  | ⟨alts⟩, _, _, _, hj, h => by
      simp only [annotateResultsAlts, AltsCasesFit] at h ⊢
      exact AltListCasesFit.annotate hcalls halt alts hj h
  termination_by structural alts => alts
/-- `CasesFit.annotate` of the alternatives in a list. -/
theorem AltListCasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (alts : List (Alt .impure)) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltListCasesFit rt fit jumps state alts →
        AltListCasesFit rt fit jumps' state (annotateResultsAltList results alts)
  | [], _, _, _, _, _ => by simp only [annotateResultsAltList, AltListCasesFit]
  | a :: alts, _, _, _, hj, h => by
      simp only [annotateResultsAltList, AltListCasesFit] at h ⊢
      exact ⟨AltCasesFit.annotate hcalls halt a hj h.1,
        AltListCasesFit.annotate hcalls halt alts hj h.2⟩
  termination_by structural alts => alts
/-- `CasesFit.annotate` of the code of an alternative. -/
theorem AltCasesFit.annotate (hcalls : ResultsFit rt fit results)
    (halt : ∀ state alt value, fit state alt value →
      fit state (annotateResultsAlt results alt) value) :
    ∀ (alt : Alt .impure) {jumps jumps' : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State}, (∀ j args state, jumps j args state → jumps' j args state) →
      AltCasesFit rt fit jumps state alt →
        AltCasesFit rt fit jumps' state (annotateResultsAlt results alt)
  | .alt _ _ _ hp, _, _, _, _, _ => nomatch hp
  | .ctorAlt _ k _, _, _, _, hj, h => by
      simp only [annotateResultsAlt, AltCasesFit] at h ⊢
      exact CasesFit.annotate hcalls halt k hj h
  | .default k, _, _, _, hj, h => by
      simp only [annotateResultsAlt, AltCasesFit] at h ⊢
      exact CasesFit.annotate hcalls halt k hj h
  termination_by structural alt => alt
end

end Annotate

/-- `AltValue` at an alternative gives `AltValue` at its annotation, which has the same
constructor. -/
theorem AltValue.annotate (results : List (Name × CtorInfo)) {state : Runtime.State}
    {value : Runtime.Value} : ∀ {alt : Alt .impure}, AltValue state alt value →
      AltValue state (annotateResultsAlt results alt) value
  | .alt _ _ _ hp, _ => nomatch hp
  | .ctorAlt _ _ _, h => by simpa only [annotateResultsAlt, AltValue] using h
  | .default _, _ => by simp only [annotateResultsAlt, AltValue]

/-! ## The concrete model -/

/-- `AltValue` reads only the heap and `next` of the state: it holds in every state with the same
ones, such as the state after a write of a local or after the frame of the caller is restored. -/
theorem AltValue.of_heap {state state' : Runtime.State} (hheap : state'.heap = state.heap)
    (hnext : state'.next = state.next) {alt : Alt .impure} {value : Runtime.Value}
    (h : AltValue state alt value) : AltValue state' alt value := by
  cases alt with
  | default => trivial
  | alt _ _ _ hp => nomatch hp
  | ctorAlt info code hp =>
      simp only [AltValue, CtorAt, hheap, hnext] at h ⊢
      exact h

/-- **The value of a constructor allocation is a value of the alternatives of the constructor**:
with as many fields as the constructor, `ConstructorAllocation` gives a boxed scalar, no heap
reference, for a constructor without fields, and the new cell with the layout of the constructor
(`CtorAt`) for every other one. -/
theorem AltValue.ofConstructorAllocation {info : CtorInfo} {fields : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value} (hsize : fields.length = info.size)
    (h : ConstructorAllocation info fields state state' result) (code : Code .impure)
    (hp : Purity.impure = .impure) : AltValue state' (.ctorAlt info code hp) result := by
  simp only [AltValue]
  cases hscalar : info.isScalar with
  | true =>
      obtain ⟨-, rfl⟩ := (ConstructorAllocation.scalar_iff hscalar).1 h
      have href : info.isRef = false := by simpa [CtorInfo.isScalar] using hscalar
      simp only [href, Bool.false_eq_true, ite_false]
      exact fun _ he => by cases he
  | false =>
      have halloc := (ConstructorAllocation.reference_iff hscalar).1 h
      have href : info.isRef = true := by simpa [CtorInfo.isScalar] using hscalar
      simp only [href, ite_true]
      have h₁ : state' = (state.allocateConstructor info fields).1 := by rw [halloc]
      have h₂ : result = (state.allocateConstructor info fields).2 := by rw [halloc]
      subst h₁ h₂
      refine ⟨state.next, ?_, ?_, fun object hlookup => ?_⟩
      · simp [State.allocateConstructor, State.allocate]
      · simp [State.allocateConstructor, State.allocate]
      · have hcell : object = HeapObject.initialConstructor info fields :=
          Option.some.inj (hlookup.symm.trans (State.allocateConstructor_lookup state info fields))
        subst hcell
        exact ⟨rfl, _, _, _, rfl, hsize, List.length_replicate .., List.length_replicate ..⟩

/-- **`ResultsFit` of the calls below the closed calls of the annotation, in the concrete model.**
Every call below the closed calls of the declarations of `P` annotated with `results` meets
`ResultsFit` at `AltValue`, when the primitive calls of the functions that `results` names return
values of the alternatives of their constructors, every body of a declaration of `P` with such a
name returns a value of the constructor (`ReturnsCtor`) and the annotated bodies have typed
`let`s (`LetTyped`, which `finalShape_typed` gives). -/
theorem resultsFit_model {primitives : Primitives} {P : List (Decl .impure)}
    {prim : CallRel (ghostRC (model primitives))} {results : List (Name × CtorInfo)}
    (hprim : ∀ f info, results.lookup f = some info → ∀ values state state' result,
      prim f values state state' result → ∀ code h, AltValue state' (.ctorAlt info code h) result)
    (hbodies : ∀ d ∈ P, ∀ info, results.lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body)
    (htyped : ∀ d ∈ P.map (annotateResultsDecl results), ∀ body, d.value = .code body →
      LetsHold LetTyped body)
    {R : CallRel (ghostRC (model primitives))}
    (hR : ∀ f values state state' result, R f values state state' result →
      closedCall (P.map (annotateResultsDecl results)) prim Model.enter Model.leave f values
        state state' result) :
    ResultsFit (withCall (ghostRC (model primitives)) R) AltValue results := by
  intro f info hf values state state' result hcall x value hread code h
  obtain rfl : result = value :=
    Option.some.inj ((Model.read_write_same state' x result).symm.trans hread)
  have hcell := resultCells_closedCall (rt := ghostRC (model primitives)) (leave := Model.leave)
    (cell := fun info state value => ∀ code h, AltValue state (.ctorAlt info code h) value)
    (fun info decl args values _ _ _ hlet hvalue hargs halloc code h =>
      AltValue.ofConstructorAllocation
        ((Array.length_toList ▸ hargs.length_eq).trans (hlet.1 info args hvalue)) halloc code h)
    (fun state x value => Model.read_write_same state x value)
    (fun _ _ _ _ hcell code h => AltValue.of_heap rfl rfl (hcell code h))
    (fun _ _ _ _ hcell code h => AltValue.of_heap rfl rfl (hcell code h)) hprim hbodies htyped hf
    (hR _ _ _ _ _ hcall)
  exact AltValue.of_heap rfl rfl (hcell code h)

/-- **`ResultsFit` at the constructors that the bodies return, in the concrete model.** For every
program with distinct names whose primitive calls are of functions outside it and whose bodies
annotated with `resultCtors P` have typed `let`s (`LetTyped`), every call below the closed calls of
its annotated declarations meets `ResultsFit` at `AltValue` and `resultCtors P`. -/
theorem resultsFit_resultCtors_outside {primitives : Primitives} {P : List (Decl .impure)}
    (hnodup : (P.map (·.name)).Nodup) {prim : CallRel (ghostRC (model primitives))}
    (houtside : ∀ f values state state' result, prim f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    (htyped : ∀ d ∈ P.map (annotateResultsDecl (resultCtors P)), ∀ body, d.value = .code body →
      LetsHold LetTyped body)
    {R : CallRel (ghostRC (model primitives))}
    (hR : ∀ f values state state' result, R f values state state' result →
      closedCall (P.map (annotateResultsDecl (resultCtors P))) prim Model.enter Model.leave f
        values state state' result) :
    ResultsFit (withCall (ghostRC (model primitives)) R) AltValue (resultCtors P) :=
  resultsFit_model (P := P)
    (fun _ _ hinfo _ _ _ _ hcall =>
      let ⟨d, hd, hname⟩ := exists_of_lookup_resultCtors hinfo
      (houtside _ _ _ _ _ hcall d hd hname).elim)
    (resultCtors_bodies hnodup) htyped hR

/-- `casesFit_annotateResultCtors` at a condition `cond` of the call (`bodies_fieldsAt`): the
`cases` premise of the typed body runs at the annotation, at the bindings of calls from caller
states of `cond`, follows from the one at the program at those bindings (`CasesFit.annotate`,
`resultsFit_resultCtors_outside`, `AltValue.annotate`). -/
theorem casesFit_annotateResultCtorsAt {primitives : Primitives} {P : List (Decl .impure)}
    {cond : Name → List Runtime.Value → Runtime.State → Prop}
    (hnodup : (P.map (·.name)).Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    (htyped : ∀ d ∈ P.map (annotateResultsDecl (resultCtors P)), ∀ body, d.value = .code body →
      LetsHold LetTyped body)
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcases : ∀ R : CallRel (ghostRC (model primitives)),
      (∀ f values state state' result, R f values state state' result →
        closedCall (rt := ghostRC (model primitives)) (P.map (annotateResultsDecl (resultCtors P)))
          primitives.call Model.enter Model.leave f values state state' result) →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Model.enter state) = some bound →
      CasesFit (withCall (ghostRC (model primitives)) R) AltValue jumps bound body) :
    ∀ R : CallRel (ghostRC (model primitives)),
      (∀ f values state state' result, R f values state state' result →
        closedCall (rt := ghostRC (model primitives)) (P.map (annotateResultsDecl (resultCtors P)))
          primitives.call Model.enter Model.leave f values state state' result) →
      ∀ d ∈ P.map (annotateResultsDecl (resultCtors P)), ∀ body, d.value = .code body →
      ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, cond d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Model.enter state) = some bound →
      CasesFit (withCall (ghostRC (model primitives)) R) AltValue jumps bound body := by
  intro R hR d hd body hval values hargs state bound hcond hbind
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  cases hv₀ : d₀.value with
  | code body₀ =>
      simp only [annotateResultsDecl, hv₀, DeclValue.code.injEq] at hval
      subst hval
      exact CasesFit.annotate (resultsFit_resultCtors_outside hnodup houtside htyped hR)
        (fun _ _ _ h => AltValue.annotate _ h) body₀ (fun _ _ _ h => h)
        (hcases R hR d₀ hd₀ body₀ hv₀ values hargs state bound hcond hbind)
  | extern _ => simp only [annotateResultsDecl, hv₀] at hval <;> cases hval

/-- **The `cases` premise of the typed body runs at the annotation** (`bodies_fields`), in the
concrete model, for every program with distinct names whose primitive calls are of functions
outside it and whose annotated bodies have typed `let`s: `CasesFit` at `AltValue` of every body of
the declarations annotated with `resultCtors P`, below every call relation `R` within their closed
calls, follows from `CasesFit` of the body of the declaration before the annotation:
`casesFit_annotateResultCtorsAt` at the condition `True`. -/
theorem casesFit_annotateResultCtors {primitives : Primitives} {P : List (Decl .impure)}
    (hnodup : (P.map (·.name)).Nodup)
    (houtside : ∀ f values state state' result, primitives.call f values state state' result →
      ∀ d ∈ P, d.name ≠ f)
    (htyped : ∀ d ∈ P.map (annotateResultsDecl (resultCtors P)), ∀ body, d.value = .code body →
      LetsHold LetTyped body)
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hcases : ∀ R : CallRel (ghostRC (model primitives)),
      (∀ f values state state' result, R f values state state' result →
        closedCall (rt := ghostRC (model primitives)) (P.map (annotateResultsDecl (resultCtors P)))
          primitives.call Model.enter Model.leave f values state state' result) →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Model.enter state) = some bound →
      CasesFit (withCall (ghostRC (model primitives)) R) AltValue jumps bound body) :
    ∀ R : CallRel (ghostRC (model primitives)),
      (∀ f values state state' result, R f values state state' result →
        closedCall (rt := ghostRC (model primitives)) (P.map (annotateResultsDecl (resultCtors P)))
          primitives.call Model.enter Model.leave f values state state' result) →
      ∀ d ∈ P.map (annotateResultsDecl (resultCtors P)), ∀ body, d.value = .code body →
      ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Model.enter state) = some bound →
      CasesFit (withCall (ghostRC (model primitives)) R) AltValue jumps bound body :=
  fun R hR d hd body hval values hargs state bound =>
    casesFit_annotateResultCtorsAt (cond := fun _ _ _ => True) hnodup houtside htyped
      (fun R hR d hd body hval values hargs state bound _ =>
        hcases R hR d hd body hval values hargs state bound)
      R hR d hd body hval values hargs state bound trivial

end CertiLean.Source.Ownership.Invariant
