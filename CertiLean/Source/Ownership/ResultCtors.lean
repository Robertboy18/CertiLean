/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Det
public import CertiLean.Source.Program

import all Lean.Compiler.LCNF.Basic

/-!
# The constructors of call results, as `cases`

The ownership checker knows the constructor of a variable bound by `ctor` or refined by an
alternative of a `cases`, not the constructor of the result of a call. `annotateResults results
code` puts a `cases x` with the one alternative of the constructor that `results` gives the
function `f` after every `let x := f args` of `code`; the checker reads that alternative as it
reads any other (`refineAlt`). The annotation keeps every run, for every runtime model whose
`read` reads back a `write` and whose `tag` does not read the locals, when every call of such an
`f` returns a value whose tag is the index of its constructor:

* `resultCases`, `annotateResults`, `annotateResultsDecl`, `Program.annotateResults`: the
  annotation of code, of a declaration and of a program.
* `ResultTags R results`: every call of `R` of a function named in `results` returns a value with
  the tag of its constructor in the state after the call.
* `exec_annotateResults`: a run of `code` with the join points `J` is a run of its annotation with
  the annotated join points, with the same result.
* `closedCall_annotateResults`: a closed call of `P` is a closed call of the annotated
  declarations, when the closed calls of `P` meet `ResultTags`.
* `ReturnsCtor info code`: `code` returns the value that its last `let` builds with `info`;
  `resultTags_closedCall`: the closed calls of `P` meet `ResultTags` when the bodies of the named
  functions return values of their constructors and the primitive calls of them meet it.
* `returnsCtor?`, `resultCtors P`: the constructor that a body returns, found by its shape, and
  the functions of `P` with one; `resultCtors_bodies`: for a program with distinct names, the
  bodies of the functions of `resultCtors P` return values of their constructors.
  `resultTags_outside`: primitive calls of functions outside `P` meet `ResultTags` at
  `resultCtors P`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source.Ownership

/-! ## The annotation -/

/-- `cases x` with the one alternative of the constructor `info`, continued by `next`. -/
def resultCases (x : FVarId) (info : CtorInfo) (next : Code .impure) : Code .impure :=
  .cases (.mk info.name.getPrefix erasedExpr x #[.ctorAlt info next])

/-- The constructor that `results` gives the result of the let value `value`: that of its
function, when `value` is a full application. -/
def resultCtor? (results : List (Name × CtorInfo)) : LetValue .impure → Option CtorInfo
  | .fap f _ _ => results.lookup f
  | _ => none

/-- `let decl; next`, followed by `resultCases` of the constructor of its value when `results`
gives one. -/
def annotateLet (results : List (Name × CtorInfo)) (decl : LetDecl .impure)
    (next : Code .impure) : Code .impure :=
  match resultCtor? results decl.value with
  | some info => .let decl (resultCases decl.fvarId info next)
  | none => .let decl next

mutual
/-- `code` with `resultCases x info` after every `let x := f args` whose function `results`
names with the constructor `info`. -/
def annotateResults (results : List (Name × CtorInfo)) : Code .impure → Code .impure
  | .let d k => annotateLet results d (annotateResults results k)
  | .fun d k h => .fun d k h
  | .jp d k => .jp (annotateResultsFunDecl results d) (annotateResults results k)
  | .jmp x args => .jmp x args
  | .cases cs => .cases (annotateResultsCases results cs)
  | .return x => .return x
  | .unreach ty => .unreach ty
  | .oset x i y k h => .oset x i y (annotateResults results k) h
  | .uset x i y k h => .uset x i y (annotateResults results k) h
  | .sset x i o y ty k h => .sset x i o y ty (annotateResults results k) h
  | .setTag x t k h => .setTag x t (annotateResults results k) h
  | .inc x n c p k h => .inc x n c p (annotateResults results k) h
  | .dec x n c p o k h => .dec x n c p o (annotateResults results k) h
  | .del x k h => .del x (annotateResults results k) h
  termination_by structural c => c

/-- A join point with its body annotated. -/
def annotateResultsFunDecl (results : List (Name × CtorInfo)) :
    FunDecl .impure → FunDecl .impure
  | .mk x n ps ty b => .mk x n ps ty (annotateResults results b)
  termination_by structural d => d

/-- A `cases` with its alternatives annotated. -/
def annotateResultsCases (results : List (Name × CtorInfo)) : Cases .impure → Cases .impure
  | .mk tn rty d alts => .mk tn rty d (annotateResultsAlts results alts)
  termination_by structural cs => cs

/-- An array of alternatives with their code annotated. -/
def annotateResultsAlts (results : List (Name × CtorInfo)) :
    Array (Alt .impure) → Array (Alt .impure)
  | ⟨alts⟩ => ⟨annotateResultsAltList results alts⟩
  termination_by structural alts => alts

/-- `annotateResultsAlts` on a list. -/
def annotateResultsAltList (results : List (Name × CtorInfo)) :
    List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: alts => annotateResultsAlt results a :: annotateResultsAltList results alts
  termination_by structural alts => alts

/-- An alternative with its code annotated. -/
def annotateResultsAlt (results : List (Name × CtorInfo)) : Alt .impure → Alt .impure
  | .alt n ps k h => .alt n ps k h
  | .ctorAlt info k h => .ctorAlt info (annotateResults results k) h
  | .default k => .default (annotateResults results k)
  termination_by structural a => a
end

/-- A declaration with its code annotated. -/
def annotateResultsDecl (results : List (Name × CtorInfo)) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
      | .code c => .code (annotateResults results c)
      | .extern e => .extern e }

/-- The annotation of every declaration of `P`. -/
def _root_.CertiLean.Source.Program.annotateResults (results : List (Name × CtorInfo))
    (P : Program) : Program :=
  ⟨P.decls.map (annotateResultsDecl results), P.prims⟩

/-- The join points of `J`, annotated. -/
def annotateResultsJoins (results : List (Name × CtorInfo)) (J : JoinEnv) : JoinEnv :=
  fun x => (J x).map (annotateResultsFunDecl results)

/-- Annotating a join point keeps its variable. -/
@[simp] theorem annotateResultsFunDecl_fvarId (results : List (Name × CtorInfo))
    (d : FunDecl .impure) : (annotateResultsFunDecl results d).fvarId = d.fvarId := by
  cases d; rfl

/-- Annotating a join point keeps its parameters. -/
@[simp] theorem annotateResultsFunDecl_params (results : List (Name × CtorInfo))
    (d : FunDecl .impure) : (annotateResultsFunDecl results d).params = d.params := by
  cases d; rfl

/-- The body of an annotated join point is the annotation of its body. -/
@[simp] theorem annotateResultsFunDecl_value (results : List (Name × CtorInfo))
    (d : FunDecl .impure) :
    (annotateResultsFunDecl results d).value = annotateResults results d.value := by
  cases d; rfl

/-- Annotating a `cases` keeps its discriminant. -/
@[simp] theorem annotateResultsCases_discr (results : List (Name × CtorInfo))
    (cs : Cases .impure) : (annotateResultsCases results cs).discr = cs.discr := by
  cases cs; rfl

/-- Annotating the join points after inserting `d` is inserting the annotated `d` into the
annotated join points. -/
theorem annotateResultsJoins_insert (results : List (Name × CtorInfo)) (J : JoinEnv)
    (d : FunDecl .impure) :
    annotateResultsJoins results (J.insert d) =
      (annotateResultsJoins results J).insert (annotateResultsFunDecl results d) := by
  funext x
  simp only [annotateResultsJoins, JoinEnv.insert, annotateResultsFunDecl_fvarId]
  split <;> rfl

/-- The annotation of the empty join-point environment is empty. -/
theorem annotateResultsJoins_empty (results : List (Name × CtorInfo)) :
    annotateResultsJoins results .empty = .empty := rfl

/-- `findCtorBody? tag` on the annotated alternatives gives the annotation of the code it gives on
the original alternatives (`none` when that is `none`). -/
theorem findCtorBody?_annotateResults (results : List (Name × CtorInfo)) (tag : Nat) :
    ∀ alts : List (Alt .impure),
      findCtorBody? tag (annotateResultsAltList results alts) =
        (findCtorBody? tag alts).map (annotateResults results)
  | [] => rfl
  | .ctorAlt info k _ :: alts => by
      simp only [annotateResultsAltList, annotateResultsAlt, findCtorBody?]
      split
      · rfl
      · exact findCtorBody?_annotateResults results tag alts
  | .default _ :: alts => by
      simp only [annotateResultsAltList, annotateResultsAlt, findCtorBody?]
      exact findCtorBody?_annotateResults results tag alts

/-- `findDefaultBody?` on the annotated alternatives gives the annotation of the code it gives on
the original alternatives (`none` when that is `none`). -/
theorem findDefaultBody?_annotateResults (results : List (Name × CtorInfo)) :
    ∀ alts : List (Alt .impure),
      findDefaultBody? (annotateResultsAltList results alts) =
        (findDefaultBody? alts).map (annotateResults results)
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by
      simp only [annotateResultsAltList, annotateResultsAlt, findDefaultBody?]
      exact findDefaultBody?_annotateResults results alts
  | .default _ :: _ => rfl

/-- Selecting an alternative commutes with the annotation. -/
theorem selectAlt?_annotateResults (results : List (Name × CtorInfo)) (tag : Nat)
    (cs : Cases .impure) :
    selectAlt? tag (annotateResultsCases results cs).alts.toList =
      (selectAlt? tag cs.alts.toList).map (annotateResults results) := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  show selectAlt? tag (annotateResultsAltList results alts) =
    (selectAlt? tag alts).map (annotateResults results)
  unfold selectAlt?
  rw [findCtorBody?_annotateResults]
  cases findCtorBody? tag alts with
  | some _ => rfl
  | none => exact findDefaultBody?_annotateResults results alts

/-- The one alternative of `resultCases` is selected at the index of its constructor. -/
theorem selectAlt?_resultCases (info : CtorInfo) (next : Code .impure)
    (h : Purity.impure = .impure) :
    selectAlt? info.cidx [Alt.ctorAlt info next h] = some next := by
  simp [selectAlt?, findCtorBody?]

/-! ## Runs of the annotation -/

variable {rt : RuntimeModel}

/-- Every call of `R` of a function that `results` names returns a value whose tag in the state
after the call is the index of the constructor that `results` gives the function. -/
def ResultTags (R : CallRel rt) (results : List (Name × CtorInfo)) : Prop :=
  ∀ f info, results.lookup f = some info → ∀ values state state' result,
    R f values state state' result → rt.tag result state' = some info.cidx

/-- A let value with a constructor of `results` is a full application, and its evaluation is a
call of its function. -/
theorem EvalLet.call_of_resultCtor {results : List (Name × CtorInfo)} {state state' : rt.State}
    {type : Expr} {value : LetValue .impure} {result : rt.Value} {info : CtorInfo}
    (hinfo : resultCtor? results value = some info)
    (heval : EvalLet rt state type value state' result) :
    ∃ f values, results.lookup f = some info ∧ rt.call f values state state' result := by
  cases heval with
  | fullApply _ hcall => exact ⟨_, _, hinfo, hcall⟩
  | _ => simp [resultCtor?] at hinfo

/-- A `let` and its continuation run as the `let` with `resultCases` after it, when the value of
the `let` is a call whose result has the tag of the constructor. -/
theorem exec_annotateLet {results : List (Name × CtorInfo)}
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (htag : ∀ state x value other, rt.tag other (rt.write state x value) = rt.tag other state)
    (hresults : ResultTags rt.call results)
    {J : JoinEnv} {state state' : rt.State} {decl : LetDecl .impure} {value : rt.Value}
    {next : Code .impure} {res : ExecResult rt}
    (hvalue : EvalLet rt state decl.type decl.value state' value)
    (hnext : Exec rt J (rt.write state' decl.fvarId value) next res) :
    Exec rt J state (annotateLet results decl next) res := by
  unfold annotateLet
  cases hinfo : resultCtor? results decl.value with
  | none => exact .letStep hvalue hnext
  | some info =>
      obtain ⟨f, values, hf, hcall⟩ := EvalLet.call_of_resultCtor hinfo hvalue
      refine .letStep hvalue (.cases (tag := info.cidx) (body := next) (hread _ _ _) ?_ ?_ hnext)
      · rw [htag]; exact hresults f info hf values state state' value hcall
      · exact selectAlt?_resultCases info next _

/-- **The annotation keeps every run.** For a runtime model whose `read` reads back a `write` and
whose `tag` does not read the locals, every run of `c` with the join points `J` is a run of
`annotateResults results c` with the annotated join points, with the same result, when every call
of a function that `results` names returns a value with the tag of its constructor. -/
theorem exec_annotateResults {results : List (Name × CtorInfo)}
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (htag : ∀ state x value other, rt.tag other (rt.write state x value) = rt.tag other state)
    (hresults : ResultTags rt.call results) :
    ∀ {J : JoinEnv} {s : rt.State} {c : Code .impure} {res : ExecResult rt},
      Exec rt J s c res → Exec rt (annotateResultsJoins results J) s (annotateResults results c) res
  | _, _, _, _, .letStep hv hn =>
      exec_annotateLet hread htag hresults hv (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .joinPoint hn => by
      have ih := exec_annotateResults hread htag hresults hn
      rw [annotateResultsJoins_insert] at ih
      exact .joinPoint ih
  | J, s, _, _, .jump (decl := decl) (values := values) (state' := s') (fvarId := x) hj ha hb
      hbody => by
      have hj' : annotateResultsJoins results J x = some (annotateResultsFunDecl results decl) := by
        simp only [annotateResultsJoins, hj, Option.map_some]
      have hb' : bindParams rt (annotateResultsFunDecl results decl).params.toList values s =
          some s' := by
        rw [annotateResultsFunDecl_params]; exact hb
      have ih := exec_annotateResults hread htag hresults hbody
      rw [← annotateResultsFunDecl_value] at ih
      exact .jump hj' ha hb' ih
  | _, _, _, _, .cases (cases := cs) (body := body) hd ht hs hbody => by
      refine .cases (cases := annotateResultsCases results cs)
        (body := annotateResults results body) ?_ ht ?_
        (exec_annotateResults hread htag hresults hbody)
      · rw [annotateResultsCases_discr]; exact hd
      · rw [selectAlt?_annotateResults, hs]; rfl
  | _, _, _, _, .return hv => .return hv
  | _, _, _, _, .unreachable => .unreachable
  | _, _, _, _, .objectSet h1 h2 h3 hn =>
      .objectSet h1 h2 h3 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .usizeSet h1 h2 h3 hn =>
      .usizeSet h1 h2 h3 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .scalarSet h1 h2 h3 hn =>
      .scalarSet h1 h2 h3 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .setTag h1 h2 hn => .setTag h1 h2 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .increment h1 h2 hn =>
      .increment h1 h2 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .decrement h1 h2 hn =>
      .decrement h1 h2 (exec_annotateResults hread htag hresults hn)
  | _, _, _, _, .delete h1 h2 hn => .delete h1 h2 (exec_annotateResults hread htag hresults hn)

/-- **The annotation keeps every closed call.** For a runtime model whose `read` reads back a
`write` and whose `tag` does not read the locals, every closed call of `P` is a closed call of the
annotated declarations, for every primitive relation, entry and exit, when every closed call of
`P` of a function that `results` names returns a value with the tag of its constructor. -/
theorem closedCall_annotateResults {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {results : List (Name × CtorInfo)}
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (htag : ∀ state x value other, rt.tag other (rt.write state x value) = rt.tag other state)
    (hresults : ResultTags (closedCall P prim enter leave) results)
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall P prim enter leave f vs s s' r) :
    closedCall (P.map (annotateResultsDecl results)) prim enter leave f vs s s' r := by
  refine closedCall_induction
    (T := (closedCall (P.map (annotateResultsDecl results)) prim enter leave : CallRel rt))
    (fun _ _ _ _ _ hp => closedCall_prim hp) ?_ h
  intro R hRP hRT d hd body hval vs s s₀ r s₁ hb he
  have hR : ResultTags (rt := withCall rt R) R results :=
    fun f info hf values state state' result hcall =>
      hresults f info hf values state state' result (hRP _ _ _ _ _ hcall)
  have he' : Exec (withCall rt R) .empty s₀ (annotateResults results body) (.returned r s₁) := by
    have := exec_annotateResults (rt := withCall rt R) hread htag hR he
    rwa [annotateResultsJoins_empty] at this
  have hval' : (annotateResultsDecl results d).value = .code (annotateResults results body) := by
    simp only [annotateResultsDecl, hval]
  exact closedCall_body (d := annotateResultsDecl results d) (List.mem_map_of_mem hd) hval' hb
    (exec_mono (rt := withCall rt R) hRT he')

/-! ## Bodies that return a cell of a constructor -/

/-- `code` returns the value that its last `let` builds with the constructor `info`: `code` is a
run of `let`, `inc`, `dec` and `del` steps ended by `let x := ctor info args; return x`. -/
inductive ReturnsCtor (info : CtorInfo) : Code .impure → Prop where
  /-- `let x := ctor info args; return x`. -/
  | ctor {decl : LetDecl .impure} {args : Array (Arg .impure)}
      (hvalue : decl.value = .ctor info args) : ReturnsCtor info (.let decl (.return decl.fvarId))
  /-- A `let` before a body that returns a value of `info`. -/
  | «let» {decl : LetDecl .impure} {next : Code .impure} (hnext : ReturnsCtor info next) :
      ReturnsCtor info (.let decl next)
  /-- An `inc` before a body that returns a value of `info`. -/
  | inc {x : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure}
      (hnext : ReturnsCtor info next) : ReturnsCtor info (.inc x count check persistent next)
  /-- A `dec` before a body that returns a value of `info`. -/
  | dec {x : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
      {next : Code .impure} (hnext : ReturnsCtor info next) :
      ReturnsCtor info (.dec x count check persistent objects next)
  /-- A `del` before a body that returns a value of `info`. -/
  | del {x : FVarId} {next : Code .impure} (hnext : ReturnsCtor info next) :
      ReturnsCtor info (.del x next)

/-- A run of a body that returns a value of the constructor `info` returns a value with the tag
`info.cidx`, for a runtime model whose constructor allocation gives the value the tag of the
constructor, whose `read` reads back a `write` and whose `tag` does not read the locals. -/
theorem ReturnsCtor.tag_of_exec {info : CtorInfo} {code : Code .impure}
    (hcode : ReturnsCtor info code)
    (halloc : ∀ values state state' result, rt.allocCtor info values state state' result →
      rt.tag result state' = some info.cidx)
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (htag : ∀ state x value other, rt.tag other (rt.write state x value) = rt.tag other state)
    {J : JoinEnv} {state final : rt.State} {result : rt.Value}
    (h : Exec rt J state code (.returned result final)) : rt.tag result final = some info.cidx := by
  induction hcode generalizing state with
  | ctor hvalue =>
      cases h with
      | letStep hv hn =>
          rw [hvalue] at hv
          cases hv with
          | constructor _ hal =>
              cases hn with
              | «return» hr =>
                  rw [hread] at hr
                  obtain rfl := Option.some.inj hr
                  rw [htag]
                  exact halloc _ _ _ _ hal
  | «let» _ ih => cases h with | letStep _ hn => exact ih hn
  | inc _ ih => cases h with | increment _ _ hn => exact ih hn
  | dec _ ih => cases h with | decrement _ _ hn => exact ih hn
  | del _ ih => cases h with | delete _ _ hn => exact ih hn

/-- **The constructors of the results of closed calls.** Every closed call of `P` of a function
that `results` names returns a value with the tag of its constructor, when the primitive calls of
those functions do, every body of a declaration of `P` with such a name returns a value of the
constructor (`ReturnsCtor`), the constructor allocation gives the tag of the constructor, `read`
reads back a `write`, and neither `write` nor `leave` changes a tag. -/
theorem resultTags_closedCall {P : List (Decl .impure)} {prim : CallRel rt}
    {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {results : List (Name × CtorInfo)}
    (halloc : ∀ info values state state' result, rt.allocCtor info values state state' result →
      rt.tag result state' = some info.cidx)
    (hread : ∀ state x value, rt.read (rt.write state x value) x = some value)
    (htag : ∀ state x value other, rt.tag other (rt.write state x value) = rt.tag other state)
    (hleave : ∀ state final value, rt.tag value (leave state final) = rt.tag value final)
    (hprim : ResultTags prim results)
    (hbodies : ∀ d ∈ P, ∀ info, results.lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body) :
    ResultTags (closedCall P prim enter leave) results := by
  intro f info hf values state state' result h
  refine closedCall_induction
    (T := fun f _ _ state' result => ∀ info, results.lookup f = some info →
      rt.tag result state' = some info.cidx)
    (fun f vs s s' r hp info hinfo => hprim f info hinfo vs s s' r hp) ?_ h info hf
  intro R _ _ d hd body hval vs s s₀ r s₁ _ he info hinfo
  exact (hleave s s₁ r).trans ((hbodies d hd info hinfo body hval).tag_of_exec
    (rt := withCall rt R) (halloc info) hread htag he)

/-! ## Finding the bodies that return a cell of a constructor -/

/-- The constructor that `let decl; next` returns at once: `info` when the value of `decl` is
`ctor info args` and `next` returns its variable. -/
def lastCtor? (decl : LetDecl .impure) : Code .impure → Option CtorInfo
  | .return x =>
    match decl.value with
    | .ctor info _ _ => if x.name = decl.fvarId.name then some info else none
    | _ => none
  | _ => none

/-- The constructor that `code` returns when `code` is a run of `let`, `inc`, `dec` and `del`
steps ended by `let x := ctor info args; return x`. -/
def returnsCtor? : Code .impure → Option CtorInfo
  | .let d k =>
    match lastCtor? d k with
    | some info => some info
    | none => returnsCtor? k
  | .inc _ _ _ _ k _ => returnsCtor? k
  | .dec _ _ _ _ _ k _ => returnsCtor? k
  | .del _ k _ => returnsCtor? k
  | _ => none

/-- `lastCtor?` gives only constructors that `let decl; next` returns (`ReturnsCtor`). -/
theorem lastCtor?_sound {decl : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
    (h : lastCtor? decl next = some info) : ReturnsCtor info (.let decl next) := by
  cases next with
  | «return» x =>
      cases hvalue : decl.value with
      | ctor info' args _ =>
          simp only [lastCtor?, hvalue] at h
          split at h
          · rename_i hx
            cases h
            have hfv : x = decl.fvarId := by
              cases x
              cases hfd : decl.fvarId
              rw [hfd] at hx
              cases hx
              rfl
            subst hfv
            exact .ctor hvalue
          · cases h
      | _ => simp [lastCtor?, hvalue] at h
  | _ => simp [lastCtor?] at h

/-- `returnsCtor?` gives only constructors that the code returns (`ReturnsCtor`). -/
theorem returnsCtor?_sound {info : CtorInfo} :
    ∀ {code : Code .impure}, returnsCtor? code = some info → ReturnsCtor info code
  | .let d k, h => by
      simp only [returnsCtor?] at h
      split at h
      · rename_i hlast
        cases h
        exact lastCtor?_sound hlast
      · exact .let (returnsCtor?_sound h)
  | .inc _ _ _ _ _ _, h => by
      simp only [returnsCtor?] at h
      exact .inc (returnsCtor?_sound h)
  | .dec _ _ _ _ _ _ _, h => by
      simp only [returnsCtor?] at h
      exact .dec (returnsCtor?_sound h)
  | .del _ _ _, h => by
      simp only [returnsCtor?] at h
      exact .del (returnsCtor?_sound h)
  | .fun .., h | .jp .., h | .jmp .., h | .cases .., h | .return .., h | .unreach .., h
  | .oset .., h | .uset .., h | .sset .., h | .setTag .., h => by simp [returnsCtor?] at h

/-- The functions of `P` whose body returns a value of a constructor (`returnsCtor?`), with that
constructor. -/
def resultCtors (P : List (Decl .impure)) : List (Name × CtorInfo) :=
  P.filterMap fun d =>
    match d.value with
    | .code body => (returnsCtor? body).map (d.name, ·)
    | .extern _ => none

/-- An entry of `resultCtors P` is a declaration of `P` whose body returns a value of the
constructor. -/
theorem mem_resultCtors {P : List (Decl .impure)} {f : Name} {info : CtorInfo}
    (h : (f, info) ∈ resultCtors P) :
    ∃ d ∈ P, d.name = f ∧ ∃ body, d.value = .code body ∧ returnsCtor? body = some info := by
  obtain ⟨d, hd, hmap⟩ := List.mem_filterMap.1 h
  revert hmap
  cases hval : d.value with
  | code body =>
      intro hmap
      cases hret : returnsCtor? body with
      | none => simp [hret] at hmap
      | some info' =>
          simp only [hret, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, rfl⟩ := hmap
          exact ⟨d, hd, rfl, body, hval, hret⟩
  | extern _ => intro hmap; cases hmap

/-- **The bodies of the functions of `resultCtors P` return values of their constructors**, for
every program whose declarations have distinct names. -/
theorem resultCtors_bodies {P : List (Decl .impure)} (hnodup : (P.map (·.name)).Nodup) :
    ∀ d ∈ P, ∀ info, (resultCtors P).lookup d.name = some info → ∀ body,
      d.value = .code body → ReturnsCtor info body := by
  intro d hd info hinfo body hbody
  obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hinfo
  have hmem : (d.name, info) ∈ resultCtors P := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨d', hd', hname, body', hval', hret⟩ := mem_resultCtors hmem
  obtain rfl := Source.eq_of_mem_of_name_eq hnodup hd' hd hname
  rw [hval'] at hbody
  cases hbody
  exact returnsCtor?_sound hret

/-- **The primitive calls of the functions outside `P` meet `ResultTags` at `resultCtors P`**, which
names only functions of `P`. -/
theorem resultTags_outside {P : List (Decl .impure)} {prim : CallRel rt}
    (houtside : ∀ f values state state' result, prim f values state state' result →
      ∀ d ∈ P, d.name ≠ f) :
    ResultTags prim (resultCtors P) := by
  intro f info hinfo values state state' result hcall
  obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hinfo
  have hmem : (f, info) ∈ resultCtors P := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨d, hd, hname, -⟩ := mem_resultCtors hmem
  exact absurd hname (houtside f values state state' result hcall d hd)

end CertiLean.Source.Ownership
