/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.JoinTyped

import all Lean.Compiler.LCNF.Basic

/-!
# Typed jumps of checked bodies

`CasesFit` (`Ownership/TreeFacts.lean`) asks of a jump `jmp k args` the jump fact `jumps k args`
at the state of the jump. `CasesFit.ofEveryAlt` (`Ownership/TypedRun.lean`) gives `CasesFit` at
jump facts that hold at every state; in a body that the decidable check `checkedCalls` accepts,
the state of every jump has typed variables that cover the variables of its join point and give
its arguments the kinds of the parameters:

* `TypedJump joinParams joinVars k args state`: the facts that `checkedCalls` gives at the state
  of a jump `jmp k args`.
* `CasesFit.ofCheckedCalls`: every body that `checkedCalls` and `everyAlt p` accept, from typed
  variables in a state of `FieldsObjects`, meets `CasesFit` at a condition `fit` that holds at
  every alternative that meets `p`, at jump facts that hold where `TypedJump` holds: for every
  program and every such body.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `TypedJump joinParams joinVars k args state`: in `state`, some typed variables `vars`
(`VarsTyped`) give the arguments `args` the kinds of the parameters `joinParams k` (`argsKind`)
and cover the variables `joinVars k` (`varsCover`), and every object field of the heap is an
object (`FieldsObjects`): what `checkedCalls` asks at a jump `jmp k args`, at the state of the
jump. -/
def TypedJump (joinParams : FVarId → List (Param .impure))
    (joinVars : FVarId → List (FVarId × Expr)) (k : FVarId) (args : List (Arg .impure))
    (state : Runtime.State) : Prop :=
  ∃ vars, VarsTyped vars state ∧ FieldsObjects state ∧ argsKind vars (joinParams k) args = true ∧
    varsCover vars (joinVars k) = true

section Checked
variable {primitives : Primitives} {decls : List (Decl .impure)}
  {kinds : Name → Option (Option Bool)} {returns : Option (Option Bool)}
  {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
  {R : Source.CallRel (ghostRC (model primitives))}
  {fit : Runtime.State → Alt .impure → Runtime.Value → Prop} {p : Alt .impure → Bool}
  (hp : ∀ state alt value, p alt = true → fit state alt value)
  (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
  (hfields : primitives.KeepsFields)
  (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
  (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
    (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
    ValueFits kind v)
  (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
    FieldsObjects s → FieldsObjects s')
include hp hkeeps hprims hfields hlocals hkinds hheap
-- the recursive calls of the mutual block below take these variables as fixed parameters
set_option linter.unusedSectionVars false

mutual
/-- `CasesFit` of every code that `checkedCalls` and `everyAlt p` accept from typed variables
`vars` (`VarsTyped`) in a state of `FieldsObjects`, at a condition `fit` that holds at every
alternative that meets `p` and jump facts `jumps` that hold where `TypedJump` holds, under
primitives that keep the locals and `FieldsObjects` and calls `R` as in `exec_fieldsObjects`:
every step keeps the typed variables and `FieldsObjects` (as in `exec_fieldsObjects`), a jump
meets `TypedJump` by `checkedCalls`, and the code of a join point is checked from the state that
a typed jump binds (`jump_typed`). For every program and every such code. -/
theorem CasesFit.ofCheckedCalls :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, TypedJump joinParams joinVars j args state → jumps j args state) →
      everyAlt p code = true → ∀ {vars : List (FVarId × Expr)},
      checkedCalls joinParams joinVars decls kinds returns vars code = true →
      ∀ state, VarsTyped vars state → FieldsObjects state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code
  | .let d k, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [CasesFit]
      intro _ _ hev
      have hargs := callChecked_args (R := R) hv hcheck.1.1
      have hf' := evalLet_fieldsObjects hfields (fun f args heq values s' v hev' hcall =>
          hheap f values _ s' v hcall (hargs f args heq values hev'))
        (fun values hev' => objectArgs_values hv hcheck.1.2
          (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
            (c := (ghostRC (model primitives)).call) hev')) hev hf
      exact CasesFit.ofCheckedCalls k hj h hcheck.2 _
        ((hv.ofLocals (evalLet_locals hkeeps hlocals hev)).letVars
          (evalLet_fits hprims hkinds hargs · hf hev)) (hf'.ofHeap rfl)
  | .fun .., _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, hj, h, _, hcheck, state, hv, hf => by
      simp only [everyAlt, Bool.and_eq_true] at h
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [CasesFit]
      refine CasesFit.ofCheckedCalls k ?_ h.2 hcheck.2 state hv hf
      intro j args state' hjump
      split
      · exact FunCasesFit.ofCheckedCalls d hj h.1 hjump ⟨(eq_of_beq ‹_›).symm, hcheck.1⟩
      · exact hj j args state' hjump
  | .jmp j args, _, hj, _, vars, hcheck, state, hv, hf => by
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [CasesFit]
      exact hj j args.toList state ⟨vars, hv, hf, hcheck.1, hcheck.2⟩
  | .cases cs, _, hj, h, _, hcheck, state, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact CasesCasesFit.ofCheckedCalls cs hj h hcheck state hv hf
  | .return _, _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (ObjectSet.locals hset)) (hf.objectSet hset)
  | .uset _ _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (USizeSet.locals hset)) (hf.usizeSet hset)
  | .sset _ _ _ _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (ScalarSet.locals hset)) (hf.scalarSet hset)
  | .setTag _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ hset => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (SetTag.locals hset)) (hf.setTag hset)
  | .inc _ _ _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ hinc => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (congrArg State.locals hinc)) (hf.ofHeap (congrArg State.heap hinc))
  | .dec _ _ _ _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ hdec => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (congrArg State.locals hdec)) (hf.ofHeap (congrArg State.heap hdec))
  | .del _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [everyAlt] at h
      simp only [checkedCalls] at hcheck
      simp only [CasesFit]
      exact fun _ _ _ hdel => CasesFit.ofCheckedCalls k hj h hcheck _
        (hv.ofLocals (congrArg State.locals hdel)) (hf.ofHeap (congrArg State.heap hdel))
  termination_by structural code => code
/-- `CasesFit.ofCheckedCalls` of the code of a join point `decl` that `funCheckedCalls` accepts,
bound at its variable `k`, from the state that a jump `jmp k args` that meets `TypedJump` binds
(`jump_typed`). -/
theorem FunCasesFit.ofCheckedCalls :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, TypedJump joinParams joinVars j args state → jumps j args state) →
      funEveryAlt p decl = true → ∀ {k : FVarId} {args : List (Arg .impure)}
      {state : Runtime.State}, TypedJump joinParams joinVars k args state →
      decl.fvarId = k ∧ funCheckedCalls joinParams joinVars decls kinds returns decl = true →
      ∀ values, EvalArgs (Source.withCall (ghostRC (model primitives)) R) state args values →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps values state decl
  | .mk _ _ _ _ b, _, hj, h, _, args, _, ⟨_, hv, hf, hargs, hcover⟩, hdecl, _, hev => by
      simp only [funEveryAlt] at h
      simp only [FunCasesFit]
      intro bound hbind
      obtain ⟨hv', hf', hb⟩ := jump_typed (args := ⟨args⟩) hv hf
        (by simp only [checkedCalls, Bool.and_eq_true]; exact ⟨hargs, hcover⟩) hdecl hev hbind
      exact CasesFit.ofCheckedCalls b hj h hb bound hv' hf'
  termination_by structural decl => decl
/-- `CasesFit.ofCheckedCalls` at a `cases`. -/
theorem CasesCasesFit.ofCheckedCalls :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, TypedJump joinParams joinVars j args state → jumps j args state) →
      casesEveryAlt p cs = true → ∀ {vars : List (FVarId × Expr)},
      casesCheckedCalls joinParams joinVars decls kinds returns vars cs = true →
      ∀ state, VarsTyped vars state → FieldsObjects state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state cs
  | .mk _ _ _ ⟨alts⟩, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [casesEveryAlt, altsEveryAlt] at h
      simp only [casesCheckedCalls, altsCheckedCalls] at hcheck
      simp only [CasesCasesFit, AltsCasesFit]
      exact ⟨fun alt halt _ _ _ _ _ _ => hp _ alt _ (altListEveryAlt_mem h alt halt),
        AltListCasesFit.ofCheckedCalls alts hj h hcheck _ hv hf⟩
  termination_by structural cs => cs
/-- `CasesFit.ofCheckedCalls` of the alternatives in a list. -/
theorem AltListCasesFit.ofCheckedCalls :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, TypedJump joinParams joinVars j args state → jumps j args state) →
      altListEveryAlt p alts = true → ∀ {vars : List (FVarId × Expr)},
      altListCheckedCalls joinParams joinVars decls kinds returns vars alts = true →
      ∀ state, VarsTyped vars state → FieldsObjects state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alts
  | [], _, _, _, _, _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [altListEveryAlt, Bool.and_eq_true] at h
      simp only [altListCheckedCalls, Bool.and_eq_true] at hcheck
      simp only [AltListCasesFit]
      exact ⟨AltCasesFit.ofCheckedCalls a hj h.1 hcheck.1 _ hv hf,
        AltListCasesFit.ofCheckedCalls alts hj h.2 hcheck.2 _ hv hf⟩
  termination_by structural alts => alts
/-- `CasesFit.ofCheckedCalls` of the code of an alternative. -/
theorem AltCasesFit.ofCheckedCalls :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, TypedJump joinParams joinVars j args state → jumps j args state) →
      altEveryAlt p alt = true → ∀ {vars : List (FVarId × Expr)},
      altCheckedCalls joinParams joinVars decls kinds returns vars alt = true →
      ∀ state, VarsTyped vars state → FieldsObjects state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alt
  | .alt _ _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [altCheckedCalls] at hcheck
      simp only [AltCasesFit]
      exact CasesFit.ofCheckedCalls k hj h.2 hcheck _ hv hf
  | .ctorAlt _ k _, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [altCheckedCalls] at hcheck
      simp only [AltCasesFit]
      exact CasesFit.ofCheckedCalls k hj h.2 hcheck _ hv hf
  | .default k, _, hj, h, _, hcheck, _, hv, hf => by
      simp only [altEveryAlt, Bool.and_eq_true] at h
      simp only [altCheckedCalls] at hcheck
      simp only [AltCasesFit]
      exact CasesFit.ofCheckedCalls k hj h.2 hcheck _ hv hf
  termination_by structural alt => alt
end

end Checked

/-- Two lists with the same images under `f` pair the same elements of a third list at elements
of the same image: a pair `(a, b)` of `l₁.zip l₃` has a pair `(a', b)` in `l₂.zip l₃` with
`f a' = f a`. -/
theorem mem_zip_of_map_eq {α β γ : Type} {f : α → γ} :
    ∀ {l₁ l₂ : List α} {l₃ : List β} {a : α} {b : β}, l₁.map f = l₂.map f →
      (a, b) ∈ l₁.zip l₃ → ∃ a', (a', b) ∈ l₂.zip l₃ ∧ f a' = f a
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, heq, _ => nomatch heq
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, y :: ys, z :: zs, a, b, heq, h => by
      simp only [List.map_cons, List.cons.injEq] at heq
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨y, by simp, heq.1.symm⟩
      · obtain ⟨a', hmem, hf⟩ := mem_zip_of_map_eq heq.2 h
        exact ⟨a', by simp [hmem], hf⟩

/-- `checkedCalls` and `everyAlt p` of a body give `funCheckedCalls` and `funEveryAlt p` of each
of its leading join points (`joinDecls`) and `checkedCalls` and `everyAlt p` of the code after
them (`joinTail`), from the same typed variables. -/
theorem joinDecls_checked {joinParams : FVarId → List (Param .impure)}
    {joinVars : FVarId → List (FVarId × Expr)} {decls : List (Decl .impure)}
    {kinds : Name → Option (Option Bool)} {returns : Option (Option Bool)}
    {p : Alt .impure → Bool} {vars : List (FVarId × Expr)} :
    ∀ {body : Code .impure}, checkedCalls joinParams joinVars decls kinds returns vars body = true →
      everyAlt p body = true →
      (∀ decl ∈ joinDecls body,
        funCheckedCalls joinParams joinVars decls kinds returns decl = true ∧
          funEveryAlt p decl = true) ∧
      checkedCalls joinParams joinVars decls kinds returns vars (joinTail body) = true ∧
        everyAlt p (joinTail body) = true
  | .jp d k, hc, he => by
      simp only [checkedCalls, everyAlt, Bool.and_eq_true] at hc he
      obtain ⟨h₁, h₂, h₃⟩ := joinDecls_checked hc.2 he.2
      refine ⟨fun decl hdecl => ?_, h₂, h₃⟩
      simp only [joinDecls, List.mem_cons] at hdecl
      rcases hdecl with rfl | hdecl
      · exact ⟨hc.1, he.1⟩
      · exact h₁ decl hdecl
  | .let .., hc, he | .fun .., hc, he | .jmp .., hc, he | .cases _, hc, he | .return _, hc, he
    | .unreach _, hc, he | .oset .., hc, he | .uset .., hc, he | .sset .., hc, he
    | .setTag .., hc, he | .inc .., hc, he | .dec .., hc, he | .del .., hc, he =>
      ⟨fun _ h => by simp [joinDecls] at h, hc, he⟩

/-- `OwningCall.closedJoinFields` with its jump facts and `cases` premises discharged by the
decidable checks: for every program `P` that the checker accepts with `W`, whose bodies pass
`joinShape`, `checkedCalls` at tables `joinParams` and `joinVars` for the whole program and
`everyAlt p` at a condition `p` whose alternatives meet `AltValue`, and whose join points take as
objects (`objects`) only typed variables at a definite reference type (`refType ty = some true`)
among the parameters and the variables `joinVars` of the join point, the closed calls meet
`OwningCall` from the caller states of `FieldsObjects` and return values of the kinds of their
functions (`KindResults`), at the jump facts `TypedJump joinParams joinVars`: the code after the
join points fits its `cases` (`CasesFit.ofCheckedCalls` from the bound parameters), and a jump
that meets `TypedJump` binds the parameters of its join point to values of their kinds
(`jump_typed`): objects at the variables of `objects`, no heap reference at a parameter that is
not a reference, and a state from which the code of the join point fits its `cases`. For every
program and every such body. -/
theorem OwningCall.closedJoinChecked {primitives primitives' : Primitives}
    {pre : Name → List Runtime.Value → Prop} {P : Source.Program} {W : Witness}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
    {p : Alt .impure → Bool}
    (hcheck : Ownership.check P W = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hparamNames : ∀ d ∈ P.decls, ∀ param ∈ d.params.toList, param.fvarId.name ∈ names d)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      joinShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        (objects d) (names d) (pending d)
        (paramState d.params.toList) (codeFuel body + 1)
        { program := P, witness := W, entries := (W.joins.lookup d.name).getD [] } body = true)
    (htakes : ∀ d ∈ P.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true → LetPremise primitives primitives' value)
    (hcalls : ∀ d ∈ P.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind →
      CallPremise primitives primitives' function kind)
    (hprim : ∀ function values, pre function values → OwningCall primitives primitives' function
      values (owned function values) (borrowed function values))
    (hprimQ : ∀ function values state state' result, pre function values →
      primitives.call function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result)
    (howned : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, owned function values =
        (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2)
    (hborrowed : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, borrowed function values =
        (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hp : ∀ state alt value, p alt = true → AltValue state alt value)
    (halts : ∀ d ∈ P.decls, ∀ body, d.value = .code body → everyAlt p body = true)
    (hobjects : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ decl ∈ joinDecls body, ∀ entry,
      ∀ x ∈ objects d ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
        ∃ ty, (x, ty) ∈ bodyVars decl.params.toList (joinVars decl.fvarId) ∧ refType ty = some true)
    (function : Name) (values : List Runtime.Value) (hvalues : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => FieldsObjects state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, FieldsObjects state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result  := by
  have hchecked' : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true :=
    fun d hd body hval => ⟨joinParams, joinVars, hchecked d hd body hval⟩
  have hR : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit P.decls f vs →
        FieldsObjects s → FieldsObjects s' ∧ ∀ kind,
          callKinds { program := P, witness := W, entries := [] } calls scalar tagged f =
            some kind → ValueFits kind v :=
    fun _ hsub _ _ _ _ _ h hf => closedCall_typed hkeeps hprims hfields hnames hcall hchecked'
      (hsub _ _ _ _ _ h) hf
  refine OwningCall.closedJoinFields (jumps := TypedJump joinParams joinVars)
    (inv := fun _ _ => FieldsObjects) hcheck hnodup
    hnames hparamNames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps
    hprims hfields hcall hpre hchecked' ?_ ?_ (fun _ _ _ h => h)
    (fun R _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => Source.exec_mono
      (rt := Source.withCall (ghostRC (model primitives)) R) (fun _ _ _ _ _ h => ⟨h, id⟩) hexec)
    function values hvalues htyped
  · intro R hsub d hd body hval values hargs state bound hstate hbind
    obtain ⟨-, htail, hetail⟩ := joinDecls_checked (hchecked d hd body hval) (halts d hd body hval)
    exact CasesFit.ofCheckedCalls hp hkeeps hprims hfields
      (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
      (fun _ kind hkind _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).2 kind hkind)
      (fun _ _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).1) (joinTail body)
      (fun _ _ _ h => h) hetail htail bound (hargs.vars (hnames d hd) hbind)
      ((hstate.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind)
  · intro R hsub d hd body hval decl hdecl entry _ args before hjump
    obtain ⟨hdecls, -, -⟩ := joinDecls_checked (hchecked d hd body hval) (halts d hd body hval)
    obtain ⟨hfun, hevery⟩ := hdecls decl hdecl
    obtain ⟨vars, hv, hf, hargs, hcover⟩ := hjump
    refine ⟨fun values' after hev hbind => ?_, fun param arg hmem hnone value hev address => ?_⟩
    · obtain ⟨hv', hf', hb⟩ := jump_typed (primitives := primitives) (R := R) (args := ⟨args⟩) hv
        hf (by simp only [checkedCalls, Bool.and_eq_true]; exact ⟨hargs, hcover⟩) ⟨rfl, hfun⟩
        hev hbind
      refine ⟨fun x hx => ?_, TypedJump joinParams joinVars, ?_⟩
      · obtain ⟨ty, hmem, hty⟩ := hobjects d hd body hval decl hdecl entry x hx
        obtain ⟨value, hread, hfit⟩ := hv' x ty hmem
        rw [hty] at hfit
        obtain ⟨hobj, htag⟩ := hfit
        cases value with
        | heap address => exact ⟨address, hread⟩
        | tagged payload => exact absurd (htag payload rfl) (by decide)
        | scalar _ => exact hobj.elim
      · have he : everyAlt p decl.value = true := by
          cases decl
          exact hevery
        exact CasesFit.ofCheckedCalls hp hkeeps hprims hfields
          (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
          (fun _ kind hkind _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).2 kind hkind)
          (fun _ _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).1) decl.value
          (fun _ _ _ h => h) he hb after hv' hf'
    · simp only [funCheckedCalls_eq, Bool.and_eq_true, beq_iff_eq] at hfun
      obtain ⟨param', hmem', hparam⟩ := mem_zip_of_map_eq hfun.1.1 hmem
      simp only [argsKind, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hargs
      have harg := hargs.2 (param', arg) hmem'
      cases arg with
      | fvar x =>
          simp only [Option.any_eq_true] at harg
          obtain ⟨⟨y, ty⟩, hfind, hkind⟩ := harg
          have hkey : y = x := by simpa using List.find?_some hfind
          subst hkey
          have hfit := hv.evalArg (primitives := primitives) (List.mem_of_find?_eq_some hfind)
            hkind (match hev with | .fvar h => .fvar h)
          rw [hparam, hnone] at hfit
          exact hfit address
      | _ => simp at harg

/-- `refParams join`: the parameters of the join point `join` at a definite reference type
(`refType`, the type `obj`), as the objects of `joinShape` at it. -/
def refParams (join : Join) : List FVarId :=
  join.params.filterMap fun param =>
    if refType param.type = some true then some param.fvarId else none

/-- The `hobjects` premise of `OwningCall.closedJoinChecked` at the objects `refParams`: every
variable of `refParams` is a parameter of the join point at a definite reference type, so a typed
variable of its code (`bodyVars`) from every variables `outer` in scope. For every join point. -/
theorem refParams_bodyVars {join : Join} (outer : List (FVarId × Expr)) {x : FVarId}
    (hx : x ∈ refParams join) :
    ∃ ty, (x, ty) ∈ bodyVars join.params outer ∧ refType ty = some true := by
  simp only [refParams, List.mem_filterMap] at hx
  obtain ⟨param, hmem, hparam⟩ := hx
  split at hparam
  · next href =>
    cases hparam
    exact ⟨param.type, List.mem_append_left _ (List.mem_map.mpr ⟨param, hmem, rfl⟩), href⟩
  · cases hparam

/-- `programJoinTable kinds decls`: the entries of `joinTable` of the bodies of the declarations
`decls`, each from the typed parameters of its declaration, in the order of `decls`. -/
def programJoinTable (kinds : Name → Option (Option Bool)) (decls : List (Decl .impure)) :
    List (FVarId × List (Param .impure) × List (FVarId × Expr)) :=
  decls.flatMap fun d => match d.value with
    | .code body =>
        joinTable kinds (d.params.toList.map fun param => (param.fvarId, param.type)) body
    | _ => []

/-- `programJoinParams kinds decls`: the table of join parameters of a whole program for
`checkedCalls`, the parameters of the first entry of each variable in `programJoinTable kinds
decls` (none for a variable of no join point). With `programJoinVars`, the `hchecked` premise of
`OwningCall.closedJoinChecked` is a check of the program alone. A join point whose variable is
also the variable of an earlier join point of the program gets the earlier entry, and its
check may fail. -/
def programJoinParams (kinds : Name → Option (Option Bool)) (decls : List (Decl .impure))
    (j : FVarId) : List (Param .impure) :=
  (((programJoinTable kinds decls).lookup j).map (·.1)).getD []

/-- `programJoinVars kinds decls`: the table of the typed variables in scope at the join points of
a whole program for `checkedCalls`, from the first entry of each variable in `programJoinTable
kinds decls`. -/
def programJoinVars (kinds : Name → Option (Option Bool)) (decls : List (Decl .impure))
    (j : FVarId) : List (FVarId × Expr) :=
  (((programJoinTable kinds decls).lookup j).map (·.2)).getD []

end CertiLean.Source.Ownership.Invariant
