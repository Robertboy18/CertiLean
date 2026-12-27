/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Ownership.TypedContract

import all Lean.Compiler.LCNF.Basic

/-!
# The fit of `cases` on typed scalar variables

`CasesFit.ofLayouts` (module `CasesFitLayout`) gives the fit of the `cases` on variables of types
with layouts that the body does not bind again. Here the fit of a `cases` whose constructor
alternatives are of constructors without a heap cell (no `isRef`: a `Bool`, an enumeration) comes
from the kinds of the typed variables instead (`VarsTyped`): a variable of a type that is not a
reference reads no heap reference, which is all that `AltValue` asks at such an alternative. The
typed variables are those of `checkedCalls`: the parameters, the `let`s that `letFits` accepts
(the results of the calls of functions with a kind, `isShared`, word and byte projections,
unboxing, literals) and the parameters of join points. For every program:

* `casesScalar vars discr alts`: every constructor alternative of `alts` is of a constructor
  without `isRef`, at a scrutinee `discr` that is a typed variable of `vars` at a type that is not
  a reference. `AltValue.ofCasesScalar`: the fit premise of `CasesFit` at such a `cases`, from
  `VarsTyped`.
* `typedCases kinds joinVars vars code`: a decidable check that every `cases` of `code` passes
  `casesScalar` at the typed variables before it, which it follows as `checkedCalls` does
  (`letVars`, and `bodyVars` of the parameters of a join point and its variables `joinVars`).
* `typedCasesWith other kinds joinVars vars code`: `typedCases` where a `cases` passes
  `casesScalar` or a condition `other` of its scrutinee and alternatives; `typedCases_with`:
  `typedCases` gives it at every `other`.
* `CasesFit.ofTyped`: every code that `checkedCalls` and `typedCases` accept, from typed variables
  in a state of `FieldsObjects`, fits `AltValue` at its `cases`, at jump facts that hold at the
  jumps that `checkedCalls` accepts from such variables and states, under primitives that keep the
  locals, the kinds and `FieldsObjects` and calls that keep the locals, keep `FieldsObjects` at
  values with `ArgsFit` and return there values of the kinds `kinds`: every step keeps the typed
  variables and `FieldsObjects` (as in `exec_fieldsObjects`), and a jump binds the parameters of a
  checked join point to typed variables (`jump_typed`).
* `CasesFit.ofTypedWith`: the same walk for `typedCasesWith other` at a condition `fit` that
  holds where `AltValue` holds and at the alternatives of each `cases` that `other` accepts.
* `CasesFit.ofMixed`: a code with `cases` on typed scalar variables and `cases` on variables of
  types with layouts, which neither `typedCases` nor `layoutChecked` accepts alone: from a state
  of `VarsTyped`, `FieldsObjects` and `LayoutsHold`, every code that `checkedCalls` and
  `typedCasesWith (casesLayout layouts types)` accept and `layoutCheckedWith` accepts at the
  condition true (no `setTag`, no `let` of a variable of `types`) fits `AltValue` at its `cases`:
  the walk of the layouts gives `LayoutsHold` at every `cases` (`CasesFit.ofLayoutsWith`), the
  typed walk the fit where it holds, and `CasesFit.and` joins them. `CasesFit.ofMixedLets`: the
  same at `layoutCheckedLets` and a condition of the `let`s whose writes keep `LayoutsHold`.
* `OwningCall.closedFieldsTyped`: `OwningCall.closedFieldsAt` at the call condition `ArgsFit` and
  `FieldsObjects`, for every program whose bodies `checkedCalls` and `typedCases` accept at the
  same join tables, with no premise on the `cases` of the body runs: the calls of a body run are
  at values with `ArgsFit` from states of `FieldsObjects` (`exec_fieldsRestrict`), and every
  `cases` of it fits its value (`CasesFit.ofTyped` at the kinds and `FieldsObjects` of the closed
  calls, `closedCall_typed`).
* `mixedRuns`, `OwningCall.closedFieldsMixed`: the same at the call condition `ArgsFit`,
  `FieldsObjects` and `CallLayouts`, for every program whose bodies `checkedCalls` and
  `typedCasesWith (casesLayout layouts types)` accept at the same join tables, `layoutCheckedWith`
  accepts at the condition true and whose calls pass `CallsLayoutTyped`: the calls of a body run
  are at values with `ArgsFit` and their layouts from states of `FieldsObjects`
  (`exec_fieldsRestrict`, then `exec_layoutsRestrictWith`), and every `cases` of it fits its value
  (`CasesFit.ofMixed`, from `LayoutsHold.ofArgsLayouts` at the binding). `mixedRunsLets`: the
  body premises at `layoutCheckedLets` and a condition of the `let`s whose writes keep
  `LayoutsHold` (at the typed results of closed calls by `closedCall_resultLayouts`);
  `OwningCall.closedFieldsMixedLets`: the contract from them.
* `OwningCall.closedFieldsTypedModel`: the same at the source model, from
  `OwningCall.closedFieldsModelAt`, with the `cases` checked at the bodies of the program before
  its annotation with `resultCtors` and the calls at the annotation. `typedCasesCheck`,
  `typedCasesCheck_sound`: that premise as one `Bool` of the program, at its join tables.
* `OwningCall.closedFieldsMixedModel`: `OwningCall.closedFieldsMixed` at the source model, from
  `OwningCall.closedFieldsModelAt` and `mixedRuns` at the annotation with `resultCtors`, with the
  `cases` also checked at the bodies of the program before its annotation.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `casesScalar vars discr alts`: every constructor alternative of `alts` is of a constructor
without a heap cell (`isRef` false), at a scrutinee `discr` with an entry in `vars` at a type that
is not a reference (`refType`); every default alternative passes. -/
def casesScalar (vars : List (FVarId × Expr)) (discr : FVarId) (alts : List (Alt .impure)) :
    Bool :=
  alts.all fun alt => match alt with
    | .ctorAlt info _ _ => !info.isRef && vars.any fun v => v.1 == discr && (refType v.2).isNone
    | _ => true

/-- The fit premise of `CasesFit` at `cases` with `AltValue`, from `VarsTyped` and `casesScalar`
of the scrutinee and the alternatives: the scrutinee is a typed variable at a type that is not a
reference, so its value is no heap reference (`VarsTyped`), which is `AltValue` at a constructor
without `isRef`; a default alternative fits every value. For every program and every state. -/
theorem AltValue.ofCasesScalar {vars : List (FVarId × Expr)} {state : Runtime.State}
    {discr : FVarId} {alts : List (Alt .impure)} (h : VarsTyped vars state)
    (hcheck : casesScalar vars discr alts = true) :
    ∀ alt ∈ alts, ∀ value tag, state.read discr = some value →
      value.caseTag? state = some tag → selectAlt? tag alts = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → AltValue state alt value := by
  intro alt hmem value _ hread _ _ _
  have halt := List.all_eq_true.mp hcheck alt hmem
  cases alt with
  | default => trivial
  | ctorAlt info code =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq,
        Option.isNone_iff_eq_none] at halt
      obtain ⟨hnotRef, ⟨x, ty⟩, hmem', hx, hkind⟩ := halt
      obtain rfl : x = discr := hx
      obtain ⟨value', hread', hfit⟩ := h x ty hmem'
      obtain rfl : value' = value := Option.some.inj (hread'.symm.trans hread)
      simp only [AltValue, hnotRef, Bool.false_eq_true, ↓reduceIte]
      revert hfit
      rw [hkind]
      exact id
  | alt _ _ _ h => nomatch h

mutual
/-- `typedCases kinds joinVars vars code`: every `cases` of `code`, also inside its join points,
passes `casesScalar` at the typed variables before it, starting from `vars` and adding the
variables of the `let`s by `letVars`, as `checkedCalls` does; the code of a join point
`jp k params := body` is checked from its parameters and the variables `joinVars k`
(`bodyVars`). -/
def typedCases (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : Code .impure → Bool
  | .let d k => typedCases kinds joinVars (letVars kinds vars d) k
  | .fun _ _ _ => true
  | .jp d k => funTypedCases kinds joinVars d && typedCases kinds joinVars vars k
  | .jmp _ _ => true
  | .cases cs => casesTypedCases kinds joinVars vars cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => typedCases kinds joinVars vars k
  | .uset _ _ _ k _ => typedCases kinds joinVars vars k
  | .sset _ _ _ _ _ k _ => typedCases kinds joinVars vars k
  | .setTag _ _ k _ => typedCases kinds joinVars vars k
  | .inc _ _ _ _ k _ => typedCases kinds joinVars vars k
  | .dec _ _ _ _ _ k _ => typedCases kinds joinVars vars k
  | .del _ k _ => typedCases kinds joinVars vars k
  termination_by structural c => c
/-- `typedCases` of the code of a join point `jp k params := body`, from its parameters and the
variables of `joinVars k` of other names (`bodyVars`). -/
def funTypedCases (kinds : Name → Option (Option Bool))
    (joinVars : FVarId → List (FVarId × Expr)) : FunDecl .impure → Bool
  | .mk k _ params _ body => typedCases kinds joinVars (bodyVars params.toList (joinVars k)) body
  termination_by structural d => d
/-- `typedCases` at a `cases`: `casesScalar`, and `typedCases` of every alternative. -/
def casesTypedCases (kinds : Name → Option (Option Bool))
    (joinVars : FVarId → List (FVarId × Expr)) (vars : List (FVarId × Expr)) :
    Cases .impure → Bool
  | .mk _ _ discr alts => casesScalar vars discr alts.toList &&
      altsTypedCases kinds joinVars vars alts
  termination_by structural cs => cs
/-- `typedCases` of the alternatives in an array. -/
def altsTypedCases (kinds : Name → Option (Option Bool))
    (joinVars : FVarId → List (FVarId × Expr)) (vars : List (FVarId × Expr)) :
    Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListTypedCases kinds joinVars vars alts
  termination_by structural alts => alts
/-- `typedCases` of the alternatives in a list. -/
def altListTypedCases (kinds : Name → Option (Option Bool))
    (joinVars : FVarId → List (FVarId × Expr)) (vars : List (FVarId × Expr)) :
    List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altTypedCases kinds joinVars vars a && altListTypedCases kinds joinVars vars alts
  termination_by structural alts => alts
/-- `typedCases` of the code of an alternative. -/
def altTypedCases (kinds : Name → Option (Option Bool))
    (joinVars : FVarId → List (FVarId × Expr)) (vars : List (FVarId × Expr)) :
    Alt .impure → Bool
  | .alt _ _ k _ => typedCases kinds joinVars vars k
  | .ctorAlt _ k _ => typedCases kinds joinVars vars k
  | .default k => typedCases kinds joinVars vars k
  termination_by structural a => a
end

mutual
/-- `typedCasesWith other kinds joinVars vars code`: `typedCases`, where each `cases` passes
`casesScalar` at the typed variables before it or `other` at its scrutinee and alternatives. -/
def typedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : Code .impure → Bool
  | .let d k => typedCasesWith other kinds joinVars (letVars kinds vars d) k
  | .fun _ _ _ => true
  | .jp d k => funTypedCasesWith other kinds joinVars d &&
      typedCasesWith other kinds joinVars vars k
  | .jmp _ _ => true
  | .cases cs => casesTypedCasesWith other kinds joinVars vars cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .uset _ _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .sset _ _ _ _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .setTag _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .inc _ _ _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .dec _ _ _ _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .del _ k _ => typedCasesWith other kinds joinVars vars k
  termination_by structural c => c
/-- `typedCasesWith` of the code of a join point, from its parameters and `joinVars` at it. -/
def funTypedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr)) :
    FunDecl .impure → Bool
  | .mk k _ params _ body =>
      typedCasesWith other kinds joinVars (bodyVars params.toList (joinVars k)) body
  termination_by structural d => d
/-- `typedCasesWith` at a `cases`: `casesScalar` or `other`, and `typedCasesWith` of every
alternative. -/
def casesTypedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : Cases .impure → Bool
  | .mk _ _ discr alts => (casesScalar vars discr alts.toList || other discr alts.toList) &&
      altsTypedCasesWith other kinds joinVars vars alts
  termination_by structural cs => cs
/-- `typedCasesWith` of the alternatives in an array. -/
def altsTypedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListTypedCasesWith other kinds joinVars vars alts
  termination_by structural alts => alts
/-- `typedCasesWith` of the alternatives in a list. -/
def altListTypedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altTypedCasesWith other kinds joinVars vars a &&
      altListTypedCasesWith other kinds joinVars vars alts
  termination_by structural alts => alts
/-- `typedCasesWith` of the code of an alternative. -/
def altTypedCasesWith (other : FVarId → List (Alt .impure) → Bool)
    (kinds : Name → Option (Option Bool)) (joinVars : FVarId → List (FVarId × Expr))
    (vars : List (FVarId × Expr)) : Alt .impure → Bool
  | .alt _ _ k _ => typedCasesWith other kinds joinVars vars k
  | .ctorAlt _ k _ => typedCasesWith other kinds joinVars vars k
  | .default k => typedCasesWith other kinds joinVars vars k
  termination_by structural a => a
end

section With
variable (other : FVarId → List (Alt .impure) → Bool) {kinds : Name → Option (Option Bool)}
  {joinVars : FVarId → List (FVarId × Expr)}

mutual
/-- `typedCases` gives `typedCasesWith` at every `other`: `casesScalar` gives the disjunction. -/
theorem typedCases_with :
    ∀ (code : Code .impure) {vars : List (FVarId × Expr)},
      typedCases kinds joinVars vars code = true →
        typedCasesWith other kinds joinVars vars code = true
  | .let _ k, _, h | .oset _ _ _ k _, _, h | .uset _ _ _ k _, _, h | .sset _ _ _ _ _ k _, _, h
    | .setTag _ _ k _, _, h | .inc _ _ _ _ k _, _, h | .dec _ _ _ _ _ k _, _, h
    | .del _ k _, _, h => by
      simp only [typedCases] at h
      simp only [typedCasesWith]
      exact typedCases_with k h
  | .fun .., _, _ | .jmp .., _, _ | .return _, _, _ | .unreach _, _, _ => by
      simp only [typedCasesWith]
  | .jp d k, _, h => by
      simp only [typedCases, Bool.and_eq_true] at h
      simp only [typedCasesWith, Bool.and_eq_true]
      exact ⟨funTypedCases_with d h.1, typedCases_with k h.2⟩
  | .cases cs, _, h => by
      simp only [typedCases] at h
      simp only [typedCasesWith]
      exact casesTypedCases_with cs h
  termination_by structural code => code
/-- `typedCases_with` of a join point. -/
theorem funTypedCases_with :
    ∀ (decl : FunDecl .impure), funTypedCases kinds joinVars decl = true →
      funTypedCasesWith other kinds joinVars decl = true
  | .mk _ _ _ _ body, h => by
      simp only [funTypedCases] at h
      simp only [funTypedCasesWith]
      exact typedCases_with body h
  termination_by structural decl => decl
/-- `typedCases_with` at a `cases`. -/
theorem casesTypedCases_with :
    ∀ (cs : Cases .impure) {vars : List (FVarId × Expr)},
      casesTypedCases kinds joinVars vars cs = true →
        casesTypedCasesWith other kinds joinVars vars cs = true
  | .mk _ _ _ ⟨alts⟩, _, h => by
      simp only [casesTypedCases, altsTypedCases, Bool.and_eq_true] at h
      simp only [casesTypedCasesWith, altsTypedCasesWith, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨Or.inl h.1, altListTypedCases_with alts h.2⟩
  termination_by structural cs => cs
/-- `typedCases_with` of the alternatives in a list. -/
theorem altListTypedCases_with :
    ∀ (alts : List (Alt .impure)) {vars : List (FVarId × Expr)},
      altListTypedCases kinds joinVars vars alts = true →
        altListTypedCasesWith other kinds joinVars vars alts = true
  | [], _, _ => by simp only [altListTypedCasesWith]
  | a :: alts, _, h => by
      simp only [altListTypedCases, Bool.and_eq_true] at h
      simp only [altListTypedCasesWith, Bool.and_eq_true]
      exact ⟨altTypedCases_with a h.1, altListTypedCases_with alts h.2⟩
  termination_by structural alts => alts
/-- `typedCases_with` of the code of an alternative. -/
theorem altTypedCases_with :
    ∀ (alt : Alt .impure) {vars : List (FVarId × Expr)},
      altTypedCases kinds joinVars vars alt = true →
        altTypedCasesWith other kinds joinVars vars alt = true
  | .alt _ _ k _, _, h | .ctorAlt _ k _, _, h | .default k, _, h => by
      simp only [altTypedCases] at h
      simp only [altTypedCasesWith]
      exact typedCases_with k h
  termination_by structural alt => alt
end

end With


section Typed
variable {primitives : Primitives} {decls : List (Decl .impure)}
  {kinds : Name → Option (Option Bool)} {returns : Option (Option Bool)}
  {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
  {R : Source.CallRel (ghostRC (model primitives))}
  (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
  (hfields : primitives.KeepsFields)
  (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
  (hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value) (s s' : Runtime.State)
    (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs → FieldsObjects s →
    ValueFits kind v)
  (hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
    FieldsObjects s → FieldsObjects s')
include hkeeps hprims hfields hlocals hkinds hheap
-- the recursive calls of the mutual block below take these variables as fixed parameters
set_option linter.unusedSectionVars false

section With
variable {fit : Runtime.State → Alt .impure → Runtime.Value → Prop}
  {other : FVarId → List (Alt .impure) → Bool}
  (hscalar : ∀ state alt value, AltValue state alt value → fit state alt value)
  (hother : ∀ state discr alts, other discr alts = true → ∀ alt ∈ alts, ∀ value tag,
    state.read discr = some value → value.caseTag? state = some tag →
      selectAlt? tag alts = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → fit state alt value)
include hscalar hother

mutual
/-- `CasesFit` at a condition `fit` of every code that `checkedCalls` and `typedCasesWith other`
accept from typed variables `vars` (`VarsTyped`) in a state of `FieldsObjects`, when `fit` holds
where `AltValue` holds (`hscalar`) and at every alternative of a `cases` that `other` accepts
(`hother`), at jump facts and under primitives and calls as in `CasesFit.ofTyped`: the walk of
`CasesFit.ofTyped`, where a `cases` that `casesScalar` accepts fits by `AltValue.ofCasesScalar` and
the others by `hother`. For every program and every such code. -/
theorem CasesFit.ofTypedWith :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      checkedCalls joinParams joinVars decls kinds returns vars code = true →
      typedCasesWith other kinds joinVars vars code = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code
  | .let d k, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      intro state' value hv
      have hargs := callChecked_args (R := R) h hcheck.1.1
      have hf' := evalLet_fieldsObjects hfields (fun f args heq values s' v hev hcall =>
          hheap f values _ s' v hcall (hargs f args heq values hev))
        (fun values hev => objectArgs_values h hcheck.1.2
          (Source.evalArgs_withCall (rt := Source.withCall (ghostRC (model primitives)) R)
            (c := (ghostRC (model primitives)).call) hev)) hv hf
      exact CasesFit.ofTypedWith k hj hcheck.2 htc _
        ((h.ofLocals (evalLet_locals hkeeps hlocals hv)).letVars
          (evalLet_fits hprims hkinds hargs · hf hv)) (hf'.ofHeap rfl)
  | .fun .., _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [typedCasesWith, Bool.and_eq_true] at htc
      simp only [CasesFit]
      refine CasesFit.ofTypedWith k ?_ hcheck.2 htc.2 state h hf
      intro j args state' vars' h' hf' hargs hcover
      split
      · next heq =>
          obtain rfl : j = d.fvarId := eq_of_beq heq
          intro values hev
          exact FunCasesFit.ofTypedWith d hj hcheck.1 htc.1 values state' fun bound hbind =>
            have hjump := jump_typed (args := ⟨args⟩) h' hf'
              (by simp only [checkedCalls, Bool.and_eq_true]; exact ⟨hargs, hcover⟩)
              ⟨rfl, hcheck.1⟩ hev hbind
            ⟨hjump.1, hjump.2.1⟩
      · exact hj j args state' vars' h' hf' hargs hcover
  | .jmp j args, _, vars, hj, hcheck, _, state, h, hf => by
      simp only [checkedCalls, Bool.and_eq_true] at hcheck
      simp only [CasesFit]
      exact hj j args.toList state vars h hf hcheck.1 hcheck.2
  | .cases cs, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      exact CasesCasesFit.ofTypedWith cs hj hcheck htc state h hf
  | .return _, _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, _, hj, hcheck, htc, _, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofTypedWith k hj hcheck htc _
        (h.ofLocals (ObjectSet.locals hset)) (hf.objectSet hset)
  | .uset _ _ _ k _, _, _, hj, hcheck, htc, _, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofTypedWith k hj hcheck htc _
        (h.ofLocals (USizeSet.locals hset)) (hf.usizeSet hset)
  | .sset _ _ _ _ _ k _, _, _, hj, hcheck, htc, _, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofTypedWith k hj hcheck htc _
        (h.ofLocals (ScalarSet.locals hset)) (hf.scalarSet hset)
  | .setTag _ _ k _, _, _, hj, hcheck, htc, _, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      exact fun _ _ _ hset => CasesFit.ofTypedWith k hj hcheck htc _
        (h.ofLocals (SetTag.locals hset)) (hf.setTag hset)
  | .inc _ _ _ _ k _, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      intro _ state' _ hinc
      have hstate : state' = state := hinc
      subst hstate
      exact CasesFit.ofTypedWith k hj hcheck htc _ h hf
  | .dec _ _ _ _ _ k _, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      intro _ state' _ hdec
      have hstate : state' = state := hdec
      subst hstate
      exact CasesFit.ofTypedWith k hj hcheck htc _ h hf
  | .del _ k _, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [checkedCalls] at hcheck
      simp only [typedCasesWith] at htc
      simp only [CasesFit]
      intro _ state' _ hdel
      have hstate : state' = state := hdel
      subst hstate
      exact CasesFit.ofTypedWith k hj hcheck htc _ h hf
  termination_by structural code => code
/-- `CasesFit.ofTypedWith` of the code of a join point that `funCheckedCalls` and
`funTypedCasesWith` accept, from every binding of its parameters to a state where the variables
`bodyVars` of its parameters and of `joinVars` at it are typed and every object field of the heap is
an object. -/
theorem FunCasesFit.ofTypedWith :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      funCheckedCalls joinParams joinVars decls kinds returns decl = true →
      funTypedCasesWith other kinds joinVars decl = true → ∀ values state,
      (∀ bound, CertiLean.bindParams (Source.withCall (ghostRC (model primitives)) R)
          decl.params.toList values state = some bound →
        VarsTyped (bodyVars decl.params.toList (joinVars decl.fvarId)) bound ∧
          FieldsObjects bound) →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps values state decl
  | .mk _ _ _ _ b, _, hj, hcheck, htc, _, _, hbound => by
      simp only [funCheckedCalls, Bool.and_eq_true] at hcheck
      simp only [funTypedCasesWith] at htc
      simp only [FunCasesFit]
      intro bound hbind
      obtain ⟨h, hf⟩ := hbound bound hbind
      exact CasesFit.ofTypedWith b hj hcheck.2 htc bound h hf
  termination_by structural decl => decl
/-- `CasesFit.ofTypedWith` at a `cases`. -/
theorem CasesCasesFit.ofTypedWith :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      casesCheckedCalls joinParams joinVars decls kinds returns vars cs = true →
      casesTypedCasesWith other kinds joinVars vars cs = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state cs
  | .mk _ _ _ ⟨alts⟩, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [casesCheckedCalls, altsCheckedCalls] at hcheck
      simp only [casesTypedCasesWith, altsTypedCasesWith, Bool.and_eq_true, Bool.or_eq_true] at htc
      simp only [CasesCasesFit, AltsCasesFit]
      refine ⟨fun alt hmem value tag hread htag hselect hcidx => ?_,
        AltListCasesFit.ofTypedWith alts hj hcheck htc.2 state h hf⟩
      rcases htc.1 with hscalar' | hother'
      · exact hscalar _ _ _
          (AltValue.ofCasesScalar h hscalar' alt hmem value tag hread
            (Value.caseTag?_of_readTag? htag) hselect hcidx)
      · exact hother _ _ _ hother' alt hmem value tag hread (Value.caseTag?_of_readTag? htag)
          hselect hcidx
  termination_by structural cs => cs
/-- `CasesFit.ofTypedWith` of the alternatives in a list. -/
theorem AltListCasesFit.ofTypedWith :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      altListCheckedCalls joinParams joinVars decls kinds returns vars alts = true →
      altListTypedCasesWith other kinds joinVars vars alts = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alts
  | [], _, _, _, _, _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [altListCheckedCalls, Bool.and_eq_true] at hcheck
      simp only [altListTypedCasesWith, Bool.and_eq_true] at htc
      simp only [AltListCasesFit]
      exact ⟨AltCasesFit.ofTypedWith a hj hcheck.1 htc.1 state h hf,
        AltListCasesFit.ofTypedWith alts hj hcheck.2 htc.2 state h hf⟩
  termination_by structural alts => alts
/-- `CasesFit.ofTypedWith` of the code of an alternative. -/
theorem AltCasesFit.ofTypedWith :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      altCheckedCalls joinParams joinVars decls kinds returns vars alt = true →
      altTypedCasesWith other kinds joinVars vars alt = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alt
  | .alt _ _ k _, _, _, hj, hcheck, htc, state, h, hf
    | .ctorAlt _ k _, _, _, hj, hcheck, htc, state, h, hf
    | .default k, _, _, hj, hcheck, htc, state, h, hf => by
      simp only [altCheckedCalls] at hcheck
      simp only [altTypedCasesWith] at htc
      simp only [AltCasesFit]
      exact CasesFit.ofTypedWith k hj hcheck htc state h hf
  termination_by structural alt => alt
end

end With

/-- `CasesFit` at `AltValue` of every code that `checkedCalls` and `typedCases` accept from typed
variables `vars` (`VarsTyped`) in a state of `FieldsObjects`, at jump facts `jumps` that hold at
every jump that `checkedCalls` accepts from typed variables in a state of `FieldsObjects`, under
primitives that keep the locals, the kinds and `FieldsObjects` and calls `R` that keep the locals,
keep `FieldsObjects` at values with `ArgsFit` and return there values of the kinds `kinds`: every
`let` keeps both (`evalLet_fieldsObjects` at the stored arguments that `objectArgs` accepts,
`evalLet_fits`), every heap operation keeps `FieldsObjects` and the locals, so the typed variables
hold at every `cases`, which gives its fit (`AltValue.ofCasesScalar`), at every jump, and in the
code of a join point after its parameters are bound at a checked jump (`jump_typed`). For every
program and every such code. -/
theorem CasesFit.ofTyped :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      checkedCalls joinParams joinVars decls kinds returns vars code = true →
      typedCases kinds joinVars vars code = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state code := by
  intro code _ _ hj hcheck htc
  exact CasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap (fun _ _ _ h => h)
    (other := fun _ _ => false) (fun _ _ _ h => absurd h Bool.false_ne_true) code hj hcheck
    (typedCases_with _ code htc)

/-- `CasesFit.ofTyped` of the code of a join point that `funCheckedCalls` and `funTypedCases`
accept, from every binding of its parameters to a state where the variables `bodyVars` of its
parameters and of `joinVars` at it are typed and every object field of the heap is an object. -/
theorem FunCasesFit.ofTyped :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      funCheckedCalls joinParams joinVars decls kinds returns decl = true →
      funTypedCases kinds joinVars decl = true → ∀ values state,
      (∀ bound, CertiLean.bindParams (Source.withCall (ghostRC (model primitives)) R)
          decl.params.toList values state = some bound →
        VarsTyped (bodyVars decl.params.toList (joinVars decl.fvarId)) bound ∧
          FieldsObjects bound) →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps values state
        decl := by
  intro decl _ hj hcheck htc
  exact FunCasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap (fun _ _ _ h => h)
    (other := fun _ _ => false) (fun _ _ _ h => absurd h Bool.false_ne_true) decl hj hcheck
    (funTypedCases_with _ decl htc)

/-- `CasesFit.ofTyped` at a `cases`. -/
theorem CasesCasesFit.ofTyped :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      casesCheckedCalls joinParams joinVars decls kinds returns vars cs = true →
      casesTypedCases kinds joinVars vars cs = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state cs := by
  intro cs _ _ hj hcheck htc
  exact CasesCasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap (fun _ _ _ h => h)
    (other := fun _ _ => false) (fun _ _ _ h => absurd h Bool.false_ne_true) cs hj hcheck
    (casesTypedCases_with _ cs htc)

/-- `CasesFit.ofTyped` of the alternatives in a list. -/
theorem AltListCasesFit.ofTyped :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      altListCheckedCalls joinParams joinVars decls kinds returns vars alts = true →
      altListTypedCases kinds joinVars vars alts = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state
        alts := by
  intro alts _ _ hj hcheck htc
  exact AltListCasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap (fun _ _ _ h => h)
    (other := fun _ _ => false) (fun _ _ _ h => absurd h Bool.false_ne_true) alts hj hcheck
    (altListTypedCases_with _ alts htc)

/-- `CasesFit.ofTyped` of the code of an alternative. -/
theorem AltCasesFit.ofTyped :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
      {vars : List (FVarId × Expr)},
      (∀ j args state vars, VarsTyped vars state → FieldsObjects state →
        argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
        jumps j args state) →
      altCheckedCalls joinParams joinVars decls kinds returns vars alt = true →
      altTypedCases kinds joinVars vars alt = true → ∀ state, VarsTyped vars state →
      FieldsObjects state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state alt := by
  intro alt _ _ hj hcheck htc
  exact AltCasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap (fun _ _ _ h => h)
    (other := fun _ _ => false) (fun _ _ _ h => absurd h Bool.false_ne_true) alt hj hcheck
    (altTypedCases_with _ alt htc)


/-- **The fit of `cases` from the layouts and the types at once, at any `let` condition.**
`CasesFit.ofMixed` at every code that `layoutCheckedLets` accepts at the condition true and a
condition `l` of the `let`s, whose `let`s satisfy `P` (`LetsHold P`), when the write of each such
`let` keeps `LayoutsHold` from the states before and after its value (`hwrite`; at the typed
results of calls by `LayoutsHold.writeCallResult`): the layouts hold at every `cases`
(`CasesFit.ofLayoutsLets`), each `cases` fits where they hold (`CasesFit.ofTypedWith`, by
`AltValue.ofCasesScalar` or `AltValue.ofCasesLayout`), and `CasesFit.and` joins the two. For every
program and every such code. -/
theorem CasesFit.ofMixedLets {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    {l : LetDecl .impure → Bool} {P : LetDecl .impure → Prop}
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
      P d → EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      LayoutsHold layouts types s → LayoutsHold layouts types s' →
      LayoutsHold layouts types (s'.write d.fvarId v))
    (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {vars : List (FVarId × Expr)}
    (hj : ∀ j args state vars, VarsTyped vars state → FieldsObjects state →
      argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
      LayoutsHold layouts types state → jumps j args state)
    (hcheck : checkedCalls joinParams joinVars decls kinds returns vars code = true)
    (htc : typedCasesWith (casesLayout layouts types) kinds joinVars vars code = true)
    (hlayout : layoutCheckedLets (fun _ _ => true) l types code = true) (hlets : LetsHold P code)
    (state : Runtime.State) (h : VarsTyped vars state) (hf : FieldsObjects state)
    (hheld : LayoutsHold layouts types state) :
    CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state code := by
  refine CasesFit.and (rt := Source.withCall (ghostRC (model primitives)) R) (fit := AltValue)
    (fit₁ := fun state _ _ => LayoutsHold layouts types state)
    (fit₂ := fun state alt value => LayoutsHold layouts types state → AltValue state alt value)
    (fun _ _ _ h₁ h₂ => h₂ h₁) code (jumps := jumps) (state := state)
    (jumps₁ := fun _ _ state => LayoutsHold layouts types state)
    (jumps₂ := fun j args state => ∃ vars, VarsTyped vars state ∧ FieldsObjects state ∧
      argsKind vars (joinParams j) args = true ∧ varsCover vars (joinVars j) = true) ?_ ?_ ?_
  · intro j args state hheld ⟨vars, h, hf, hargs, hcover⟩
    exact hj j args state vars h hf hargs hcover hheld
  · exact CasesFit.ofLayoutsLets hlayouts hkeeps hlocals hcallKept
      (fun _ _ _ hheld _ _ _ _ _ _ _ _ _ => hheld) hwrite code (fun _ _ _ hheld => hheld) hlayout
      hlets state hheld
  · refine CasesFit.ofTypedWith hkeeps hprims hfields hlocals hkinds hheap ?_ ?_ code ?_ hcheck htc
      state h hf
    · intro _ _ _ h _
      exact h
    · intro _ _ _ hc alt hmem value tag hread htag hselect hcidx hheld
      exact AltValue.ofCasesLayout hheld hc alt hmem value tag hread htag hselect hcidx
    · intro _ _ _ vars h hf hargs hcover
      exact ⟨vars, h, hf, hargs, hcover⟩

/-- **The fit of `cases` from the layouts and the types at once.** `CasesFit` at `AltValue` of every
code whose `cases` each pass `casesScalar` at the typed variables before it or `casesLayout` at
`layouts` and `types` (`typedCasesWith`), that `checkedCalls` accepts, and that binds no variable
of `types` and has no `setTag` (`layoutCheckedWith` at the condition true), from a state of
`VarsTyped`, `FieldsObjects` and `LayoutsHold`, at jump facts `jumps` that hold where both walks
hold, under primitives and calls as in `CasesFit.ofTyped` that also keep the layouts: the layouts
hold at every `cases` (`CasesFit.ofLayoutsWith`), each `cases` fits where they hold
(`CasesFit.ofTypedWith`, by `AltValue.ofCasesScalar` or `AltValue.ofCasesLayout`), and
`CasesFit.and` joins the two (`CasesFit.ofMixedLets` at the condition `untyped` of the `let`s).
For every program and every such code. -/
theorem CasesFit.ofMixed {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    {vars : List (FVarId × Expr)}
    (hj : ∀ j args state vars, VarsTyped vars state → FieldsObjects state →
      argsKind vars (joinParams j) args = true → varsCover vars (joinVars j) = true →
      LayoutsHold layouts types state → jumps j args state)
    (hcheck : checkedCalls joinParams joinVars decls kinds returns vars code = true)
    (htc : typedCasesWith (casesLayout layouts types) kinds joinVars vars code = true)
    (hlayout : layoutCheckedWith (fun _ _ => true) types code = true) (state : Runtime.State)
    (h : VarsTyped vars state) (hf : FieldsObjects state)
    (hheld : LayoutsHold layouts types state) :
    CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state code :=
  CasesFit.ofMixedLets hkeeps hprims hfields hlocals hkinds hheap hlayouts hcallKept
    (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) code hj hcheck htc
    (layoutCheckedWith_lets code hlayout) (LetsHold.of_forall (fun _ => trivial) code) state h hf
    hheld

end Typed

/-- **The typed ownership contract with the `cases` fit from the typed variables.**
`OwningCall.closedTyped` at the call condition `FieldsObjects` of the caller state, `CtorsAt` of
the values at the constructors `ctors` assumes and `ArgsFit` of the values, as
`OwningCall.closedFields`, with no premise on the `cases` of the body runs: for every program whose
bodies `checkedCalls` and `typedCases` accept at the same join tables, the body run of a call at
values with `ArgsFit` from a state of `FieldsObjects` is one under calls at such values and states
(`exec_fieldsRestrict`), and every `cases` of it fits its value (`CasesFit.ofTyped`, at the kinds
and `FieldsObjects` that `closedCall_typed` gives of the closed calls, in `bodies_fieldsAt`). For
every program. `OwningCall.closedFieldsAt` at the condition `ArgsFit` and `FieldsObjects`. -/
theorem OwningCall.closedFieldsTyped {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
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
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCases (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        joinVars (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P.decls function values) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P.decls function values →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  have hcalls' : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true :=
    fun d hd body hval =>
      have ⟨joinParams, joinVars, h, _⟩ := hchecked d hd body hval
      ⟨joinParams, joinVars, h⟩
  OwningCall.closedFieldsAt
    (inv := fun function values state =>
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P.decls function values)
    (cond := fun f vs s => ArgsFit P.decls f vs ∧ FieldsObjects s) (jumps := fun _ _ _ => True)
    hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps
    hprims hfields hcall hpre hcalls' (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2, h.1⟩)
    (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1⟩)
    (fun _ hsub d hd body hval _ hargs state _ hcond hbind =>
      have ⟨_, _, hc, htc⟩ := hchecked d hd body hval
      CasesFit.ofTyped hkeeps hprims hfields
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs =>
          (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf
            hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs =>
          (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf
            hs).1)
        body (fun _ _ _ _ _ _ _ _ => trivial) hc htc _ (hargs.vars (hnames d hd) hbind)
        ((hcond.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind))
    (fun _ hsub d hd body hval _ state _ _ _ hcond hbind hexec =>
      have ⟨_, _, hc, _⟩ := hchecked d hd body hval
      exec_fieldsRestrict hkeeps hprims hfields
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs =>
          (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf
            hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs =>
          (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf
            hs).1)
        hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
        ((hcond.1 d hd rfl).vars (hnames d hd) hbind)
        ((hcond.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind) hc)
    function values hpre₀ htyped

/-- **The body premises from the types and the layouts at once, at any `let` condition.**
`mixedRuns` at bodies that `layoutCheckedLets` accepts at the condition true and a condition `l`
of the `let`s, when the write of each `let` that passes `l` and `CallsLayoutTyped` keeps
`LayoutsHold` from the states before and after its value under the calls of `R` (`hwrite`): every
`cases` of a body fits its value (`CasesFit.ofMixedLets`), and every run of a body is one under the
calls of `R` at values with `ArgsFit` and their layouts from a state of `FieldsObjects`
(`exec_fieldsRestrict`, then `exec_layoutsRestrictLets`); the closed calls keep the layouts
(`closedCall_layoutsKeptLets`). For every program. -/
theorem mixedRunsLets {primitives : Primitives} {decls : List (Decl .impure)}
    {kinds : Name → Option (Option Bool)} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {l : LetDecl .impure → Bool}
    (hnames : ∀ d ∈ decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields) (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind, kinds f = some kind → ValueFits kind v)
    (hchecked : ∀ d ∈ decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars decls kinds (kinds d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types) kinds joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) l types body = true ∧
      LetsHold (CallsLayoutTyped types decls) body)
    (R : Source.CallRel (ghostRC (model primitives)))
    (hsub : ∀ function values state state' result, R function values state state' result →
      Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result)
    (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
      CallsLayoutTyped types decls d →
      EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      LayoutsHold layouts types s → LayoutsHold layouts types s' →
      LayoutsHold layouts types (s'.write d.fvarId v)) :
    (∀ d ∈ decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, (ArgsFit decls d.name values ∧ FieldsObjects state) ∧
        CallLayouts layouts types decls d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue (fun _ _ _ => True)
        bound body) ∧
    ∀ d ∈ decls, ∀ body, d.value = .code body → ∀ values state bound result final,
      (ArgsFit decls d.name values ∧ FieldsObjects state) ∧
        CallLayouts layouts types decls d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
        (.returned result final) →
      Exec (Source.withCall (ghostRC (model primitives)) fun f vs s s' v =>
          R f vs s s' v ∧ (ArgsFit decls f vs ∧ FieldsObjects s) ∧
            CallLayouts layouts types decls f vs s) .empty bound body
        (.returned result final) :=
  have hcalls' : ∀ d ∈ decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars decls kinds (kinds d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true :=
    fun d hd body hval =>
      have ⟨joinParams, joinVars, h, _⟩ := hchecked d hd body hval
      ⟨joinParams, joinVars, h⟩
  have hlayout : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutCheckedLets (fun _ _ => true) l types body = true := fun d hd body hval =>
    have ⟨_, _, _, _, h, _⟩ := hchecked d hd body hval
    h
  have hkinds : ∀ f kind, kinds f = some kind → ∀ (vs : List Runtime.Value)
      (s s' : Runtime.State) (v : Runtime.Value), R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → ValueFits kind v := fun _ kind hkind _ _ _ _ h hf hs =>
    (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf hs).2 kind
      hkind
  have hheap : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ArgsFit decls f vs →
      FieldsObjects s → FieldsObjects s' := fun _ _ _ _ _ h hf hs =>
    (closedCall_typed hkeeps hprims hfields hnames hcall hcalls' (hsub _ _ _ _ _ h) hf hs).1
  ⟨fun d hd body hval _ hargs state _ hcond hbind =>
    have ⟨_, _, hc, htc, hlay, hlets⟩ := hchecked d hd body hval
    CasesFit.ofMixedLets hkeeps hprims hfields
      (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)) hkinds hheap hlayouts
      (fun _ _ _ _ _ h =>
        closedCall_layoutsKeptLets hlayouts hcallKept hlayout (hsub _ _ _ _ _ h))
      hwrite body (fun _ _ _ _ _ _ _ _ _ => trivial) hc htc hlay hlets _
      (hargs.vars (hnames d hd) hbind)
      ((hcond.1.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind)
      (LayoutsHold.ofArgsLayouts (hnames d hd) (hcond.2 d hd rfl) hbind),
  fun d hd body hval _ state _ _ _ hcond hbind hexec =>
    have ⟨_, _, hc, _, hlay, hlets⟩ := hchecked d hd body hval
    Source.exec_mono (fun _ _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
      (exec_layoutsRestrictLets
        (R := fun f vs s s' v => R f vs s s' v ∧ ArgsFit decls f vs ∧ FieldsObjects s)
        hlayouts hkeeps (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h.1))
        (fun _ _ _ _ _ h => closedCall_layoutsKeptLets hlayouts hcallKept hlayout
          (hsub _ _ _ _ _ h.1))
        (fun d _ _ _ hl hcalls hv => hwrite d hl hcalls
          (Source.evalLet_mono (c := R) (fun _ _ _ _ _ h => h.1)
            (rt := Source.withCall (ghostRC (model primitives)) fun f vs s s' v =>
              R f vs s s' v ∧ ArgsFit decls f vs ∧ FieldsObjects s) hv))
        (exec_fieldsRestrict hkeeps hprims hfields
          (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)) hkinds hheap hexec
          (fun _ _ h => by simp [JoinEnv.empty] at h)
          ((hcond.1.1 d hd rfl).vars (hnames d hd) hbind)
          ((hcond.1.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind)
          hc)
        (fun _ _ h => by simp [JoinEnv.empty] at h) hlay hlets
        (LayoutsHold.ofArgsLayouts (hnames d hd) (hcond.2 d hd rfl) hbind))⟩

/-- **The body premises from the types and the layouts at once.** For every program whose bodies
`checkedCalls` and `typedCasesWith` at `casesLayout layouts types` accept at the same join tables,
that bind no variable of `types` and have no `setTag` (`layoutCheckedWith` at the condition true)
and whose calls pass `CallsLayoutTyped`, under primitives that keep the locals, the kinds,
`FieldsObjects` and the layouts, whose calls at values that fit the parameters keep
`FieldsObjects` and return values of their kinds and whose calls keep the layouts, and for calls
`R` closed over the program: every `cases` of a body fits its value after a binding at values with
`ArgsFit` and their layouts from a state of `FieldsObjects` (`CasesFit.ofMixed` from
`LayoutsHold.ofArgsLayouts`), and every run of a body at such values is one under the calls of `R`
at such values and states (`exec_fieldsRestrict`, then `exec_layoutsRestrictWith`). The closed calls
keep the locals (`closedCall_keepsLocals`), the kinds and `FieldsObjects` (`closedCall_typed`) and
the layouts (`closedCall_layoutsKeptWith`). `mixedRunsLets` at the condition `untyped` of the
`let`s. For every program. -/
theorem mixedRuns {primitives : Primitives} {decls : List (Decl .impure)}
    {kinds : Name → Option (Option Bool)} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)}
    (hnames : ∀ d ∈ decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hkeeps : primitives.KeepsLocals) (hprims : primitives.FitsKinds)
    (hfields : primitives.KeepsFields) (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind, kinds f = some kind → ValueFits kind v)
    (hchecked : ∀ d ∈ decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars decls kinds (kinds d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types) kinds joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true ∧
      LetsHold (CallsLayoutTyped types decls) body)
    (R : Source.CallRel (ghostRC (model primitives)))
    (hsub : ∀ function values state state' result, R function values state state' result →
      Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result) :
    (∀ d ∈ decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound, (ArgsFit decls d.name values ∧ FieldsObjects state) ∧
        CallLayouts layouts types decls d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue (fun _ _ _ => True)
        bound body) ∧
    ∀ d ∈ decls, ∀ body, d.value = .code body → ∀ values state bound result final,
      (ArgsFit decls d.name values ∧ FieldsObjects state) ∧
        CallLayouts layouts types decls d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound →
      Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
        (.returned result final) →
      Exec (Source.withCall (ghostRC (model primitives)) fun f vs s s' v =>
          R f vs s s' v ∧ (ArgsFit decls f vs ∧ FieldsObjects s) ∧
            CallLayouts layouts types decls f vs s) .empty bound body
        (.returned result final) :=
  mixedRunsLets hnames hkeeps hprims hfields hlayouts hcallKept hcall
    (fun d hd body hval =>
      have ⟨joinParams, joinVars, hc, htc, hlay, hlets⟩ := hchecked d hd body hval
      ⟨joinParams, joinVars, hc, htc, layoutCheckedWith_lets body hlay, hlets⟩)
    R hsub (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten)

/-- **The typed ownership contract with the `cases` fit from the types and the layouts at once,
at any `let` condition.** `OwningCall.closedFieldsMixed` at bodies that `layoutCheckedLets` accepts
at the condition true and a condition `l` of the `let`s, when under every relation `R` of closed
calls of the program the write of each `let` that passes `l` and `CallsLayoutTyped` keeps
`LayoutsHold` from the states before and after its value (`hwrite`; at the typed results of calls
by `LayoutsHold.writeCallResult` and `closedCall_resultLayouts`): `mixedRunsLets` gives the body
premises. For every program. -/
theorem OwningCall.closedFieldsMixedLets {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {scalar tagged : Name → Bool} {l : LetDecl .impure → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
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
    (hfields : primitives.KeepsFields) (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) l types body = true ∧
      LetsHold (CallsLayoutTyped types P.decls) body)
    (hwrite : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
        CallsLayoutTyped types P.decls d →
        EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
        LayoutsHold layouts types s → LayoutsHold layouts types s' →
        LayoutsHold layouts types (s'.write d.fvarId v))
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P.decls function values ∧
              CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P.decls function values ∧
          CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  OwningCall.closedFieldsAt
    (cond := fun f vs s => (ArgsFit P.decls f vs ∧ FieldsObjects s) ∧
      CallLayouts layouts types P.decls f vs s) (jumps := fun _ _ _ => True)
    hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps
    hprims hfields hcall hpre
    (fun d hd body hval => (hchecked d hd body hval).imp fun _ => Exists.imp fun _ h => h.1)
    (fun _ _ _ h => ⟨h.1, h.2.1, ⟨h.2.2.1, h.1⟩, h.2.2.2⟩)
    (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1.1, h₃.2⟩)
    (fun R hsub => (mixedRunsLets hnames hkeeps hprims hfields hlayouts hcallKept hcall hchecked R
      hsub (hwrite R hsub)).1)
    (fun R hsub => (mixedRunsLets hnames hkeeps hprims hfields hlayouts hcallKept hcall hchecked R
      hsub (hwrite R hsub)).2)
    function values hpre₀ htyped

/-- **The typed ownership contract with the `cases` fit from the types and the layouts at once.**
`OwningCall.closedTyped` at the call condition `FieldsObjects` of the caller state, `CtorsAt` of
the values at the constructors `ctors` assumes, `ArgsFit` of the values and `CallLayouts` of the
values at `layouts` and `types`, with no premise on the `cases` of the body runs: for every program
whose bodies `checkedCalls` and `typedCasesWith` at `casesLayout layouts types` accept at the same
join tables, that bind no variable of `types` and have no `setTag` (`layoutCheckedWith` at the
condition true) and whose calls pass `CallsLayoutTyped`, under primitives that keep the layouts and
whose calls keep them, the body run of a call at values with `ArgsFit` and their layouts from a
state of `FieldsObjects` is one under calls at such values and states (`exec_fieldsRestrict`, then
`exec_layoutsRestrictWith`), and every `cases` of it fits its value (`CasesFit.ofMixed`), both by
`mixedRuns`. For every program. `OwningCall.closedFieldsAt` at the condition `ArgsFit`,
`FieldsObjects` and `CallLayouts`; `OwningCall.closedFieldsMixedLets` at the condition `untyped`
of the `let`s. -/
theorem OwningCall.closedFieldsMixed {pre : Name → List Runtime.Value → Prop}
    {primitives primitives' : Primitives} {P : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hcheck : Ownership.check P W ctors ctors = true) (hnodup : P.names.Nodup)
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P, witness := W, entries := [] }) scalar tagged lets calls
        false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body = true)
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
    (hfields : primitives.KeepsFields) (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → ArgsFit P.decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds { program := P, witness := W, entries := [] } calls scalar tagged f = some kind →
        ValueFits kind v)
    (hpre : ∀ function flags,
      signature { program := P, witness := W, entries := [] } function = some flags →
      calls function = none → ∀ values, ArgsFit P.decls function values → pre function values)
    (hchecked : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P.decls
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P, witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true ∧
      LetsHold (CallsLayoutTyped types P.decls) body)
    (function : Name) (values : List Runtime.Value) (hpre₀ : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P.decls function values ∧
              CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P.decls function values ∧
          CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  OwningCall.closedFieldsMixedLets hcheck hnodup hnames hshape htakes hlets hcalls hclass hprim
    hprimQ howned hborrowed hkeeps hprims hfields hlayouts hcallKept hcall hpre
    (fun d hd body hval =>
      have ⟨joinParams, joinVars, hc, htc, hlay, hlets⟩ := hchecked d hd body hval
      ⟨joinParams, joinVars, hc, htc, layoutCheckedWith_lets body hlay, hlets⟩)
    (fun _ _ _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten)
    function values hpre₀ htyped

/-- **The typed ownership contract at the source model, with the `cases` fit from the types.**
`OwningCall.closedFieldsModelAt` at the call condition `ArgsFit` at the annotation `P'` of `P` with
`resultCtors` and `FieldsObjects`, with no premise on the `cases` of the body runs and no layouts,
for every program `P` with distinct names none of which is a modeled extern, whose witness imports
only functions with a class, whose annotation the checker accepts with classes that `ModelClass`
admits, and whose bodies `checkedCalls` and `typedCases` accept at the same join tables (`hcases`,
at the bodies of `P` before the annotation, the calls at the declarations of `P'`): the calls of an
annotated body run are at values with `ArgsFit` from states of `FieldsObjects`
(`exec_fieldsRestrict`), and every `cases` of a body of `P` fits its value (`CasesFit.ofTyped` at
the kinds and `FieldsObjects` of the closed calls over `P'`, `closedCall_typed`, whose premise on
the primitive calls holds at the source model as in `OwningCall.closedFieldsModelAt`). For every
program. -/
theorem OwningCall.closedFieldsTypedModel {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (hcases : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCases (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        joinVars (d.params.toList.map fun param => (param.fvarId, param.type)) body = true)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P'.decls function values) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P'.decls function values →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  have hmem : ∀ {d}, d ∈ P.decls → annotateResultsDecl (resultCtors P.decls) d ∈
      (P.annotateResults (resultCtors P.decls)).decls :=
    fun hd => List.mem_map.2 ⟨_, hd, rfl⟩
  have hnames₀ : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup := fun d hd =>
    hnames (annotateResultsDecl (resultCtors P.decls) d) (hmem hd)
  have hcall : ∀ f vs (s s' : Runtime.State) v, Source.Model.prims.call f vs s s' v →
      ArgsFit (P.annotateResults (resultCtors P.decls)).decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds
          { program := P.annotateResults (resultCtors P.decls), witness := W, entries := [] }
          calls scalar tagged f = some kind → ValueFits kind v :=
    fun _ _ _ _ _ hcall _ => ⟨fun h => FieldsObjects.prim h hcall, fun _ hkind => by
      unfold callKinds at hkind
      split at hkind
      · rename_i hsome
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hsome
        obtain ⟨hnone, flags, hsign⟩ := hsome
        obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
        exact absurd hcall (Source.Model.Prim.not_of_not_mem (hprims d₀ hd₀))
      · cases hkind⟩
  exact OwningCall.closedFieldsModelAt
    (inv := fun function values state =>
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit (P.annotateResults (resultCtors P.decls)).decls function values)
    (cond := fun f vs s => ArgsFit (P.annotateResults (resultCtors P.decls)).decls f vs ∧
      FieldsObjects s)
    (jumps := fun _ _ _ => True)
    rfl hnodup hprims hcheck hnames hshape htakes hlets hcalls hclass himports howned hborrowed
    hchecked (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2, h.1⟩) (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1⟩)
    (fun _ hsub d hd body hval _ hargs state _ hcond hbind =>
      have ⟨_, _, hc, htc⟩ := hcases d hd body hval
      CasesFit.ofTyped prims_keepsLocals prims_fitsKinds prims_keepsFields
        (fun _ _ _ _ _ h => closedCall_keepsLocals prims_keepsLocals (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hchecked (hsub _ _ _ _ _ h) hf hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hchecked (hsub _ _ _ _ _ h) hf hs).1)
        body (fun _ _ _ _ _ _ _ _ => trivial) hc htc _ (hargs.vars (hnames₀ d hd) hbind)
        ((hcond.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind))
    (fun _ hsub d hd body hval _ state _ _ _ hcond hbind hexec =>
      have ⟨_, _, hc⟩ := hchecked _ (hmem hd) (annotateResults (resultCtors P.decls) body)
        (by simp only [annotateResultsDecl, hval])
      exec_fieldsRestrict prims_keepsLocals prims_fitsKinds prims_keepsFields
        (fun _ _ _ _ _ h => closedCall_keepsLocals prims_keepsLocals (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hchecked (hsub _ _ _ _ _ h) hf hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hchecked (hsub _ _ _ _ _ h) hf hs).1)
        hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
        ((hcond.1 _ (hmem hd) rfl).vars (hnames₀ d hd) hbind)
        ((hcond.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind) hc)
    function hfunction values htyped

mutual
/-- The `let`s of a code and of its annotation by `annotateResults` are the same: `LetsHold P` of
the annotation gives `LetsHold P` of the code. -/
theorem LetsHold.of_annotateResults {P : LetDecl .impure → Prop}
    (results : List (Name × CtorInfo)) :
    ∀ code : Code .impure, LetsHold P (annotateResults results code) → LetsHold P code
  | .let d k, h => by
      simp only [annotateResults, annotateLet] at h
      split at h
      · simp only [LetsHold, resultCases, CasesLetsHold, AltsLetsHold, AltListLetsHold,
          AltLetsHold, and_true] at h ⊢
        exact ⟨h.1, LetsHold.of_annotateResults results k h.2⟩
      · simp only [LetsHold] at h ⊢
        exact ⟨h.1, LetsHold.of_annotateResults results k h.2⟩
  | .jp d k, h => by
      simp only [annotateResults, LetsHold] at h ⊢
      exact ⟨FunLetsHold.of_annotateResults results d h.1,
        LetsHold.of_annotateResults results k h.2⟩
  | .cases cs, h => by
      simp only [annotateResults, LetsHold] at h ⊢
      exact CasesLetsHold.of_annotateResults results cs h
  | .oset _ _ _ k _, h | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h | .setTag _ _ k _, h
    | .inc _ _ _ _ k _, h | .dec _ _ _ _ _ k _, h | .del _ k _, h => by
      simp only [annotateResults, LetsHold] at h ⊢
      exact LetsHold.of_annotateResults results k h
  | .fun .., _ | .jmp .., _ | .return _, _ | .unreach _, _ => by simp only [LetsHold]
  termination_by structural code _ => code
/-- `LetsHold.of_annotateResults` of a join point. -/
theorem FunLetsHold.of_annotateResults {P : LetDecl .impure → Prop}
    (results : List (Name × CtorInfo)) :
    ∀ decl : FunDecl .impure, FunLetsHold P (annotateResultsFunDecl results decl) →
      FunLetsHold P decl
  | .mk _ _ _ _ b, h => by
      simp only [annotateResultsFunDecl, FunLetsHold] at h ⊢
      exact LetsHold.of_annotateResults results b h
  termination_by structural decl _ => decl
/-- `LetsHold.of_annotateResults` at a `cases`. -/
theorem CasesLetsHold.of_annotateResults {P : LetDecl .impure → Prop}
    (results : List (Name × CtorInfo)) :
    ∀ cs : Cases .impure, CasesLetsHold P (annotateResultsCases results cs) → CasesLetsHold P cs
  | .mk _ _ _ ⟨alts⟩, h => by
      simp only [annotateResultsCases, annotateResultsAlts, CasesLetsHold, AltsLetsHold] at h ⊢
      exact AltListLetsHold.of_annotateResults results alts h
  termination_by structural cs _ => cs
/-- `LetsHold.of_annotateResults` of the alternatives in a list. -/
theorem AltListLetsHold.of_annotateResults {P : LetDecl .impure → Prop}
    (results : List (Name × CtorInfo)) :
    ∀ alts : List (Alt .impure), AltListLetsHold P (annotateResultsAltList results alts) →
      AltListLetsHold P alts
  | [], _ => by simp only [AltListLetsHold]
  | a :: alts, h => by
      simp only [annotateResultsAltList, AltListLetsHold] at h ⊢
      exact ⟨AltLetsHold.of_annotateResults results a h.1,
        AltListLetsHold.of_annotateResults results alts h.2⟩
  termination_by structural alts _ => alts
/-- `LetsHold.of_annotateResults` of the code of an alternative. -/
theorem AltLetsHold.of_annotateResults {P : LetDecl .impure → Prop}
    (results : List (Name × CtorInfo)) :
    ∀ alt : Alt .impure, AltLetsHold P (annotateResultsAlt results alt) → AltLetsHold P alt
  | .alt _ _ k _, h => by simpa only [annotateResultsAlt] using h
  | .ctorAlt _ k _, h | .default k, h => by
      simp only [annotateResultsAlt, AltLetsHold] at h ⊢
      exact LetsHold.of_annotateResults results k h
  termination_by structural alt _ => alt
end

/-- **The typed ownership contract at the source model, with the `cases` fit from the types and
the layouts at once, at any `let` condition.** `OwningCall.closedFieldsMixedModel` at bodies of `P`
and of its annotation `P'` that `layoutCheckedLets` accepts at the condition true and a condition
`l` of the `let`s, when under every relation `R` of closed calls of `P'` the write of each `let`
that passes `l` and `CallsLayoutTyped` keeps `LayoutsHold` from the states before and after its
value (`hwrite`; at the typed results of calls by `LayoutsHold.writeCallResult` and
`closedCall_resultLayouts`): the runs of the annotated bodies are restricted by `mixedRunsLets` at
`P'`, and every `cases` of a body of `P` fits its value (`CasesFit.ofMixedLets`, with the `let`s of
the body from those of its annotation, `LetsHold.of_annotateResults`, and the kept layouts of the
closed calls over `P'`, `closedCall_layoutsKeptLets`). For every program. -/
theorem OwningCall.closedFieldsMixedModelLets {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {scalar tagged : Name → Bool} {l : LetDecl .impure → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) l types body = true ∧
      LetsHold (CallsLayoutTyped types P'.decls) body)
    (hcases : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedLets (fun _ _ => true) l types body = true)
    (hwrite : ∀ R : Source.CallRel (ghostRC (model Source.Model.prims)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model Source.Model.prims)) P'.decls
          Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
          state' result) →
      ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
        CallsLayoutTyped types P'.decls d →
        EvalLet (Source.withCall (ghostRC (model Source.Model.prims)) R) s d.type d.value s' v →
        LayoutsHold layouts types s → LayoutsHold layouts types s' →
        LayoutsHold layouts types (s'.write d.fvarId v))
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P'.decls function values ∧
              CallLayouts layouts types P'.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P'.decls function values ∧
          CallLayouts layouts types P'.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result := by
  subst hannotate
  have hmem : ∀ {d}, d ∈ P.decls → annotateResultsDecl (resultCtors P.decls) d ∈
      (P.annotateResults (resultCtors P.decls)).decls :=
    fun hd => List.mem_map.2 ⟨_, hd, rfl⟩
  have hnames₀ : ∀ d ∈ P.decls, (d.params.toList.map (·.fvarId.name)).Nodup := fun d hd =>
    hnames (annotateResultsDecl (resultCtors P.decls) d) (hmem hd)
  have hcalls' := fun d hd body hval =>
    (hchecked d hd body hval).imp fun _ => Exists.imp fun _ (h : _ ∧ _) => h.1
  have hlayout : ∀ d ∈ (P.annotateResults (resultCtors P.decls)).decls, ∀ body,
      d.value = .code body → layoutCheckedLets (fun _ _ => true) l types body = true :=
    fun d hd body hval =>
      have ⟨_, _, _, _, h, _⟩ := hchecked d hd body hval
      h
  have hcall : ∀ f vs (s s' : Runtime.State) v, Source.Model.prims.call f vs s s' v →
      ArgsFit (P.annotateResults (resultCtors P.decls)).decls f vs →
      (FieldsObjects s → FieldsObjects s') ∧ ∀ kind,
        callKinds
          { program := P.annotateResults (resultCtors P.decls), witness := W, entries := [] }
          calls scalar tagged f = some kind → ValueFits kind v :=
    fun _ _ _ _ _ hcall _ => ⟨fun h => FieldsObjects.prim h hcall, fun _ hkind => by
      unfold callKinds at hkind
      split at hkind
      · rename_i hsome
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hsome
        obtain ⟨hnone, flags, hsign⟩ := hsome
        obtain ⟨d, hd, rfl, -⟩ := signature_decl himports hsign hnone
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
        exact absurd hcall (Source.Model.Prim.not_of_not_mem (hprims d₀ hd₀))
      · cases hkind⟩
  exact OwningCall.closedFieldsModelAt
    (cond := fun f vs s => (ArgsFit (P.annotateResults (resultCtors P.decls)).decls f vs ∧
      FieldsObjects s) ∧ CallLayouts layouts types (P.annotateResults (resultCtors P.decls)).decls
        f vs s)
    (jumps := fun _ _ _ => True)
    rfl hnodup hprims hcheck hnames hshape htakes hlets hcalls hclass himports howned hborrowed
    hcalls' (fun _ _ _ h => ⟨h.1, h.2.1, ⟨h.2.2.1, h.1⟩, h.2.2.2⟩)
    (fun _ _ _ h₁ h₂ h₃ => ⟨h₁, h₂, h₃.1.1, h₃.2⟩)
    (fun R hsub d hd body hval _ hargs state _ hcond hbind =>
      have ⟨_, _, hc, htc, hlay⟩ := hcases d hd body hval
      have ⟨_, _, _, _, _, hlets⟩ := hchecked _ (hmem hd)
        (Ownership.annotateResults (resultCtors P.decls) body)
        (by simp only [annotateResultsDecl, hval])
      CasesFit.ofMixedLets prims_keepsLocals prims_fitsKinds prims_keepsFields
        (fun _ _ _ _ _ h => closedCall_keepsLocals prims_keepsLocals (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hcalls' (hsub _ _ _ _ _ h) hf hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs =>
          (closedCall_typed prims_keepsLocals prims_fitsKinds prims_keepsFields hnames hcall
            hcalls' (hsub _ _ _ _ _ h) hf hs).1) prims_keepsLayouts
        (fun _ _ _ _ _ h => closedCall_layoutsKeptLets prims_keepsLayouts
          (fun _ _ _ _ _ h => LayoutsKept.prim h) hlayout (hsub _ _ _ _ _ h))
        (hwrite R hsub) body (fun _ _ _ _ _ _ _ _ _ => trivial) hc htc hlay
        (LetsHold.of_annotateResults (resultCtors P.decls) body hlets) _
        (hargs.vars (hnames₀ d hd) hbind)
        ((hcond.1.2.ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams hbind)
        (LayoutsHold.ofArgsLayouts (hnames₀ d hd)
          (hcond.2 (annotateResultsDecl (resultCtors P.decls) d) (hmem hd) rfl) hbind))
    (fun R hsub d hd body hval =>
      (mixedRunsLets hnames prims_keepsLocals prims_fitsKinds prims_keepsFields prims_keepsLayouts
        (fun _ _ _ _ _ h => LayoutsKept.prim h) hcall hchecked R hsub (hwrite R hsub)).2 _
        (hmem hd) _
        (by simp only [annotateResultsDecl, hval]))
    function hfunction values htyped

/-- **The typed ownership contract at the source model, with the `cases` fit from the types and
the layouts at once.** `OwningCall.closedFieldsModelAt` at the call condition `ArgsFit` and
`CallLayouts` at the annotation `P'` of `P` with `resultCtors` and `FieldsObjects`, for every
program `P` with distinct names none of which is a modeled extern, whose witness imports only
functions with a class, whose annotation the checker accepts with classes that `ModelClass` admits,
whose annotated bodies pass `checkedCalls`, `typedCasesWith` at `casesLayout`, `layoutCheckedWith`
at the condition true and `CallsLayoutTyped` (`hchecked`), and whose bodies before the annotation
pass `checkedCalls`, `typedCasesWith` at `casesLayout` and `layoutCheckedWith` at the same tables
(`hcases`): the runs of the annotated bodies are restricted by `mixedRuns` at `P'`, under the source
model, whose primitive transitions and extern calls keep the layouts (`prims_keepsLayouts`,
`LayoutsKept.prim`), and every `cases` of a body of `P` fits its value (`CasesFit.ofMixed` at the
kinds and `FieldsObjects` of the closed calls over `P'`, `closedCall_typed`, and their layouts,
`closedCall_layoutsKeptWith`); `OwningCall.closedFieldsMixedModelLets` at the condition
`untyped` of the `let`s. For every program. -/
theorem OwningCall.closedFieldsMixedModel {P P' : Source.Program} {W : Witness}
    {ctors : List (Name × List (Option CtorInfo))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {scalar tagged : Name → Bool}
    {lets : LetValue .impure → Bool} {calls : Name → Option CallClass}
    {pending : Decl .impure → List FVarId}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    (hannotate : P.annotateResults (resultCtors P.decls) = P') (hnodup : P.names.Nodup)
    (hprims : ∀ d ∈ P.decls, d.name ∉ Source.primNames)
    (hcheck : Ownership.check P' W ctors ctors = true)
    (hnames : ∀ d ∈ P'.decls, (d.params.toList.map (·.fvarId.name)).Nodup)
    (hshape : ∀ d ∈ P'.decls, ∀ body, d.value = .code body →
      finalShape (signature { program := P', witness := W, entries := [] }) scalar tagged lets
        calls false (codeFuel body) (d.params.toList.map (·.fvarId.name)) (pending d) [] body =
        true)
    (htakes : ∀ d ∈ P'.decls, ∀ x ∈ pending d, takesTokenAt (paramState d.params.toList) x = true)
    (hlets : ∀ value, lets value = true →
      LetPremise Source.Model.prims Source.Model.prims value)
    (hcalls : ∀ d ∈ P'.decls, calls d.name = none)
    (hclass : ∀ function kind, calls function = some kind → ModelClass function kind)
    (himports : ∀ entry ∈ W.imports, calls entry.1 ≠ none)
    (howned : ∀ d ∈ P'.decls, ∀ values, owned d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2)
    (hborrowed : ∀ d ∈ P'.decls, ∀ values, borrowed d.name values =
      ((d.params.toList.map (·.borrow)).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none)
    (hchecked : ∀ d ∈ P'.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true ∧
      LetsHold (CallsLayoutTyped types P'.decls) body)
    (hcases : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCasesWith (casesLayout layouts types)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged) joinVars
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      layoutCheckedWith (fun _ _ => true) types body = true)
    (function : Name) (hfunction : function ∈ P.names) (values : List Runtime.Value)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { Source.Model.prims with
        call := fun function values state state' result =>
          (FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
            ArgsFit P'.decls function values ∧
              CallLayouts layouts types P'.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls
            Source.Model.prims.call Source.Model.enter Source.Model.leave function values state
            state' result }
      (closedCounted P'.decls Source.Model.prims) function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CtorsAt ((ctors.lookup function).getD []) state values ∧
        ArgsFit P'.decls function values ∧
          CallLayouts layouts types P'.decls function values state →
      Source.closedCall (rt := ghostRC (model Source.Model.prims)) P.decls Source.Model.prims.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P', witness := W, entries := [] } calls scalar tagged function
        values state state' result :=
  have hchecked' := fun d hd body hval =>
    have ⟨joinParams, joinVars, hc, htc, hlay, hlets⟩ := hchecked d hd body hval
    ⟨joinParams, joinVars, hc, htc, layoutCheckedWith_lets body hlay, hlets⟩
  OwningCall.closedFieldsMixedModelLets hannotate hnodup hprims hcheck hnames hshape htakes hlets
    hcalls hclass himports howned hborrowed hchecked'
    (fun d hd body hval => (hcases d hd body hval).imp fun _ =>
      Exists.imp fun _ ⟨hc, htc, hlay⟩ => ⟨hc, htc, layoutCheckedWith_lets body hlay⟩)
    (fun _ _ _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten)
    function hfunction values htyped

/-- `typedCasesCheck P W scalar tagged calls`: every body of `P` passes `checkedCalls` and
`typedCases` at the join tables of `P` (`programJoinParams`, `programJoinVars`), at the kinds and
the declarations of the annotation of `P` with `resultCtors`; an extern passes. -/
def typedCasesCheck (P : Source.Program) (W : Witness) (scalar tagged : Name → Bool)
    (calls : Name → Option CallClass) : Bool :=
  let P' := P.annotateResults (resultCtors P.decls)
  let kinds := callKinds { program := P', witness := W, entries := [] } calls scalar tagged
  P.decls.all fun d => match d.value with
    | .code body =>
        checkedCalls (programJoinParams kinds P.decls) (programJoinVars kinds P.decls) P'.decls
            kinds (kinds d.name) (d.params.toList.map fun param => (param.fvarId, param.type))
            body &&
          typedCases kinds (programJoinVars kinds P.decls)
            (d.params.toList.map fun param => (param.fvarId, param.type)) body
    | .extern _ => true

/-- **`typedCasesCheck` is sound**: for every program `P` that it accepts, with `P'` its annotation
with `resultCtors`, the premise `hcases` of `OwningCall.closedFieldsTypedModel` holds, with the
join tables of `P`. For every program. -/
theorem typedCasesCheck_sound {P P' : Source.Program} {W : Witness} {scalar tagged : Name → Bool}
    {calls : Name → Option CallClass}
    (hannotate : P.annotateResults (resultCtors P.decls) = P')
    (h : typedCasesCheck P W scalar tagged calls = true) :
    ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∃ joinParams joinVars,
      checkedCalls joinParams joinVars P'.decls
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        (callKinds { program := P', witness := W, entries := [] } calls scalar tagged d.name)
        (d.params.toList.map fun param => (param.fvarId, param.type)) body = true ∧
      typedCases (callKinds { program := P', witness := W, entries := [] } calls scalar tagged)
        joinVars (d.params.toList.map fun param => (param.fvarId, param.type)) body = true := by
  subst hannotate
  intro d hd body hval
  have hbody := List.all_eq_true.1 h d hd
  simp only [hval, Bool.and_eq_true] at hbody
  exact ⟨_, _, hbody⟩

end CertiLean.Source.Ownership.Invariant
