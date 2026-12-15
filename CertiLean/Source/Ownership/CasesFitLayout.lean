/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.StepsKeep

/-!
# The fit of `cases` from the layouts of typed variables

`OwningCall.closedJoinChecked` (module `JoinCases`) asks of every alternative of every `cases` a
condition under which it meets `AltValue` at every state, which holds only at default
alternatives. Here the fit at constructor alternatives comes from the layouts of the types of the
scrutinees instead, for every program:

* `casesLayout layouts types discr alts`: the scrutinee `discr` has a type in `types` whose
  layouts the alternatives have (`altsLayout`), or every alternative is a default alternative.
  `AltValue.ofCasesLayout`: the fit premise of `CasesFit` at such a `cases`, from `LayoutsHold`.
* `layoutChecked layouts types code`: a decidable check that every `cases` of `code` passes
  `casesLayout`, that no `let` and no join point parameter binds a variable of `types`
  (`untyped`), and that `code` has no `setTag`.
* `layoutCheckedWith c types code`: `layoutChecked` with the test of each `cases` a condition
  `c` of its scrutinee and alternatives; `layoutChecked_with`: `layoutChecked` is
  `layoutCheckedWith` at `casesLayout`.
* `everyAlt_true`: `everyAlt` accepts every code at the condition that accepts every
  alternative.
* `CasesFit.and`: the fits of a code at two conditions and two jump facts give its fit at every
  condition and jump facts that both imply, for every runtime model.
* `LayoutsHold.ofLocals`, `CasesFit.ofLayouts`: a step that keeps the layouts and the locals keeps
  `LayoutsHold`, so every code that `layoutChecked` accepts, from a state of `LayoutsHold`, fits
  `AltValue` at its `cases`, at jump facts that hold where `LayoutsHold` holds, under primitives
  and calls that keep the layouts and the locals. `CasesFit.ofLayoutsWith`: the same walk for
  `layoutCheckedWith c` at a condition `fit` that holds at the alternatives of each `cases` that
  `c` accepts where `LayoutsHold` holds; at the condition true, `LayoutsHold` holds at every
  `cases`. `CasesFit.ofLayoutsLets`: the same walk at `layoutCheckedLets c l` for codes whose
  `let`s satisfy `P` (`LetsHold P`), when the write of each such `let` keeps `LayoutsHold`:
  `CasesFit.ofSteps` (module `StepsKeep`) at `LayoutsHold.steps` (the steps other than a `let`
  keep `LayoutsHold`) and `LayoutsHold.ofLet` (the value of a `let` keeps it);
  `CasesFit.ofLayoutsWith` is it at the condition `untyped` (`LetsHold.of_forall`).
* `exec_layoutsKept`, `closedCall_layoutsKept`: a run of such a code, and every closed call of a
  program whose bodies `layoutChecked` accepts, keep the layouts. `exec_layoutsKeptWith`,
  `closedCall_layoutsKeptWith`: the same at `layoutCheckedWith c`, at every condition `c`.
* `OwningCall.closedJoinLayouts`: `OwningCall.closedJoinChecked` with the fit of the `cases` from
  `CasesFit.ofLayouts`, at the jump facts `TypedJump` and `LayoutsHold`, from the caller states
  of a condition `inv` of the function, the arguments and the caller state, when the binding of
  the parameters of every declaration from such a state gives `LayoutsHold` (`hentry`) and every
  body run is a run under calls that meet `inv` (`hrestrict`).
* `ArgsLayouts`, `LayoutsHold.ofArgsLayouts`: `hentry` from the layouts of the arguments in the
  caller state, at every type. `ArgsLayouts.ofScalar`: the layouts of arguments that fit
  parameters of a type that is not a reference (a `u8` of a `Bool`, an enumeration), at types
  whose layouts have a constructor without fields at every tag: such a value is no heap
  reference, which is the layout of such a constructor (`AltValue` at a constructor without
  fields asks only that).
* `argsLayoutTyped`, `ArgsLayouts.ofEvalArgs`: `ArgsLayouts` at a call site from `LayoutsHold` in
  the caller state, when every argument of a typed parameter is a variable of the same type.
* `CallLayouts`, `CallsLayoutTyped`, `exec_layoutsRestrict`, `exec_bodyLayouts`: a run of a code
  that `layoutChecked` accepts and whose calls pass `argsLayoutTyped` at their callees, from a
  state of `LayoutsHold` (a body entered at arguments with `ArgsLayouts`), is a run under calls at
  arguments with `ArgsLayouts` in the caller state. `exec_layoutsRestrictWith`: the same at
  `layoutCheckedWith c`, at every condition `c`.
* `layoutCheckedLets c l types` (module `StepsKeep`): `layoutCheckedWith c types` with a condition
  `l` of each `let` in place of `untyped` (`layoutCheckedWith_lets`: `layoutCheckedWith` is it at
  `untyped`; `layoutCheckedLets_mono`: it is monotone in `l`).
  `exec_layoutsRestrictLets`: `exec_layoutsRestrictWith` at `layoutCheckedLets c l`, for every `l`
  whose `let`s keep `LayoutsHold` when they write their value: `exec_stepsRestrict` at
  `LayoutsHold.steps` and the condition `CallLayouts` of the calls. `ResultLayouts`,
  `CallResultLayouts`, `letResultTyped`, `LayoutsHold.writeCallResult`,
  `exec_layoutsRestrictResults`: such an `l`, at which a `let` binds a variable of `types` to the
  result of a call of a function of that result type, at calls whose results have the layouts of
  their result types at arguments with `CallLayouts`.
* `returnTyped types typeName code`: every `return` of `code` returns a variable of `types` of
  the type `typeName`; `exec_returnRead`: a run of such a code returns the value of such a
  variable, at every runtime model. `exec_returnLayout`: a run of a code that `layoutCheckedLets` and
  `returnTyped` accept, from `LayoutsHold`, returns a value with the layout of `typeName`.
  `closedCall_letLayouts`: every closed call, at arguments with `CallLayouts`, of a function
  of a result type returns a value with the layout of that type, when the bodies pass these
  checks at a condition `l` whose `let`s keep `LayoutsHold` at calls of `CallResultLayouts` (the
  motive `LayoutCall`); `closedCall_resultLayouts` is it at `letResultTyped`.
  `exec_layoutsKeptLets` and `closedCall_layoutsKeptLets` are `exec_layoutsKeptWith` and
  `closedCall_layoutsKeptWith` at `layoutCheckedLets`: `exec_keeps` and `closedCall_keeps` (module
  `StepsKeep`) at `LayoutsKept`.
* `OwningCall.closedJoinCallLayouts`: `OwningCall.closedJoinLayouts` at the condition
  `FieldsObjects` and `CallLayouts`: the closed calls at arguments with the layouts of the types
  of the callee's parameters in the caller state, at every type, with no premise on the binding.
-/

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `casesLayout layouts types discr alts`: the first entry of the scrutinee `discr` in `types`
names a type whose layouts the alternatives `alts` have (`altsLayout`); a scrutinee without an
entry has only default alternatives. -/
def casesLayout (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (discr : FVarId) (alts : List (Alt .impure)) : Bool :=
  match types.find? (·.1 == discr) with
  | some entry => altsLayout layouts entry.2 alts
  | none => alts.all fun alt => match alt with
    | .default _ => true
    | _ => false

/-- The fit premise of `CasesFit` at `cases` with `AltValue`, from `LayoutsHold` and
`casesLayout` of the scrutinee and the alternatives: `AltValue.ofLayout` at the type of the
scrutinee, or a default alternative. For every program and every state. -/
theorem AltValue.ofCasesLayout {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state : Runtime.State} {discr : FVarId}
    {alts : List (Alt .impure)} (hheld : LayoutsHold layouts types state)
    (hcheck : casesLayout layouts types discr alts = true) :
    ∀ alt ∈ alts, ∀ value tag, state.read discr = some value →
      value.caseTag? state = some tag → selectAlt? tag alts = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → AltValue state alt value := by
  intro alt hmem value tag hread htag _ hcidx
  unfold casesLayout at hcheck
  split at hcheck
  · next entry hfind =>
      have hkey : entry.1 = discr := by simpa using List.find?_some hfind
      have hentry : (discr, entry.2) ∈ types := hkey ▸ List.mem_of_find?_eq_some hfind
      exact AltValue.ofLayout (hheld _ _ _ hentry hread) hcheck hmem htag
        fun info code _ heq => hcidx info code heq
  · have halt := List.all_eq_true.mp hcheck alt hmem
    cases alt with
    | default => trivial
    | ctorAlt => simp at halt
    | alt _ _ _ h => nomatch h

mutual
/-- `layoutChecked layouts types code`: every `cases` of `code`, also inside its join points,
passes `casesLayout`; no `let` and no parameter of a join point binds a variable of `types`
(`untyped`); and `code` has no `setTag`, which changes the tag of a cell. -/
def layoutChecked (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name)) :
    Code .impure → Bool
  | .let d k => untyped types d.fvarId && layoutChecked layouts types k
  | .fun _ _ _ => true
  | .jp d k => funLayoutChecked layouts types d && layoutChecked layouts types k
  | .jmp _ _ => true
  | .cases cs => casesLayoutChecked layouts types cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => layoutChecked layouts types k
  | .uset _ _ _ k _ => layoutChecked layouts types k
  | .sset _ _ _ _ _ k _ => layoutChecked layouts types k
  | .setTag _ _ _ _ => false
  | .inc _ _ _ _ k _ => layoutChecked layouts types k
  | .dec _ _ _ _ _ k _ => layoutChecked layouts types k
  | .del _ k _ => layoutChecked layouts types k
  termination_by structural c => c
/-- `layoutChecked` of a join point: its parameters are not variables of `types`, and its code
passes `layoutChecked`. -/
def funLayoutChecked (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name)) :
    FunDecl .impure → Bool
  | .mk _ _ params _ b => params.toList.all (fun param => untyped types param.fvarId) &&
      layoutChecked layouts types b
  termination_by structural d => d
/-- `layoutChecked` at a `cases`: `casesLayout`, and `layoutChecked` of every alternative. -/
def casesLayoutChecked (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Cases .impure → Bool
  | .mk _ _ discr alts => casesLayout layouts types discr alts.toList &&
      altsLayoutChecked layouts types alts
  termination_by structural cs => cs
/-- `layoutChecked` of the alternatives in an array. -/
def altsLayoutChecked (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListLayoutChecked layouts types alts
  termination_by structural alts => alts
/-- `layoutChecked` of the alternatives in a list. -/
def altListLayoutChecked (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altLayoutChecked layouts types a && altListLayoutChecked layouts types alts
  termination_by structural alts => alts
/-- `layoutChecked` of the code of an alternative. -/
def altLayoutChecked (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) : Alt .impure → Bool
  | .alt _ _ k _ => layoutChecked layouts types k
  | .ctorAlt _ k _ => layoutChecked layouts types k
  | .default k => layoutChecked layouts types k
  termination_by structural a => a
end

mutual
/-- `layoutCheckedWith c types code`: `layoutChecked` with the condition `c` of the scrutinee and
the alternatives in place of `casesLayout` at every `cases`: no `let` and no parameter of a join
point binds a variable of `types` (`untyped`), and `code` has no `setTag`. -/
def layoutCheckedWith (c : FVarId → List (Alt .impure) → Bool) (types : List (FVarId × Name)) :
    Code .impure → Bool
  | .let d k => untyped types d.fvarId && layoutCheckedWith c types k
  | .fun _ _ _ => true
  | .jp d k => funLayoutCheckedWith c types d && layoutCheckedWith c types k
  | .jmp _ _ => true
  | .cases cs => casesLayoutCheckedWith c types cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => layoutCheckedWith c types k
  | .uset _ _ _ k _ => layoutCheckedWith c types k
  | .sset _ _ _ _ _ k _ => layoutCheckedWith c types k
  | .setTag _ _ _ _ => false
  | .inc _ _ _ _ k _ => layoutCheckedWith c types k
  | .dec _ _ _ _ _ k _ => layoutCheckedWith c types k
  | .del _ k _ => layoutCheckedWith c types k
  termination_by structural c => c
/-- `layoutCheckedWith` of a join point: its parameters are not variables of `types`, and its code
passes `layoutCheckedWith`. -/
def funLayoutCheckedWith (c : FVarId → List (Alt .impure) → Bool) (types : List (FVarId × Name)) :
    FunDecl .impure → Bool
  | .mk _ _ params _ b => params.toList.all (fun param => untyped types param.fvarId) &&
      layoutCheckedWith c types b
  termination_by structural d => d
/-- `layoutCheckedWith` at a `cases`: `c`, and `layoutCheckedWith` of every alternative. -/
def casesLayoutCheckedWith (c : FVarId → List (Alt .impure) → Bool)
    (types : List (FVarId × Name)) : Cases .impure → Bool
  | .mk _ _ discr alts => c discr alts.toList &&
      altsLayoutCheckedWith c types alts
  termination_by structural cs => cs
/-- `layoutCheckedWith` of the alternatives in an array. -/
def altsLayoutCheckedWith (c : FVarId → List (Alt .impure) → Bool)
    (types : List (FVarId × Name)) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListLayoutCheckedWith c types alts
  termination_by structural alts => alts
/-- `layoutCheckedWith` of the alternatives in a list. -/
def altListLayoutCheckedWith (c : FVarId → List (Alt .impure) → Bool)
    (types : List (FVarId × Name)) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altLayoutCheckedWith c types a && altListLayoutCheckedWith c types alts
  termination_by structural alts => alts
/-- `layoutCheckedWith` of the code of an alternative. -/
def altLayoutCheckedWith (c : FVarId → List (Alt .impure) → Bool)
    (types : List (FVarId × Name)) : Alt .impure → Bool
  | .alt _ _ k _ => layoutCheckedWith c types k
  | .ctorAlt _ k _ => layoutCheckedWith c types k
  | .default k => layoutCheckedWith c types k
  termination_by structural a => a
end

section With
variable {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}

mutual
/-- `layoutChecked` gives `layoutCheckedWith` at `casesLayout`. -/
theorem layoutChecked_with :
    ∀ (code : Code .impure), layoutChecked layouts types code = true →
      layoutCheckedWith (casesLayout layouts types) types code = true
  | .let _ k, h => by
      simp only [layoutChecked, Bool.and_eq_true] at h
      simp only [layoutCheckedWith, Bool.and_eq_true]
      exact ⟨h.1, layoutChecked_with k h.2⟩
  | .jp d k, h => by
      simp only [layoutChecked, Bool.and_eq_true] at h
      simp only [layoutCheckedWith, Bool.and_eq_true]
      exact ⟨funLayoutChecked_with d h.1, layoutChecked_with k h.2⟩
  | .cases cs, h => by
      simp only [layoutChecked] at h
      simp only [layoutCheckedWith]
      exact casesLayoutChecked_with cs h
  | .oset _ _ _ k _, h | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h | .inc _ _ _ _ k _, h
    | .dec _ _ _ _ _ k _, h | .del _ k _, h => by
      simp only [layoutChecked] at h
      simp only [layoutCheckedWith]
      exact layoutChecked_with k h
  | .setTag .., h => by simp only [layoutChecked] at h; cases h
  | .fun .., _ | .jmp .., _ | .return _, _ | .unreach _, _ => by simp only [layoutCheckedWith]
  termination_by structural code => code
/-- `layoutChecked_with` of a join point. -/
theorem funLayoutChecked_with :
    ∀ (decl : FunDecl .impure), funLayoutChecked layouts types decl = true →
      funLayoutCheckedWith (casesLayout layouts types) types decl = true
  | .mk _ _ _ _ b, h => by
      simp only [funLayoutChecked, Bool.and_eq_true] at h
      simp only [funLayoutCheckedWith, Bool.and_eq_true]
      exact ⟨h.1, layoutChecked_with b h.2⟩
  termination_by structural decl => decl
/-- `layoutChecked_with` at a `cases`. -/
theorem casesLayoutChecked_with :
    ∀ (cs : Cases .impure), casesLayoutChecked layouts types cs = true →
      casesLayoutCheckedWith (casesLayout layouts types) types cs = true
  | .mk _ _ _ ⟨alts⟩, h => by
      simp only [casesLayoutChecked, altsLayoutChecked, Bool.and_eq_true] at h
      simp only [casesLayoutCheckedWith, altsLayoutCheckedWith, Bool.and_eq_true]
      exact ⟨h.1, altListLayoutChecked_with alts h.2⟩
  termination_by structural cs => cs
/-- `layoutChecked_with` of the alternatives in a list. -/
theorem altListLayoutChecked_with :
    ∀ (alts : List (Alt .impure)), altListLayoutChecked layouts types alts = true →
      altListLayoutCheckedWith (casesLayout layouts types) types alts = true
  | [], _ => by simp only [altListLayoutCheckedWith]
  | a :: alts, h => by
      simp only [altListLayoutChecked, Bool.and_eq_true] at h
      simp only [altListLayoutCheckedWith, Bool.and_eq_true]
      exact ⟨altLayoutChecked_with a h.1, altListLayoutChecked_with alts h.2⟩
  termination_by structural alts => alts
/-- `layoutChecked_with` of the code of an alternative. -/
theorem altLayoutChecked_with :
    ∀ (alt : Alt .impure), altLayoutChecked layouts types alt = true →
      altLayoutCheckedWith (casesLayout layouts types) types alt = true
  | .alt _ _ k _, h | .ctorAlt _ k _, h | .default k, h => by
      simp only [altLayoutChecked] at h
      simp only [altLayoutCheckedWith]
      exact layoutChecked_with k h
  termination_by structural alt => alt
end

mutual
/-- `layoutCheckedWith` is `layoutCheckedLets` at the condition `untyped` of the `let`s. -/
theorem layoutCheckedWith_lets {c : FVarId → List (Alt .impure) → Bool} :
    ∀ (code : Code .impure), layoutCheckedWith c types code = true →
      layoutCheckedLets c (fun d => untyped types d.fvarId) types code = true
  | .let _ k, h => by
      simp only [layoutCheckedWith, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨h.1, layoutCheckedWith_lets k h.2⟩
  | .jp d k, h => by
      simp only [layoutCheckedWith, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr
        ⟨funLayoutCheckedWith_lets d h.1, layoutCheckedWith_lets k h.2⟩
  | .cases cs, h => casesLayoutCheckedWith_lets cs h
  | .oset _ _ _ k _, h | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h | .inc _ _ _ _ k _, h
    | .dec _ _ _ _ _ k _, h | .del _ k _, h => layoutCheckedWith_lets k h
  | .setTag .., h => by simp only [layoutCheckedWith] at h; cases h
  | .fun .., _ | .jmp .., _ | .return _, _ | .unreach _, _ => rfl
  termination_by structural code => code
/-- `layoutCheckedWith_lets` of a join point. -/
theorem funLayoutCheckedWith_lets {c : FVarId → List (Alt .impure) → Bool} :
    ∀ (decl : FunDecl .impure), funLayoutCheckedWith c types decl = true →
      funLayoutCheckedLets c (fun d => untyped types d.fvarId) types decl = true
  | .mk _ _ _ _ b, h => by
      simp only [funLayoutCheckedWith, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨h.1, layoutCheckedWith_lets b h.2⟩
  termination_by structural decl => decl
/-- `layoutCheckedWith_lets` at a `cases`. -/
theorem casesLayoutCheckedWith_lets {c : FVarId → List (Alt .impure) → Bool} :
    ∀ (cs : Cases .impure), casesLayoutCheckedWith c types cs = true →
      casesLayoutCheckedLets c (fun d => untyped types d.fvarId) types cs = true
  | .mk _ _ _ ⟨alts⟩, h => by
      simp only [casesLayoutCheckedWith, altsLayoutCheckedWith, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨h.1, altListLayoutCheckedWith_lets alts h.2⟩
  termination_by structural cs => cs
/-- `layoutCheckedWith_lets` of the alternatives in a list. -/
theorem altListLayoutCheckedWith_lets {c : FVarId → List (Alt .impure) → Bool} :
    ∀ (alts : List (Alt .impure)), altListLayoutCheckedWith c types alts = true →
      altListLayoutCheckedLets c (fun d => untyped types d.fvarId) types alts = true
  | [], _ => rfl
  | a :: alts, h => by
      simp only [altListLayoutCheckedWith, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr
        ⟨altLayoutCheckedWith_lets a h.1, altListLayoutCheckedWith_lets alts h.2⟩
  termination_by structural alts => alts
/-- `layoutCheckedWith_lets` of the code of an alternative. -/
theorem altLayoutCheckedWith_lets {c : FVarId → List (Alt .impure) → Bool} :
    ∀ (alt : Alt .impure), altLayoutCheckedWith c types alt = true →
      altLayoutCheckedLets c (fun d => untyped types d.fvarId) types alt = true
  | .alt _ _ k _, h | .ctorAlt _ k _, h | .default k, h => layoutCheckedWith_lets k h
  termination_by structural alt => alt
end

mutual
/-- `layoutCheckedLets` is monotone in the condition of the `let`s: a code that passes it at `l`
passes it at every condition `l'` that holds at every `let` of `l`. -/
theorem layoutCheckedLets_mono {c : FVarId → List (Alt .impure) → Bool}
    {l l' : LetDecl .impure → Bool} (hl : ∀ d, l d = true → l' d = true) :
    ∀ (code : Code .impure), layoutCheckedLets c l types code = true →
      layoutCheckedLets c l' types code = true
  | .let d k, h => by
      simp only [layoutCheckedLets, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨hl d h.1, layoutCheckedLets_mono hl k h.2⟩
  | .jp d k, h => by
      simp only [layoutCheckedLets, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr
        ⟨funLayoutCheckedLets_mono hl d h.1, layoutCheckedLets_mono hl k h.2⟩
  | .cases cs, h => casesLayoutCheckedLets_mono hl cs h
  | .oset _ _ _ k _, h | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h | .inc _ _ _ _ k _, h
    | .dec _ _ _ _ _ k _, h | .del _ k _, h => layoutCheckedLets_mono hl k h
  | .setTag .., h => by simp only [layoutCheckedLets] at h; cases h
  | .fun .., _ | .jmp .., _ | .return _, _ | .unreach _, _ => rfl
  termination_by structural code => code
/-- `layoutCheckedLets_mono` of a join point. -/
theorem funLayoutCheckedLets_mono {c : FVarId → List (Alt .impure) → Bool}
    {l l' : LetDecl .impure → Bool} (hl : ∀ d, l d = true → l' d = true) :
    ∀ (decl : FunDecl .impure), funLayoutCheckedLets c l types decl = true →
      funLayoutCheckedLets c l' types decl = true
  | .mk _ _ _ _ b, h => by
      simp only [funLayoutCheckedLets, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨h.1, layoutCheckedLets_mono hl b h.2⟩
  termination_by structural decl => decl
/-- `layoutCheckedLets_mono` at a `cases`. -/
theorem casesLayoutCheckedLets_mono {c : FVarId → List (Alt .impure) → Bool}
    {l l' : LetDecl .impure → Bool} (hl : ∀ d, l d = true → l' d = true) :
    ∀ (cs : Cases .impure), casesLayoutCheckedLets c l types cs = true →
      casesLayoutCheckedLets c l' types cs = true
  | .mk _ _ _ ⟨alts⟩, h => by
      simp only [casesLayoutCheckedLets, altsLayoutCheckedLets, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr ⟨h.1, altListLayoutCheckedLets_mono hl alts h.2⟩
  termination_by structural cs => cs
/-- `layoutCheckedLets_mono` of the alternatives in a list. -/
theorem altListLayoutCheckedLets_mono {c : FVarId → List (Alt .impure) → Bool}
    {l l' : LetDecl .impure → Bool} (hl : ∀ d, l d = true → l' d = true) :
    ∀ (alts : List (Alt .impure)), altListLayoutCheckedLets c l types alts = true →
      altListLayoutCheckedLets c l' types alts = true
  | [], _ => rfl
  | a :: alts, h => by
      simp only [altListLayoutCheckedLets, Bool.and_eq_true] at h
      exact (Bool.and_eq_true _ _).mpr
        ⟨altLayoutCheckedLets_mono hl a h.1, altListLayoutCheckedLets_mono hl alts h.2⟩
  termination_by structural alts => alts
/-- `layoutCheckedLets_mono` of the code of an alternative. -/
theorem altLayoutCheckedLets_mono {c : FVarId → List (Alt .impure) → Bool}
    {l l' : LetDecl .impure → Bool} (hl : ∀ d, l d = true → l' d = true) :
    ∀ (alt : Alt .impure), altLayoutCheckedLets c l types alt = true →
      altLayoutCheckedLets c l' types alt = true
  | .alt _ _ k _, h | .ctorAlt _ k _, h | .default k, h => layoutCheckedLets_mono hl k h
  termination_by structural alt => alt
end

end With


section Checked
variable {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}

/-- `layoutChecked` of a join point gives it of its code. -/
theorem layoutChecked_value {decl : FunDecl .impure}
    (h : funLayoutChecked layouts types decl = true) :
    layoutChecked layouts types decl.value = true := by
  cases decl
  simp only [funLayoutChecked, Bool.and_eq_true] at h
  exact h.2

/-- `layoutChecked` of a `cases` gives it of the code of every alternative. -/
theorem casesLayoutChecked_alt {cs : Cases .impure}
    (h : casesLayoutChecked layouts types cs = true) :
    ∀ alt ∈ cs.alts.toList, layoutChecked layouts types alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  simp only [casesLayoutChecked, altsLayoutChecked, Bool.and_eq_true] at h
  intro alt hmem
  replace h := h.2
  induction alts with
  | nil => nomatch hmem
  | cons a alts ih =>
      simp only [altListLayoutChecked, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [altLayoutChecked, Alt.getCode] using h.1
      · exact ih hmem h.2

/-- `layoutCheckedWith` of a join point gives it of its code. -/
theorem layoutCheckedWith_value {c : FVarId → List (Alt .impure) → Bool} {decl : FunDecl .impure}
    (h : funLayoutCheckedWith c types decl = true) :
    layoutCheckedWith c types decl.value = true := by
  cases decl
  simp only [funLayoutCheckedWith, Bool.and_eq_true] at h
  exact h.2

/-- `layoutCheckedWith` of a `cases` gives it of the code of every alternative. -/
theorem casesLayoutCheckedWith_alt {c : FVarId → List (Alt .impure) → Bool} {cs : Cases .impure}
    (h : casesLayoutCheckedWith c types cs = true) :
    ∀ alt ∈ cs.alts.toList, layoutCheckedWith c types alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  simp only [casesLayoutCheckedWith, altsLayoutCheckedWith, Bool.and_eq_true] at h
  intro alt hmem
  replace h := h.2
  induction alts with
  | nil => nomatch hmem
  | cons a alts ih =>
      simp only [altListLayoutCheckedWith, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [altLayoutCheckedWith, Alt.getCode] using h.1
      · exact ih hmem h.2

/-- `layoutChecked` of a body gives it of each of its leading join points (`joinDecls`) and of
the code after them (`joinTail`). -/
theorem joinDecls_layoutChecked :
    ∀ {body : Code .impure}, layoutChecked layouts types body = true →
      (∀ decl ∈ joinDecls body, funLayoutChecked layouts types decl = true) ∧
        layoutChecked layouts types (joinTail body) = true
  | .jp d k, h => by
      simp only [layoutChecked, Bool.and_eq_true] at h
      obtain ⟨h₁, h₂⟩ := joinDecls_layoutChecked h.2
      refine ⟨fun decl hdecl => ?_, h₂⟩
      simp only [joinDecls, List.mem_cons] at hdecl
      rcases hdecl with rfl | hdecl
      · exact h.1
      · exact h₁ decl hdecl
  | .let .., h | .fun .., h | .jmp .., h | .cases _, h | .return _, h | .unreach _, h
    | .oset .., h | .uset .., h | .sset .., h | .setTag .., h | .inc .., h | .dec .., h
    | .del .., h => ⟨fun _ hd => by simp [joinDecls] at hd, h⟩

end Checked

mutual
/-- `everyAlt` accepts every code at the condition that accepts every alternative. -/
theorem everyAlt_true : ∀ code : Code .impure, everyAlt (fun _ => true) code = true
  | .let _ k | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
    | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => by
      simp only [everyAlt]
      exact everyAlt_true k
  | .fun .. | .jmp .. | .return _ | .unreach _ => by simp only [everyAlt]
  | .jp d k => by
      simp only [everyAlt, Bool.and_eq_true]
      exact ⟨funEveryAlt_true d, everyAlt_true k⟩
  | .cases cs => by
      simp only [everyAlt]
      exact casesEveryAlt_true cs
  termination_by structural code => code
/-- `everyAlt_true` of the code of a join point. -/
theorem funEveryAlt_true : ∀ decl : FunDecl .impure, funEveryAlt (fun _ => true) decl = true
  | .mk _ _ _ _ b => by
      simp only [funEveryAlt]
      exact everyAlt_true b
  termination_by structural decl => decl
/-- `everyAlt_true` at a `cases`. -/
theorem casesEveryAlt_true : ∀ cs : Cases .impure, casesEveryAlt (fun _ => true) cs = true
  | .mk _ _ _ ⟨alts⟩ => by
      simp only [casesEveryAlt, altsEveryAlt]
      exact altListEveryAlt_true alts
  termination_by structural cs => cs
/-- `everyAlt_true` of the alternatives in a list. -/
theorem altListEveryAlt_true :
    ∀ alts : List (Alt .impure), altListEveryAlt (fun _ => true) alts = true
  | [] => by simp only [altListEveryAlt]
  | a :: alts => by
      simp only [altListEveryAlt, Bool.and_eq_true]
      exact ⟨altEveryAlt_true a, altListEveryAlt_true alts⟩
  termination_by structural alts => alts
/-- `everyAlt_true` of an alternative. -/
theorem altEveryAlt_true : ∀ alt : Alt .impure, altEveryAlt (fun _ => true) alt = true
  | .alt _ _ k _ | .ctorAlt _ k _ | .default k => by
      simp only [altEveryAlt, Bool.true_and]
      exact everyAlt_true k
  termination_by structural alt => alt
end

section And
variable {rt : RuntimeModel} {fit₁ fit₂ fit : rt.State → Alt .impure → rt.Value → Prop}
  (hfit : ∀ state alt value, fit₁ state alt value → fit₂ state alt value → fit state alt value)
include hfit
-- the recursive calls of the mutual block below take `hfit` as a fixed parameter
set_option linter.unusedSectionVars false

mutual
/-- `CasesFit` of a code at the conditions `fit₁` and `fit₂` and the jump facts `jumps₁` and
`jumps₂` gives it at every condition `fit` and jump facts `jumps` that both imply. For every
runtime model and every code. -/
theorem CasesFit.and :
    ∀ (code : Code .impure) {jumps₁ jumps₂ jumps : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State},
      (∀ j args state, jumps₁ j args state → jumps₂ j args state → jumps j args state) →
      CasesFit rt fit₁ jumps₁ state code → CasesFit rt fit₂ jumps₂ state code →
      CasesFit rt fit jumps state code
  | .let _ k, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun state' value hv => CasesFit.and k hj (h₁ state' value hv) (h₂ state' value hv)
  | .fun .., _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      refine CasesFit.and k ?_ h₁ h₂
      intro j args state' hjump₁ hjump₂
      by_cases hjd : (j == d.fvarId) = true
      · rw [ite_eq_left hjd] at hjump₁ hjump₂ ⊢
        exact fun values hv => FunCasesFit.and d hj (hjump₁ values hv) (hjump₂ values hv)
      · rw [ite_eq_right hjd] at hjump₁ hjump₂ ⊢
        exact hj _ _ _ hjump₁ hjump₂
  | .jmp .., _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact hj _ _ _ h₁ h₂
  | .cases cs, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact CasesCasesFit.and cs hj h₁ h₂
  | .return _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun object value state' ha hb hc =>
        CasesFit.and k hj (h₁ object value state' ha hb hc) (h₂ object value state' ha hb hc)
  | .uset _ _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun object value state' ha hb hc =>
        CasesFit.and k hj (h₁ object value state' ha hb hc) (h₂ object value state' ha hb hc)
  | .sset _ _ _ _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun object value state' ha hb hc =>
        CasesFit.and k hj (h₁ object value state' ha hb hc) (h₂ object value state' ha hb hc)
  | .setTag _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun object state' ha hb =>
        CasesFit.and k hj (h₁ object state' ha hb) (h₂ object state' ha hb)
  | .inc _ _ _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun value state' ha hb =>
        CasesFit.and k hj (h₁ value state' ha hb) (h₂ value state' ha hb)
  | .dec _ _ _ _ _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun value state' ha hb =>
        CasesFit.and k hj (h₁ value state' ha hb) (h₂ value state' ha hb)
  | .del _ k _, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesFit] at h₁ h₂ ⊢
      exact fun value state' ha hb =>
        CasesFit.and k hj (h₁ value state' ha hb) (h₂ value state' ha hb)
  termination_by structural code => code
/-- `CasesFit.and` of the code of a join point. -/
theorem FunCasesFit.and :
    ∀ (decl : FunDecl .impure) {jumps₁ jumps₂ jumps : FVarId → List (Arg .impure) → rt.State → Prop}
      {values : List rt.Value} {state : rt.State},
      (∀ j args state, jumps₁ j args state → jumps₂ j args state → jumps j args state) →
      FunCasesFit rt fit₁ jumps₁ values state decl → FunCasesFit rt fit₂ jumps₂ values state decl →
      FunCasesFit rt fit jumps values state decl
  | .mk _ _ _ _ b, _, _, _, _, _, hj, h₁, h₂ => by
      simp only [FunCasesFit] at h₁ h₂ ⊢
      exact fun state' hb => CasesFit.and b hj (h₁ state' hb) (h₂ state' hb)
  termination_by structural decl => decl
/-- `CasesFit.and` at a `cases`. -/
theorem CasesCasesFit.and :
    ∀ (cs : Cases .impure) {jumps₁ jumps₂ jumps : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State},
      (∀ j args state, jumps₁ j args state → jumps₂ j args state → jumps j args state) →
      CasesCasesFit rt fit₁ jumps₁ state cs → CasesCasesFit rt fit₂ jumps₂ state cs →
      CasesCasesFit rt fit jumps state cs
  | .mk _ _ _ ⟨alts⟩, _, _, _, _, hj, h₁, h₂ => by
      simp only [CasesCasesFit, AltsCasesFit] at h₁ h₂ ⊢
      exact ⟨fun alt hmem value tag hread htag hsel hcidx =>
          hfit _ _ _ (h₁.1 alt hmem value tag hread htag hsel hcidx)
            (h₂.1 alt hmem value tag hread htag hsel hcidx),
        AltListCasesFit.and alts hj h₁.2 h₂.2⟩
  termination_by structural cs => cs
/-- `CasesFit.and` of the alternatives in a list. -/
theorem AltListCasesFit.and :
    ∀ (alts : List (Alt .impure))
      {jumps₁ jumps₂ jumps : FVarId → List (Arg .impure) → rt.State → Prop} {state : rt.State},
      (∀ j args state, jumps₁ j args state → jumps₂ j args state → jumps j args state) →
      AltListCasesFit rt fit₁ jumps₁ state alts → AltListCasesFit rt fit₂ jumps₂ state alts →
      AltListCasesFit rt fit jumps state alts
  | [], _, _, _, _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, _, _, _, hj, h₁, h₂ => by
      simp only [AltListCasesFit] at h₁ h₂ ⊢
      exact ⟨AltCasesFit.and a hj h₁.1 h₂.1, AltListCasesFit.and alts hj h₁.2 h₂.2⟩
  termination_by structural alts => alts
/-- `CasesFit.and` of the code of an alternative. -/
theorem AltCasesFit.and :
    ∀ (alt : Alt .impure) {jumps₁ jumps₂ jumps : FVarId → List (Arg .impure) → rt.State → Prop}
      {state : rt.State},
      (∀ j args state, jumps₁ j args state → jumps₂ j args state → jumps j args state) →
      AltCasesFit rt fit₁ jumps₁ state alt → AltCasesFit rt fit₂ jumps₂ state alt →
      AltCasesFit rt fit jumps state alt
  | .alt _ _ k _, _, _, _, _, hj, h₁, h₂ | .ctorAlt _ k _, _, _, _, _, hj, h₁, h₂
    | .default k, _, _, _, _, hj, h₁, h₂ => by
      simp only [AltCasesFit] at h₁ h₂ ⊢
      exact CasesFit.and k hj h₁ h₂
  termination_by structural alt => alt
end

end And

/-- A step that keeps the layouts (`LayoutsKept`) and the locals keeps `LayoutsHold`. -/
theorem LayoutsHold.ofLocals {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state state' : Runtime.State}
    (hkept : LayoutsKept state state') (hlocals : state'.locals = state.locals)
    (h : LayoutsHold layouts types state) : LayoutsHold layouts types state' :=
  LayoutsHold.kept hkept (fun x _ _ => congrFun hlocals x) h

/-- The value of a `let` keeps `LayoutsHold`, under primitives that keep the layouts and the
locals and calls of `R` that keep both (`evalLet_layoutsKept`, `evalLet_locals`). For every `let`
and every state. -/
theorem LayoutsHold.ofLet {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} (hprims : primitives.KeepsLayouts)
    (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {s s' : Runtime.State} {type : Expr} {value : LetValue .impure} {v : Runtime.Value}
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s type value s' v)
    (h : LayoutsHold layouts types s) : LayoutsHold layouts types s' :=
  LayoutsHold.ofLocals (evalLet_layoutsKept hprims (fun _ _ _ _ _ _ _ hc => hcall _ _ _ _ _ hc) hv)
    (evalLet_locals hkeeps hlocals hv) h

/-- The steps other than a `let`, a `cases` and a `setTag` keep `LayoutsHold layouts types` at
every object store (`StepsKeep`): the write of a variable that `untyped` accepts
(`LayoutsHold.write`), and the stores keep the layouts and the locals (`LayoutsKept.objectSet`,
`LayoutsKept.usizeSet`, `LayoutsKept.scalarSet`). For every program and every calls. -/
theorem LayoutsHold.steps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} :
    StepsKeep primitives R types (fun _ _ _ => true) (LayoutsHold layouts types) :=
  ⟨fun hx h => LayoutsHold.write hx h,
    fun _ _ _ hset h => LayoutsHold.ofLocals (LayoutsKept.objectSet hset) (ObjectSet.locals hset) h,
    fun hset h => LayoutsHold.ofLocals (LayoutsKept.usizeSet hset) (USizeSet.locals hset) h,
    fun hset h => LayoutsHold.ofLocals (LayoutsKept.scalarSet hset) (ScalarSet.locals hset) h⟩

section Layouts
variable {primitives : Primitives} {R : Source.CallRel (ghostRC (model primitives))}
  {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
  (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
  (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
  (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
include hprims hkeeps hlocals hcall
-- the recursive calls of the mutual block below take these variables as fixed parameters
set_option linter.unusedSectionVars false

section With
variable {fit : Runtime.State → Alt .impure → Runtime.Value → Prop}
  {c : FVarId → List (Alt .impure) → Bool}
  (hc : ∀ state discr alts, LayoutsHold layouts types state → c discr alts = true →
    ∀ alt ∈ alts, ∀ value tag, state.read discr = some value → value.caseTag? state = some tag →
      selectAlt? tag alts = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → fit state alt value)
include hc

section Lets
variable {l : LetDecl .impure → Bool} {P : LetDecl .impure → Prop}
  (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true → P d →
    EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
    LayoutsHold layouts types s → LayoutsHold layouts types s' →
    LayoutsHold layouts types (s'.write d.fvarId v))
include hwrite

/-- `CasesFit` at a condition `fit` of every code that `layoutCheckedLets c l types` accepts and
whose `let`s all satisfy `P` (`LetsHold P`), from a state of `LayoutsHold layouts types`, when `fit`
holds at every alternative of a `cases` that `c` accepts in a state of `LayoutsHold` (`hc`) and the
write of each `let` that passes `l` and `P` keeps `LayoutsHold` from the states before and after
its value (`hwrite`), at jump facts and under primitives and calls as in `CasesFit.ofLayouts`:
`CasesFit.ofSteps` at `LayoutsHold.steps`, where the value of each `let` keeps `LayoutsHold`
(`LayoutsHold.ofLet`). For every program and every such code. -/
theorem CasesFit.ofLayoutsLets :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      layoutCheckedLets c l types code = true → LetsHold P code → ∀ state,
      LayoutsHold layouts types state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code :=
  fun code _ hj hcheck hlets => CasesFit.ofSteps LayoutsHold.steps hc
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h)) code hj hcheck hlets
    (osetsChecked_true code)

/-- `CasesFit.ofLayoutsLets` of the code of a join point that `funLayoutCheckedLets` accepts, from
every state of `LayoutsHold`. -/
theorem FunCasesFit.ofLayoutsLets :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      funLayoutCheckedLets c l types decl = true → FunLetsHold P decl → ∀ values state,
      LayoutsHold layouts types state →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps values state decl :=
  fun decl _ hj hcheck hlets => FunCasesFit.ofSteps LayoutsHold.steps hc
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h)) decl hj hcheck hlets
    (funOsetsChecked_true decl)

/-- `CasesFit.ofLayoutsLets` at a `cases`. -/
theorem CasesCasesFit.ofLayoutsLets :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      casesLayoutCheckedLets c l types cs = true → CasesLetsHold P cs → ∀ state,
      LayoutsHold layouts types state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state cs :=
  fun cs _ hj hcheck hlets => CasesCasesFit.ofSteps LayoutsHold.steps hc
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h)) cs hj hcheck hlets
    (casesOsetsChecked_true cs)

/-- `CasesFit.ofLayoutsLets` of the alternatives in a list. -/
theorem AltListCasesFit.ofLayoutsLets :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altListLayoutCheckedLets c l types alts = true → AltListLetsHold P alts → ∀ state,
      LayoutsHold layouts types state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alts :=
  fun alts _ hj hcheck hlets => AltListCasesFit.ofSteps LayoutsHold.steps hc
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h)) alts hj hcheck hlets
    (altListOsetsChecked_true alts)

/-- `CasesFit.ofLayoutsLets` of the code of an alternative. -/
theorem AltCasesFit.ofLayoutsLets :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altLayoutCheckedLets c l types alt = true → AltLetsHold P alt → ∀ state,
      LayoutsHold layouts types state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alt :=
  fun alt _ hj hcheck hlets => AltCasesFit.ofSteps LayoutsHold.steps hc
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h)) alt hj hcheck hlets
    (altOsetsChecked_true alt)

end Lets

/-- `CasesFit` at a condition `fit` of every code that `layoutCheckedWith c types` accepts, from a
state of `LayoutsHold layouts types`, when `fit` holds at every alternative of a `cases` that `c`
accepts in a state of `LayoutsHold` (`hc`), at jump facts and under primitives and calls as in
`CasesFit.ofLayouts`: the walk of `CasesFit.ofLayouts`, where each `cases` fits by `hc`. At `c`
true and `fit` the state condition `LayoutsHold`, `LayoutsHold` holds at every `cases`. For every
program and every such code. -/
theorem CasesFit.ofLayoutsWith :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      layoutCheckedWith c types code = true → ∀ state, LayoutsHold layouts types state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code :=
  fun code _ hj hcheck =>
    CasesFit.ofLayoutsLets hprims hkeeps hlocals hcall hc
      (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) code hj
      (layoutCheckedWith_lets code hcheck) (LetsHold.of_forall (fun _ => trivial) code)
/-- `CasesFit.ofLayoutsWith` of the code of a join point that `funLayoutCheckedWith` accepts, from
every state of `LayoutsHold`. -/
theorem FunCasesFit.ofLayoutsWith :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      funLayoutCheckedWith c types decl = true → ∀ values state,
      LayoutsHold layouts types state →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps values state decl :=
  fun decl _ hj hcheck =>
    FunCasesFit.ofLayoutsLets hprims hkeeps hlocals hcall hc
      (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) decl hj
      (funLayoutCheckedWith_lets decl hcheck) (FunLetsHold.of_forall (fun _ => trivial) decl)
/-- `CasesFit.ofLayoutsWith` at a `cases`. -/
theorem CasesCasesFit.ofLayoutsWith :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      casesLayoutCheckedWith c types cs = true → ∀ state, LayoutsHold layouts types state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state cs :=
  fun cs _ hj hcheck =>
    CasesCasesFit.ofLayoutsLets hprims hkeeps hlocals hcall hc
      (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) cs hj
      (casesLayoutCheckedWith_lets cs hcheck) (CasesLetsHold.of_forall (fun _ => trivial) cs)
/-- `CasesFit.ofLayoutsWith` of the alternatives in a list. -/
theorem AltListCasesFit.ofLayoutsWith :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altListLayoutCheckedWith c types alts = true → ∀ state, LayoutsHold layouts types state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alts :=
  fun alts _ hj hcheck =>
    AltListCasesFit.ofLayoutsLets hprims hkeeps hlocals hcall hc
      (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) alts hj
      (altListLayoutCheckedWith_lets alts hcheck)
      (AltListLetsHold.of_forall (fun _ => trivial) alts)
/-- `CasesFit.ofLayoutsWith` of the code of an alternative. -/
theorem AltCasesFit.ofLayoutsWith :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altLayoutCheckedWith c types alt = true → ∀ state, LayoutsHold layouts types state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alt :=
  fun alt _ hj hcheck =>
    AltCasesFit.ofLayoutsLets hprims hkeeps hlocals hcall hc
      (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) alt hj
      (altLayoutCheckedWith_lets alt hcheck) (AltLetsHold.of_forall (fun _ => trivial) alt)

end With

/-- `CasesFit` at `AltValue` of every code that `layoutChecked layouts types` accepts, from a
state of `LayoutsHold layouts types`, at jump facts `jumps` that hold where `LayoutsHold` holds,
under primitives that keep the layouts and the locals and calls `R` that keep both: every step
keeps the layouts (`evalLet_layoutsKept`, `LayoutsKept.objectSet`, `LayoutsKept.usizeSet`,
`LayoutsKept.scalarSet`; the reference count steps of `ghostRC` keep the state) and the values of
the variables of `types` (the check binds none of them), so `LayoutsHold` holds at every `cases`,
which gives its fit (`AltValue.ofCasesLayout`), at every jump, and in the code of a join point
after its parameters are bound (`LayoutsHold.bindParams`). For every program and every such
code. -/
theorem CasesFit.ofLayouts :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      layoutChecked layouts types code = true → ∀ state, LayoutsHold layouts types state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state code := by
  intro code _ hj hcheck
  exact CasesFit.ofLayoutsWith hprims hkeeps hlocals hcall (c := casesLayout layouts types)
    (fun _ _ _ hheld h => AltValue.ofCasesLayout hheld h) code hj (layoutChecked_with code hcheck)

/-- `CasesFit.ofLayouts` of the code of a join point that `funLayoutChecked` accepts, from every
state of `LayoutsHold`. -/
theorem FunCasesFit.ofLayouts :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      funLayoutChecked layouts types decl = true → ∀ values state,
      LayoutsHold layouts types state →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps values state
        decl := by
  intro decl _ hj hcheck
  exact FunCasesFit.ofLayoutsWith hprims hkeeps hlocals hcall (c := casesLayout layouts types)
    (fun _ _ _ hheld h => AltValue.ofCasesLayout hheld h) decl hj
    (funLayoutChecked_with decl hcheck)

/-- `CasesFit.ofLayouts` at a `cases`. -/
theorem CasesCasesFit.ofLayouts :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      casesLayoutChecked layouts types cs = true → ∀ state, LayoutsHold layouts types state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state cs := by
  intro cs _ hj hcheck
  exact CasesCasesFit.ofLayoutsWith hprims hkeeps hlocals hcall (c := casesLayout layouts types)
    (fun _ _ _ hheld h => AltValue.ofCasesLayout hheld h) cs hj (casesLayoutChecked_with cs hcheck)

/-- `CasesFit.ofLayouts` of the alternatives in a list. -/
theorem AltListCasesFit.ofLayouts :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altListLayoutChecked layouts types alts = true → ∀ state, LayoutsHold layouts types state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state
        alts := by
  intro alts _ hj hcheck
  exact AltListCasesFit.ofLayoutsWith hprims hkeeps hlocals hcall (c := casesLayout layouts types)
    (fun _ _ _ hheld h => AltValue.ofCasesLayout hheld h) alts hj
    (altListLayoutChecked_with alts hcheck)

/-- `CasesFit.ofLayouts` of the code of an alternative. -/
theorem AltCasesFit.ofLayouts :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, LayoutsHold layouts types state → jumps j args state) →
      altLayoutChecked layouts types alt = true → ∀ state, LayoutsHold layouts types state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) AltValue jumps state alt := by
  intro alt _ hj hcheck
  exact AltCasesFit.ofLayoutsWith hprims hkeeps hlocals hcall (c := casesLayout layouts types)
    (fun _ _ _ hheld h => AltValue.ofCasesLayout hheld h) alt hj (altLayoutChecked_with alt hcheck)


end Layouts

/-- A binding of parameters in `ghostRC (model primitives)` keeps the layouts: it writes only
locals (`StepsRel.bindParams` at `LayoutsKept`). -/
theorem LayoutsKept.bindParams {primitives : Primitives} {params : List (Param .impure)}
    {values : List Runtime.Value} {state bound : Runtime.State}
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound) :
    LayoutsKept state bound :=
  LayoutsKept.stepsRel.bindParams hbind

/-- `exec_layoutsKeptWith` at `layoutCheckedLets c l`: `exec_keeps` at `LayoutsKept`
(`LayoutsKept.stepsRel`), where `osetsChecked` accepts every code at the condition true. -/
theorem exec_layoutsKeptLets {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true) :
    layoutCheckedLets c l types code = true → LayoutsKept state final :=
  fun hcode => exec_keeps LayoutsKept.stepsRel hprims hcall hexec
    (fun j decl hj => ⟨hjoins j decl hj, osetsChecked_true _⟩) hcode (osetsChecked_true code)

/-- `exec_layoutsKept` at `layoutCheckedWith c`, for every condition `c` at the `cases`: the
proof does not look at the condition. For every program and every such code. -/
theorem exec_layoutsKeptWith {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {c : FVarId → List (Alt .impure) → Bool}
    {types : List (FVarId × Name)} (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedWith c types decl = true) :
    layoutCheckedWith c types code = true → LayoutsKept state final :=
  fun hcode => exec_layoutsKeptLets (l := fun d => untyped types d.fvarId) hprims hcall hexec
    (fun j decl hj => funLayoutCheckedWith_lets decl (hjoins j decl hj))
    (layoutCheckedWith_lets code hcode)

/-- A run of a code that `layoutChecked` accepts keeps the layouts, under primitives that keep
them and calls `R` that keep them, in every join environment whose join points
`funLayoutChecked` accepts: every step keeps them (as in `CasesFit.ofLayouts`), a jump binds
parameters (`LayoutsKept.bindParams`), and the check has no `setTag`. For every program and every
such code. -/
theorem exec_layoutsKept {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutChecked layouts types decl = true) :
    layoutChecked layouts types code = true → LayoutsKept state final := by
  intro hcode
  exact exec_layoutsKeptWith hprims hcall hexec
    (fun j decl h => funLayoutChecked_with decl (hjoins j decl h)) (layoutChecked_with code hcode)

/-- `closedCall_layoutsKept` when `layoutCheckedLets c l` accepts every body of `decls`, for every
condition `c` at the `cases` and `l` at the `let`s, at every external call relation `prim` whose
calls keep the layouts: `closedCall_keeps` at `LayoutsKept` (`LayoutsKept.stepsRel`). For every
program. -/
theorem closedCall_layoutsKeptLets {primitives : Primitives} {decls : List (Decl .impure)}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {types : List (FVarId × Name)} {prim : Source.CallRel (ghostRC (model primitives))}
    (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, prim f vs s s' v → LayoutsKept s s')
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutCheckedLets c l types body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls prim
      Source.Model.enter Source.Model.leave function values state state' value) :
    LayoutsKept state state' :=
  closedCall_keeps LayoutsKept.stepsRel hprims hcall
    (fun d hd body hval => ⟨hbodies d hd body hval, osetsChecked_true body⟩) h

/-- `closedCall_layoutsKept` when `layoutCheckedWith c` accepts every body of `decls`, for every
condition `c` at the `cases`. For every program. -/
theorem closedCall_layoutsKeptWith {primitives : Primitives} {decls : List (Decl .impure)}
    {c : FVarId → List (Alt .impure) → Bool} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutCheckedWith c types body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value) :
    LayoutsKept state state' :=
  closedCall_layoutsKeptLets hprims hcall
    (fun d hd body hval => layoutCheckedWith_lets body (hbodies d hd body hval)) h

/-- Every closed call of `decls` keeps the layouts, under primitives that keep them whose calls
keep them, when `layoutChecked` accepts every body of `decls`: by the induction of
`closedCall`, a body is entered and left with the heap of the call, and its run keeps the layouts
(`exec_layoutsKept`). For every program. -/
theorem closedCall_layoutsKept {primitives : Primitives} {decls : List (Decl .impure)}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsLayouts)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value) :
    LayoutsKept state state' :=
  closedCall_layoutsKeptWith hprims hcall
    (fun d hd body hval => layoutChecked_with body (hbodies d hd body hval)) h

/-- `OwningCall.closedJoinChecked` with the fit of the `cases` from the layouts of typed variables
instead of a condition on the alternatives: for every program `P` that the checker accepts with
`W`, whose bodies pass `joinShape`, `checkedCalls` at tables `joinParams` and `joinVars` for the
whole program and `layoutChecked layouts types` (`hlayout`), whose join points take as objects
only typed variables at a definite reference type, under primitives that keep the layouts whose
calls keep them, when the binding of the parameters of every declaration at values that fit them,
entered from a caller state at which the function and the values meet a condition `inv`, gives
`LayoutsHold layouts types` (`hentry`), `inv` implies `FieldsObjects` (`hinv`) and every body run
is a run under calls that meet `inv` from the states of `FieldsObjects` (`hrestrict`; at
`inv := fun _ _ => FieldsObjects` it is `Source.exec_mono`), the closed calls meet `OwningCall`
from the caller states of `inv` and return values of the kinds of their functions, at the jump facts
`TypedJump joinParams joinVars` and `LayoutsHold layouts types`: the code after the join points
and the code of every join point fit their `cases` (`CasesFit.and` of `CasesFit.ofCheckedCalls`
at the condition `True` and `CasesFit.ofLayouts`, the closed calls keeping the layouts by
`closedCall_layoutsKept`), and a jump binds the parameters of its join point as in
`OwningCall.closedJoinChecked`. For every program and every such body. -/
theorem OwningCall.closedJoinLayouts {primitives primitives' : Primitives}
    {pre : Name → List Runtime.Value → Prop} {P : Source.Program} {W : Witness}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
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
    (hobjects : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ decl ∈ joinDecls body, ∀ entry,
      ∀ x ∈ objects d ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
        ∃ ty, (x, ty) ∈ bodyVars decl.params.toList (joinVars decl.fvarId) ∧ refType ty = some true)
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hlayout : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    (hentry : ∀ d ∈ P.decls, ∀ values, ArgsTyped d.params.toList values → ∀ state bound,
      inv d.name values state →
      CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
        (Source.Model.enter state) = some bound → LayoutsHold layouts types bound)
    (hinv : ∀ function values state, inv function values state → FieldsObjects state)
    (hrestrict : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ values, ArgsTyped d.params.toList values →
      ∀ state bound result final, inv d.name values state →
        CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
          (Source.Model.enter state) = some bound →
        Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body
          (.returned result final) →
        Exec (Source.withCall (ghostRC (model primitives))
            fun function values state state' result => R function values state state' result ∧
              (FieldsObjects state → inv function values state)) .empty bound body
          (.returned result final))
    (function : Name) (values : List Runtime.Value) (hvalues : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => inv function values state ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result, inv function values state →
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
  have hkept : ∀ R : Source.CallRel (ghostRC (model primitives)),
      (∀ function values state state' result, R function values state state' result →
        Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
          Source.Model.enter Source.Model.leave function values state state' result) →
      ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s' :=
    fun _ hsub _ _ _ _ _ h => closedCall_layoutsKept hlayouts hcallKept hlayout (hsub _ _ _ _ _ h)
  refine OwningCall.closedJoinFields
    (jumps := fun j args s => TypedJump joinParams joinVars j args s ∧ LayoutsHold layouts types s)
    hcheck hnodup hnames hparamNames hshape htakes hlets hcalls hclass hprim hprimQ howned
    hborrowed hkeeps hprims hfields hcall hpre hchecked' ?_ ?_ hinv hrestrict function values
    hvalues htyped
  · intro R hsub d hd body hval values hargs state bound hstate hbind
    obtain ⟨-, htail, hetail⟩ := joinDecls_checked (hchecked d hd body hval) (everyAlt_true body)
    exact CasesFit.and (rt := Source.withCall (ghostRC (model primitives)) R)
      (fit₁ := fun _ _ _ => True) (fit₂ := AltValue) (fun _ _ _ _ h => h)
      (joinTail body) (jumps₁ := TypedJump joinParams joinVars)
      (jumps₂ := fun _ _ s => LayoutsHold layouts types s)
      (jumps := fun j args s => TypedJump joinParams joinVars j args s ∧
        LayoutsHold layouts types s) (fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
      (CasesFit.ofCheckedCalls (fit := fun _ _ _ => True) (fun _ _ _ _ => trivial) hkeeps hprims
        hfields (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ kind hkind _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).2 kind hkind)
        (fun _ _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).1) (joinTail body)
        (fun _ _ _ h => h) hetail htail bound (hargs.vars (hnames d hd) hbind)
        (((hinv _ _ _ hstate).ofHeap rfl : FieldsObjects (Source.Model.enter state)).bindParams
          hbind))
      (CasesFit.ofLayouts hlayouts hkeeps
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)) (hkept R hsub)
        (joinTail body) (fun _ _ _ h => h) (joinDecls_layoutChecked (hlayout d hd body hval)).2
        bound (hentry d hd values hargs state bound hstate hbind))
  · intro R hsub d hd body hval decl hdecl entry _ args before hjump
    obtain ⟨hdecls, -, -⟩ := joinDecls_checked (hchecked d hd body hval) (everyAlt_true body)
    obtain ⟨hfun, -⟩ := hdecls decl hdecl
    have hlfun := (joinDecls_layoutChecked (hlayout d hd body hval)).1 decl hdecl
    obtain ⟨⟨vars, hv, hf, hargs, hcover⟩, hheld⟩ := hjump
    refine ⟨fun values' after hev hbind => ?_, fun param arg hmem hnone value hev address => ?_⟩
    · obtain ⟨hv', hf', hb⟩ := jump_typed (primitives := primitives) (R := R) (args := ⟨args⟩) hv
        hf (by simp only [checkedCalls, Bool.and_eq_true]; exact ⟨hargs, hcover⟩) ⟨rfl, hfun⟩
        hev hbind
      refine ⟨fun x hx => ?_, fun j args s => TypedJump joinParams joinVars j args s ∧
        LayoutsHold layouts types s, ?_⟩
      · obtain ⟨ty, hmem, hty⟩ := hobjects d hd body hval decl hdecl entry x hx
        obtain ⟨value, hread, hfit⟩ := hv' x ty hmem
        rw [hty] at hfit
        obtain ⟨hobj, htag⟩ := hfit
        cases value with
        | heap address => exact ⟨address, hread⟩
        | tagged payload => exact absurd (htag payload rfl) (by decide)
        | scalar _ => exact hobj.elim
      · have hparams : decl.params.toList.all (fun param => untyped types param.fvarId) = true := by
          cases decl
          simp only [funLayoutChecked, Bool.and_eq_true] at hlfun
          exact hlfun.1
        exact CasesFit.and (rt := Source.withCall (ghostRC (model primitives)) R)
          (fit₁ := fun _ _ _ => True) (fit₂ := AltValue) (fun _ _ _ _ h => h)
          decl.value (jumps₁ := TypedJump joinParams joinVars)
          (jumps₂ := fun _ _ s => LayoutsHold layouts types s)
          (jumps := fun j args s => TypedJump joinParams joinVars j args s ∧
            LayoutsHold layouts types s) (fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
          (CasesFit.ofCheckedCalls (fit := fun _ _ _ => True) (fun _ _ _ _ => trivial) hkeeps
            hprims hfields (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
            (fun _ kind hkind _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).2 kind hkind)
            (fun _ _ _ _ _ h hf hs => (hR R hsub _ _ _ _ _ h hf hs).1) decl.value
            (fun _ _ _ h => h) (everyAlt_true _) hb after hv' hf')
          (CasesFit.ofLayouts hlayouts hkeeps
            (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h)) (hkept R hsub)
            decl.value (fun _ _ _ h => h) (layoutChecked_value hlfun) after
            (LayoutsHold.bindParams hparams hbind hheld))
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

/-- `ArgsLayouts layouts types params values state`: every value of `values` bound to a parameter
of `params` that has the name of a variable of `types` has, in `state`, the layout of the type of
that variable (`LayoutAt`). -/
def ArgsLayouts (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (params : List (Param .impure)) (values : List Runtime.Value) (state : Runtime.State) : Prop :=
  ∀ x typeName, (x, typeName) ∈ types → ∀ param value, (param, value) ∈ params.zip values →
    param.fvarId.name = x.name → LayoutAt layouts typeName state value

/-- `hentry` of `OwningCall.closedJoinLayouts` from the layouts of the arguments in the caller
state: binding parameters of distinct names at values of `ArgsLayouts` in the caller state,
entered for the call, gives `LayoutsHold layouts types`, since entering and binding keep the heap
and the next address (`LayoutsKept.bindParams`) and a variable of `types` is read only at a
parameter. For every program, every type and every such binding. -/
theorem LayoutsHold.ofArgsLayouts {primitives : Primitives}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
    {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State}
    (hnames : (params.map (·.fvarId.name)).Nodup)
    (h : ArgsLayouts layouts types params values state)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter state) = some bound) :
    LayoutsHold layouts types bound := by
  intro x typeName value hmem hread
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values _).symm.trans hbind
  rcases CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_read_eq_some hbind' hread
    with ⟨param, hparam, hname⟩ | henter
  · have hx : param.fvarId = x := by
      obtain ⟨n⟩ := x
      exact congrArg FVarId.mk hname
    obtain ⟨argument, hzip⟩ :=
      CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq
        (bindParams_length_eq_of_some hbind') hparam
    have hread' := CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip
      hnames hbind' hzip
    rw [hx, hread] at hread'
    obtain rfl := Option.some.inj hread'
    have hkept : LayoutsKept state bound :=
      (LayoutsKept.ofHeap rfl (Nat.le_refl _) : LayoutsKept state (Source.Model.enter state)).trans
        (LayoutsKept.bindParams hbind)
    exact LayoutAt.kept hkept (h x typeName hmem param _ hzip hname)
  · simp [Source.Model.enter, State.read] at henter

/-- `ArgsLayouts` at variables of types that are not references: values that fit their
parameters (`ArgsTyped`) have the layouts of `types` in every state when every parameter named by
a variable of `types` has a type that is not a reference (`refType`, `htypes`) and the layouts of
every type of `types` have a constructor without fields at every tag (`hscalar`, a `u8` of a
`Bool` or an enumeration): such a value is no heap reference, which is the layout of a
constructor without fields. For every program and every state. -/
theorem ArgsLayouts.ofScalar {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {params : List (Param .impure)}
    {values : List Runtime.Value} {state : Runtime.State}
    (hscalar : ∀ x typeName, (x, typeName) ∈ types → ∀ tag,
      ∃ info, layouts typeName tag = some info ∧ info.isRef = false)
    (htypes : ∀ x typeName, (x, typeName) ∈ types → ∀ param ∈ params,
      param.fvarId.name = x.name → refType param.type = none)
    (h : ArgsTyped params values) : ArgsLayouts layouts types params values state := by
  intro x typeName hmem param value hzip hname
  have hfit := h.2 param value hzip
  have hfit' : ∀ address, value ≠ .heap address := by
    revert hfit
    rw [htypes x typeName hmem param (List.of_mem_zip hzip).1 hname]
    exact id
  refine ⟨fun address heq => absurd heq (hfit' address), fun tag _ => ?_⟩
  obtain ⟨info, hinfo, href⟩ := hscalar x typeName hmem tag
  refine ⟨info, hinfo, ?_⟩
  simp only [href, Bool.false_eq_true, ↓reduceIte]
  exact hfit'

/-- `argsLayoutTyped types calleeTypes params args`: a decidable check that the argument of every
parameter that `calleeTypes` types (by the name of the parameter) is a variable whose first entry
in `types` has the same type. -/
def argsLayoutTyped (types calleeTypes : List (FVarId × Name)) (params : List (Param .impure))
    (args : List (Arg .impure)) : Bool :=
  (params.zip args).all fun entry => calleeTypes.all fun typed =>
    entry.1.fvarId.name != typed.1.name || match entry.2 with
      | .fvar x => (types.find? (·.1 == x)).any (·.2 == typed.2)
      | _ => false

/-- The layouts of the arguments of a call (`ArgsLayouts`, the premise of
`LayoutsHold.ofArgsLayouts`) at the call site: in a caller state where the variables of `types`
have their layouts (`LayoutsHold`), the values of arguments that `argsLayoutTyped` accepts have
the layouts of the types of their parameters in `calleeTypes`. For every program, every call and
every state. -/
theorem ArgsLayouts.ofEvalArgs {primitives : Primitives} {layouts : Name → Nat → Option CtorInfo}
    {types calleeTypes : List (FVarId × Name)} {state : Runtime.State}
    (hheld : LayoutsHold layouts types state) :
    ∀ {params : List (Param .impure)} {args : List (Arg .impure)}
      {values : List (ghostRC (model primitives)).Value},
      argsLayoutTyped types calleeTypes params args = true →
      EvalArgs (ghostRC (model primitives)) state args values →
      ArgsLayouts layouts calleeTypes params values state := by
  intro params args values hcheck hev
  induction hev generalizing params with
  | nil => intro _ _ _ _ _ hzip; cases (List.of_mem_zip hzip).2
  | @cons a v as vs ha _ ih =>
      cases params with
      | nil => intro _ _ _ _ _ hzip; cases (List.of_mem_zip hzip).1
      | cons p ps =>
          simp only [argsLayoutTyped, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hcheck
          intro x typeName hmem param value hzip
          rcases List.mem_cons.mp
            (show (param, value) ∈ (p, (v : Runtime.Value)) :: ps.zip vs from hzip) with heq | hzip
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            intro hname
            have h := List.all_eq_true.mp hcheck.1 (x, typeName) hmem
            simp only [hname, bne_self_eq_false, Bool.false_or] at h
            cases a with
            | erased => simp at h
            | type _ hpu => cases hpu
            | fvar y =>
                simp only [Option.any_eq_true, beq_iff_eq] at h
                obtain ⟨⟨z, typeName'⟩, hfind, rfl⟩ := h
                have hkey : z = y := by simpa using List.find?_some hfind
                subst hkey
                exact hheld _ _ _ (List.mem_of_find?_eq_some hfind) ha.fvar_read
          · exact ih hcheck.2 x typeName hmem param value hzip

/-- An evaluation of arguments under a call relation `c` is one in `rt`: it reads only
variables. -/
theorem EvalArgs.ofWithCall {rt : RuntimeModel} {c : Source.CallRel rt} {state : rt.State} :
    ∀ {args : List (Arg .impure)} {values : List rt.Value},
      EvalArgs (Source.withCall rt c) state args values → EvalArgs rt state args values
  | _, _, .nil => .nil
  | _, _, .cons .erased rest => .cons .erased (EvalArgs.ofWithCall rest)
  | _, _, .cons (.fvar h) rest => .cons (.fvar h) (EvalArgs.ofWithCall rest)

/-- `CallLayouts layouts types decls function values state`: the values `values` have, in the
caller state `state`, the layouts of the types of the parameters of every declaration of `decls`
named `function` (`ArgsLayouts`). -/
def CallLayouts (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (decls : List (Decl .impure)) (function : Name) (values : List Runtime.Value)
    (state : Runtime.State) : Prop :=
  ∀ d ∈ decls, d.name = function → ArgsLayouts layouts types d.params.toList values state

/-- `CallsLayoutTyped types decls d`: every full application `f args` of the `let` `d` passes
`argsLayoutTyped` at the parameters of every declaration of `decls` named `f`. -/
def CallsLayoutTyped (types : List (FVarId × Name)) (decls : List (Decl .impure))
    (d : LetDecl .impure) : Prop :=
  ∀ f args, d.value = .fap f args → ∀ decl ∈ decls, decl.name = f →
    argsLayoutTyped types types decl.params.toList args.toList = true

/-- `exec_layoutsRestrictWith` at `layoutCheckedLets c l`, for every condition `l` at the `let`s
whose written values keep `LayoutsHold` (`hwrite`, from the state before the `let` and its
`CallsLayoutTyped`): a run of a code that `layoutCheckedLets`
accepts and whose calls pass `CallsLayoutTyped`, from a state of `LayoutsHold`, is a run under the
calls of `R` at values with `CallLayouts` in the caller state: `exec_stepsRestrict` at
`LayoutsHold.steps` (every object store) and `LayoutsHold.ofLet`, with the calls of `CallLayouts`
by `ArgsLayouts.ofEvalArgs`. For every program and every such code. -/
theorem exec_layoutsRestrictLets {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
      CallsLayoutTyped types decls d →
      EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      LayoutsHold layouts types s → LayoutsHold layouts types s' →
      LayoutsHold layouts types (s'.write d.fvarId v))
    {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
      LetsHold (CallsLayoutTyped types decls) decl.value) :
    layoutCheckedLets c l types code = true → LetsHold (CallsLayoutTyped types decls) code →
      LayoutsHold layouts types state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) joins state
        code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  fun hcode hlets => exec_stepsRestrict (Q := CallLayouts layouts types decls) LayoutsHold.steps
    (fun d _ _ _ hl hp hev h => hwrite d hl hp hev h
      (LayoutsHold.ofLet hprims hkeeps hlocals hcall hev h))
    (fun _ f args _ _ hp hfap hev h decl hd hname =>
      ArgsLayouts.ofEvalArgs h (hp f args hfap decl hd hname) (EvalArgs.ofWithCall hev))
    hexec (fun j decl hj => ⟨(hjoins j decl hj).1, (hjoins j decl hj).2, osetsChecked_true _⟩)
    hcode hlets (osetsChecked_true code)

/-- `exec_layoutsRestrict` at `layoutCheckedWith c`, for every condition `c` at the `cases`: the
proof does not look at the condition. For every program and every such code. -/
theorem exec_layoutsRestrictWith {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {c : FVarId → List (Alt .impure) → Bool}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedWith c types decl = true ∧
      LetsHold (CallsLayoutTyped types decls) decl.value) :
    layoutCheckedWith c types code = true → LetsHold (CallsLayoutTyped types decls) code →
      LayoutsHold layouts types state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) joins state
        code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  fun hcode => exec_layoutsRestrictLets (l := fun d => untyped types d.fvarId) hprims hkeeps
    hlocals hcall (fun _ _ _ _ huntyped _ _ _ hwritten => LayoutsHold.write huntyped hwritten) hexec
    (fun j decl hj => (hjoins j decl hj).imp_left (funLayoutCheckedWith_lets decl))
    (layoutCheckedWith_lets code hcode)

/-- `ResultLayouts layouts results R`: every call of `R` of a function `f` with a result type
`results f = some typeName` returns a value with the layout of `layouts typeName` in the state
after the call. -/
def ResultLayouts {primitives : Primitives} (layouts : Name → Nat → Option CtorInfo)
    (results : Name → Option Name) (R : Source.CallRel (ghostRC (model primitives))) : Prop :=
  ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → ∀ typeName, results f = some typeName →
    LayoutAt layouts typeName s' v

/-- `CallResultLayouts layouts types decls results R`: `ResultLayouts` at the calls of `R` at
arguments with `CallLayouts` in the caller state. -/
def CallResultLayouts {primitives : Primitives} (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) (decls : List (Decl .impure)) (results : Name → Option Name)
    (R : Source.CallRel (ghostRC (model primitives))) : Prop :=
  ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → CallLayouts layouts types decls f vs s →
    ∀ typeName, results f = some typeName → LayoutAt layouts typeName s' v

/-- `letResultTyped results types d`: every variable of `types` with the name of the variable of
the `let` `d` has the type `results f` of a function `f` that `d` applies fully. -/
def letResultTyped (results : Name → Option Name) (types : List (FVarId × Name))
    (d : LetDecl .impure) : Bool :=
  types.all fun entry => entry.1.name != d.fvarId.name || match d.value with
    | .fap f _ => results f == some entry.2
    | _ => false

/-- A write keeps a property `P typeName state value` of the values of the variables of `types`
that survives the write (`hkeep`) when the written value has it at every type of a variable of
`types` with the name of the written variable. For every property and every state:
`LayoutsHold.writeTyped` is its instance at `LayoutAt`. -/
theorem readsWrite {P : Name → Runtime.State → Runtime.Value → Prop}
    {types : List (FVarId × Name)} {state : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hkeep : ∀ typeName v, P typeName state v → P typeName (state.write x value) v)
    (hx : ∀ y typeName, (y, typeName) ∈ types → y.name = x.name → P typeName state value)
    (h : ∀ y typeName v, (y, typeName) ∈ types → state.read y = some v → P typeName state v) :
    ∀ y typeName v, (y, typeName) ∈ types → (state.write x value).read y = some v →
      P typeName (state.write x value) v := by
  intro y typeName v hmem hread
  by_cases hy : y.name = x.name
  · simp only [State.read_write, hy, ↓reduceIte, Option.some.injEq] at hread
    subst hread
    exact hkeep _ _ (hx y typeName hmem hy)
  · rw [State.read_write_of_name_ne _ _ _ _ hy] at hread
    exact hkeep _ _ (h y typeName v hmem hread)

/-- A write keeps `LayoutsHold` when the written value has, in the state written, the layout of
every type of a variable of `types` with the name of the written variable. -/
theorem LayoutsHold.writeTyped {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state : Runtime.State} {x : FVarId} {value : Runtime.Value}
    (hx : ∀ y typeName, (y, typeName) ∈ types → y.name = x.name →
      LayoutAt layouts typeName state value)
    (h : LayoutsHold layouts types state) : LayoutsHold layouts types (state.write x value) :=
  readsWrite (P := LayoutAt layouts) (fun _ _ => LayoutAt.kept (LayoutsKept.ofHeap rfl
    (Nat.le_refl _))) hx h

/-- The write of a `let` that `letResultTyped` accepts and whose calls pass `CallsLayoutTyped`
keeps `LayoutsHold` at calls whose results have the layouts of `results` at arguments with
`CallLayouts` (`CallResultLayouts`): a variable of `types` with the name of the written variable
reads the result of a full application of a function `f`, with the layout of `results f`, since
the arguments have `CallLayouts` (`ArgsLayouts.ofEvalArgs` from `LayoutsHold` before the `let`);
every other variable reads as before (`LayoutsHold.writeTyped`). This is `hwrite` of
`exec_layoutsRestrictLets` and `exec_returnLayout` at `letResultTyped results types`. For every
`let`. -/
theorem LayoutsHold.writeCallResult {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {results : Name → Option Name} {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hres : CallResultLayouts layouts types decls results R) (d : LetDecl .impure)
    {s s' : Runtime.State} {v : Runtime.Value}
    (hd : letResultTyped results types d = true) (hcalls : CallsLayoutTyped types decls d)
    (hv : EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v)
    (hpre : LayoutsHold layouts types s) (h : LayoutsHold layouts types s') :
    LayoutsHold layouts types (s'.write d.fvarId v) := by
  refine LayoutsHold.writeTyped (fun y typeName hmem hy => ?_) h
  have hentry := List.all_eq_true.mp hd _ hmem
  simp only [hy, bne_self_eq_false, Bool.false_or] at hentry
  generalize hval : d.value = val at hv hentry
  cases val
  case fap =>
    obtain ⟨_, hargs, hcall⟩ := Source.evalLet_fap_inv hv
    exact hres _ _ _ _ _ hcall (fun decl hdecl hname => ArgsLayouts.ofEvalArgs hpre
      (hcalls _ _ hval decl hdecl hname) (EvalArgs.ofWithCall hargs)) typeName
      (beq_iff_eq.mp hentry)
  all_goals simp at hentry

/-- `exec_layoutsRestrictLets` at `letResultTyped results types`: the `let`s may bind variables of
`types` that are results of full applications of functions `f` of the result types `results f`,
at calls of `R` whose results have those layouts at arguments with `CallLayouts`
(`CallResultLayouts`, by `LayoutsHold.writeCallResult`).
For every program and every such code. -/
theorem exec_layoutsRestrictResults {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {c : FVarId → List (Alt .impure) → Bool} {results : Name → Option Name}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (hres : CallResultLayouts layouts types decls results R) {joins : JoinEnv}
    {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl →
      funLayoutCheckedLets c (letResultTyped results types) types decl = true ∧
        LetsHold (CallsLayoutTyped types decls) decl.value) :
    layoutCheckedLets c (letResultTyped results types) types code = true →
      LetsHold (CallsLayoutTyped types decls) code → LayoutsHold layouts types state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) joins state
        code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  exec_layoutsRestrictLets hprims hkeeps hlocals hcall (LayoutsHold.writeCallResult hres) hexec
    hjoins

/-- A run of a code that `layoutChecked` accepts and whose calls pass `CallsLayoutTyped`
(`LetsHold`), from a state of `LayoutsHold`, is a run under the calls of `R` at values with
`CallLayouts` in the caller state, under primitives that keep the layouts and the locals and calls
`R` that keep both, in every join environment whose join points pass both checks: every step keeps
`LayoutsHold` (as in `CasesFit.ofLayouts`), so at every call `ArgsLayouts.ofEvalArgs` gives
`CallLayouts` (`evalLet_restrict`). For every program and every such code. -/
theorem exec_layoutsRestrict {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl → funLayoutChecked layouts types decl = true ∧
      LetsHold (CallsLayoutTyped types decls) decl.value) :
    layoutChecked layouts types code = true → LetsHold (CallsLayoutTyped types decls) code →
      LayoutsHold layouts types state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) joins state
        code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) := by
  intro hcode hlets hheld
  exact exec_layoutsRestrictWith hprims hkeeps hlocals hcall hexec
    (fun j decl h => ⟨funLayoutChecked_with decl (hjoins j decl h).1, (hjoins j decl h).2⟩)
    (layoutChecked_with code hcode) hlets hheld

/-- `exec_layoutsRestrict` at the body of a declaration entered from a caller state at values
with `ArgsLayouts` (`LayoutsHold.ofArgsLayouts`): the body run of a closed call whose arguments
have their layouts is a run under calls whose arguments have theirs. For every program and every
such body. -/
theorem exec_bodyLayouts {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {decls : List (Decl .impure)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State}
    {body : Code .impure} {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hnames : (params.map (·.fvarId.name)).Nodup)
    (hargs : ArgsLayouts layouts types params values state)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values
      (Source.Model.enter state) = some bound)
    (hcheck : layoutChecked layouts types body = true)
    (hlets : LetsHold (CallsLayoutTyped types decls) body)
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) .empty bound body res) :
    Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
        fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types decls f vs s) .empty bound
      body (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  exec_layoutsRestrict hprims hkeeps hlocals hcall hexec (fun _ _ h => by simp [JoinEnv.empty] at h)
    hcheck hlets (LayoutsHold.ofArgsLayouts hnames hargs hbind)

/-- `OwningCall.closedJoinLayouts` at the joint condition `FieldsObjects` and `CallLayouts` of the
caller state and the arguments: for every program `P` as in `OwningCall.closedJoinLayouts` whose
calls of its declarations pass `CallsLayoutTyped` (`hcallsTyped`), the closed calls from a caller
state of `FieldsObjects` at arguments with the layouts of the types of the callee's parameters
(`CallLayouts`) meet `OwningCall` and return values of the kinds of their functions, with no
premise on the binding of the parameters: `LayoutsHold.ofArgsLayouts` gives the layouts at the
entry of every body and `exec_bodyLayouts` the run of every body under calls that meet the joint
condition again. For every program and every such body, at every type of the parameters. -/
theorem OwningCall.closedJoinCallLayouts {primitives primitives' : Primitives}
    {pre : Name → List Runtime.Value → Prop} {P : Source.Program} {W : Witness}
    {scalar tagged : Name → Bool} {lets : LetValue .impure → Bool}
    {calls : Name → Option CallClass} {objects : Decl .impure → Join → List FVarId}
    {pending : Decl .impure → List FVarId} {names : Decl .impure → List Name}
    {owned borrowed : Name → List Runtime.Value → List Runtime.Value}
    {joinParams : FVarId → List (Param .impure)} {joinVars : FVarId → List (FVarId × Expr)}
    {layouts : Name → Nat → Option CtorInfo} {types : List (FVarId × Name)}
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
    (hobjects : ∀ d ∈ P.decls, ∀ body, d.value = .code body → ∀ decl ∈ joinDecls body, ∀ entry,
      ∀ x ∈ objects d ⟨decl.params.toList, (paramState d.params.toList).map (·.1), entry⟩,
        ∃ ty, (x, ty) ∈ bodyVars decl.params.toList (joinVars decl.fvarId) ∧ refType ty = some true)
    (hlayouts : primitives.KeepsLayouts)
    (hcallKept : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hlayout : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      layoutChecked layouts types body = true)
    (hcallsTyped : ∀ d ∈ P.decls, ∀ body, d.value = .code body →
      LetsHold (CallsLayoutTyped types P.decls) body)
    (function : Name) (values : List Runtime.Value) (hvalues : pre function values)
    (htyped : ∀ d ∈ P.decls, d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { primitives with
        call := fun function values state state' result => (FieldsObjects state ∧
          CallLayouts layouts types P.decls function values state) ∧
          Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
            Source.Model.enter Source.Model.leave function values state state' result }
      (closedCounted P.decls primitives') function values (owned function values)
        (borrowed function values) ∧
    ∀ state state' result,
      FieldsObjects state ∧ CallLayouts layouts types P.decls function values state →
      Source.closedCall (rt := ghostRC (model primitives)) P.decls primitives.call
        Source.Model.enter Source.Model.leave function values state state' result →
      KindResults { program := P, witness := W, entries := [] } calls scalar tagged function values
        state state' result :=
  OwningCall.closedJoinLayouts
    (inv := fun f vs s => FieldsObjects s ∧ CallLayouts layouts types P.decls f vs s) hcheck hnodup
    hnames hparamNames hshape htakes hlets hcalls hclass hprim hprimQ howned hborrowed hkeeps hprims
    hfields hcall hpre hchecked hobjects hlayouts hcallKept hlayout
    (fun d hd _ _ _ _ hs hbind => LayoutsHold.ofArgsLayouts (hnames d hd) (hs.2 d hd rfl) hbind)
    (fun _ _ _ h => h.1)
    (fun R hsub d hd body hval _ _ _ _ _ _ hs hbind hexec => Source.exec_mono
      (rt := Source.withCall (Source.withCall (ghostRC (model primitives)) R)
        fun f vs s s' v => R f vs s s' v ∧ CallLayouts layouts types P.decls f vs s)
      (fun _ _ _ _ _ h => ⟨h.1, fun hf => ⟨hf, h.2⟩⟩)
      (exec_bodyLayouts hlayouts hkeeps
        (fun _ _ _ _ _ h => closedCall_keepsLocals hkeeps (hsub _ _ _ _ _ h))
        (fun _ _ _ _ _ h => closedCall_layoutsKept hlayouts hcallKept hlayout (hsub _ _ _ _ _ h))
        (hnames d hd) (hs.2 d hd rfl) hbind (hlayout d hd body hval) (hcallsTyped d hd body hval)
        hexec))
    function values hvalues htyped

/-- `typedAt types typeName x`: some variable of `types` with the name of `x` has the type
`typeName`. -/
def typedAt (types : List (FVarId × Name)) (typeName : Name) (x : FVarId) : Bool :=
  types.any fun entry => entry.1.name == x.name && entry.2 == typeName

mutual
/-- `returnTyped types typeName code`: every `return x` of `code`, and of its join points and
alternatives, returns a variable `x` of `types` of the type `typeName` (`typedAt`). -/
def returnTyped (types : List (FVarId × Name)) (typeName : Name) : Code .impure → Bool
  | .let _ k => returnTyped types typeName k
  | .fun _ _ _ => true
  | .jp d k => funReturnTyped types typeName d && returnTyped types typeName k
  | .jmp _ _ => true
  | .cases cs => casesReturnTyped types typeName cs
  | .return x => typedAt types typeName x
  | .unreach _ => true
  | .oset _ _ _ k _ => returnTyped types typeName k
  | .uset _ _ _ k _ => returnTyped types typeName k
  | .sset _ _ _ _ _ k _ => returnTyped types typeName k
  | .setTag _ _ k _ => returnTyped types typeName k
  | .inc _ _ _ _ k _ => returnTyped types typeName k
  | .dec _ _ _ _ _ k _ => returnTyped types typeName k
  | .del _ k _ => returnTyped types typeName k
  termination_by structural code => code
/-- `returnTyped` of the code of a join point. -/
def funReturnTyped (types : List (FVarId × Name)) (typeName : Name) : FunDecl .impure → Bool
  | .mk _ _ _ _ b => returnTyped types typeName b
  termination_by structural decl => decl
/-- `returnTyped` of every alternative of a `cases`. -/
def casesReturnTyped (types : List (FVarId × Name)) (typeName : Name) : Cases .impure → Bool
  | .mk _ _ _ alts => altsReturnTyped types typeName alts
  termination_by structural cs => cs
/-- `returnTyped` of the alternatives in an array. -/
def altsReturnTyped (types : List (FVarId × Name)) (typeName : Name) :
    Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListReturnTyped types typeName alts
  termination_by structural alts => alts
/-- `returnTyped` of the alternatives in a list. -/
def altListReturnTyped (types : List (FVarId × Name)) (typeName : Name) :
    List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altReturnTyped types typeName a && altListReturnTyped types typeName alts
  termination_by structural alts => alts
/-- `returnTyped` of the code of an alternative. -/
def altReturnTyped (types : List (FVarId × Name)) (typeName : Name) : Alt .impure → Bool
  | .alt _ _ k _ => returnTyped types typeName k
  | .ctorAlt _ k _ => returnTyped types typeName k
  | .default k => returnTyped types typeName k
  termination_by structural alt => alt
end

/-- `returnTyped` of a `cases` gives it of the code of every alternative. -/
theorem casesReturnTyped_alt {types : List (FVarId × Name)} {typeName : Name}
    {cs : Cases .impure} (h : casesReturnTyped types typeName cs = true) :
    ∀ alt ∈ cs.alts.toList, returnTyped types typeName alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  intro alt hmem
  simp only [casesReturnTyped, altsReturnTyped] at h
  induction alts with
  | nil => nomatch hmem
  | cons a alts ih =>
      have hcons := (Bool.and_eq_true _ _).mp h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> exact hcons.1
      · exact ih hcons.2 hmem

/-- **A run returns a typed variable**: a run of a code that `returnTyped types typeName` accepts
(also at the code of every join point of `joins`) returns, in its final state, the value of a
variable `x` with `(x, typeName) ∈ types`. For every runtime model, every program and every such
code. -/
theorem exec_returnRead {rt : RuntimeModel} {types : List (FVarId × Name)} {typeName : Name}
    {joins : JoinEnv} {code : Code .impure} {state final : rt.State} {value : rt.Value}
    (hexec : Exec rt joins state code (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funReturnTyped types typeName decl = true) :
    returnTyped types typeName code = true →
      ∃ x, (x, typeName) ∈ types ∧ rt.read final x = some value := by
  generalize hres : ExecResult.returned value final = res at hexec
  induction hexec with
  | letStep _ _ ih =>
      intro hret
      simp only [returnTyped] at hret
      exact ih hjoins hres hret
  | joinPoint _ ih =>
      intro hret
      simp only [returnTyped, Bool.and_eq_true] at hret
      refine ih (fun j decl hj => ?_) hres hret.2
      simp only [JoinEnv.insert] at hj
      split at hj
      · cases hj
        exact hret.1
      · exact hjoins j decl hj
  | jump hj _ _ _ ih =>
      intro _
      have hvalue : ∀ decl : FunDecl .impure, funReturnTyped types typeName decl = true →
          returnTyped types typeName decl.value = true := by
        intro decl h
        cases decl
        exact h
      exact ih hjoins hres (hvalue _ (hjoins _ _ hj))
  | cases _ _ hs _ ih =>
      intro hret
      simp only [returnTyped] at hret
      obtain ⟨alt, hmem, rfl⟩ := selectAlt?_mem hs
      exact ih hjoins hres (casesReturnTyped_alt hret alt hmem)
  | «return» hv =>
      intro hret
      injection hres with hvalue hfinal
      subst hvalue hfinal
      simp only [returnTyped, typedAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hret
      obtain ⟨⟨y, T⟩, hmem, hname, rfl⟩ := hret
      obtain ⟨_⟩ := y
      cases hname
      exact ⟨_, hmem, hv⟩
  | unreachable => cases hres
  | objectSet _ _ _ _ ih | usizeSet _ _ _ _ ih | scalarSet _ _ _ _ ih | setTag _ _ _ ih
    | increment _ _ _ ih | decrement _ _ _ ih | delete _ _ _ ih =>
      intro hret
      simp only [returnTyped] at hret
      exact ih hjoins hres hret

/-- A run of a code that `layoutCheckedLets c l` and `returnTyped types typeName` accept, from a
state of `LayoutsHold`, returns a value with the layout of `typeName`: every step keeps
`LayoutsHold` (`exec_stepsKeep` at `LayoutsHold.steps`; the `let`s by `hwrite`, from the state
before the `let` and its `LetsHold P`), and the returned variable is a variable of `types` of that
type (`exec_returnRead`). For every program and every such code. -/
theorem exec_returnLayout {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {layouts : Name → Nat → Option CtorInfo}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {P : LetDecl .impure → Prop} {types : List (FVarId × Name)} {typeName : Name}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hlocals : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → s'.locals = s.locals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → LayoutsKept s s')
    (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
      P d → EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      LayoutsHold layouts types s → LayoutsHold layouts types s' →
      LayoutsHold layouts types (s'.write d.fvarId v))
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
      FunLetsHold P decl ∧ funReturnTyped types typeName decl = true) :
    layoutCheckedLets c l types code = true → LetsHold P code →
      returnTyped types typeName code = true → LayoutsHold layouts types state →
      LayoutAt layouts typeName final value :=
  fun hcode hlets hret hheld =>
    have ⟨_, hmem, hread⟩ := exec_returnRead hexec (fun j decl hj => (hjoins j decl hj).2.2) hret
    exec_stepsKeep (P := P) LayoutsHold.steps
      (fun d _ _ _ hl hP hv h => hwrite d hl hP hv h (LayoutsHold.ofLocals
        (evalLet_layoutsKept hprims (fun _ _ _ _ _ _ _ h => hcall _ _ _ _ _ h) hv)
        (evalLet_locals hkeeps hlocals hv) h))
      hexec (fun j decl hj => ⟨(hjoins j decl hj).1, FunLetsHold.value (hjoins j decl hj).2.1,
        osetsChecked_true _⟩) hcode hlets (osetsChecked_true code) hheld _ _ _ hmem hread

/-- `LayoutCall primitives layouts types decls results`: the calls that keep the layouts and the
locals and, at arguments with `CallLayouts`, return a value with the layout of the result type
`results f` of the function `f`. -/
def LayoutCall (primitives : Primitives) (layouts : Name → Nat → Option CtorInfo)
    (types : List (FVarId × Name)) (decls : List (Decl .impure)) (results : Name → Option Name) :
    Source.CallRel (ghostRC (model primitives)) :=
  fun f vs (s s' : Runtime.State) v => LayoutsKept s s' ∧ s'.locals = s.locals ∧
    (CallLayouts layouts types decls f vs s → ∀ typeName, results f = some typeName →
      LayoutAt layouts typeName s' v)

/-- Every closed call of `decls` at arguments with `CallLayouts` of a function `f` with a result
type `results f` returns a value with the layout of that type, when every body of `decls` passes
`layoutCheckedLets c l`, `CallsLayoutTyped` and, at a result type, `returnTyped`, and its
parameters have distinct names, at every condition `l` of the `let`s whose writes keep
`LayoutsHold` under every call relation of `CallResultLayouts` (`hwrite`); under primitives that
keep the layouts and the locals and whose results have the layouts of `results`. By the
induction of `closedCall` (the motive: the call keeps the layouts and the locals, and returns the
layout at arguments with `CallLayouts`): a body starts at `LayoutsHold`
(`LayoutsHold.ofArgsLayouts`) and returns a typed variable (`exec_returnLayout`). For every
program. -/
theorem closedCall_letLayouts {primitives : Primitives} {decls : List (Decl .impure)}
    {layouts : Name → Nat → Option CtorInfo} {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} {results : Name → Option Name} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hprimres : ResultLayouts (primitives := primitives) layouts results primitives.call)
    (hwrite : ∀ R : Source.CallRel (ghostRC (model primitives)),
      CallResultLayouts layouts types decls results R →
      ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
        CallsLayoutTyped types decls d →
        EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
        LayoutsHold layouts types s → LayoutsHold layouts types s' →
        LayoutsHold layouts types (s'.write d.fvarId v))
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      (d.params.toList.map (·.fvarId.name)).Nodup ∧
        layoutCheckedLets c l types body = true ∧
        LetsHold (CallsLayoutTyped types decls) body ∧
        ∀ typeName, results d.name = some typeName → returnTyped types typeName body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value)
    (hargs : CallLayouts layouts types decls function values state) :
    ∀ typeName, results function = some typeName → LayoutAt layouts typeName state' value :=
  (h (LayoutCall primitives layouts types decls results)
    (fun _ _ _ _ _ hp => ⟨hcall _ _ _ _ _ hp, hkeeps.call hp, fun _ => hprimres _ _ _ _ _ hp⟩)
    fun d hd body hval _ _ _ _ s₁ hbind hexec => by
      obtain ⟨hnames, hcode, hlets, hret⟩ := hbodies d hd body hval
      refine ⟨((LayoutsKept.bindParams hbind).trans
        (exec_layoutsKeptLets (R := LayoutCall primitives layouts types decls results) hprims
          (fun _ _ _ _ _ h => h.1) hexec
          (fun _ _ h => by simp [JoinEnv.empty] at h) hcode)).trans
        (LayoutsKept.ofHeap rfl (Nat.le_refl _)), rfl, fun hcl typeName htype => ?_⟩
      have hlayout := exec_returnLayout (R := LayoutCall primitives layouts types decls results)
        hprims hkeeps (fun _ _ _ _ _ h => h.2.1) (fun _ _ _ _ _ h => h.1)
        (hwrite _ fun _ _ _ _ _ h => h.2.2) hexec
        (fun _ _ h => by simp [JoinEnv.empty] at h) hcode hlets (hret typeName htype)
        (LayoutsHold.ofArgsLayouts hnames (hcl d hd rfl) hbind)
      exact LayoutAt.kept (LayoutsKept.ofHeap (state := s₁) rfl (Nat.le_refl _)) hlayout).2.2 hargs

/-- Every closed call of `decls` at arguments with `CallLayouts` of a function `f` with a result
type `results f` returns a value with the layout of that type, when every body of `decls` passes
`layoutCheckedLets c (letResultTyped results types)`, `CallsLayoutTyped` and, at a result type,
`returnTyped`, and its parameters have distinct names; under primitives that keep the layouts and
the locals and whose results have the layouts of `results`. `closedCall_letLayouts` at
`letResultTyped results types`, whose writes keep `LayoutsHold` by
`LayoutsHold.writeCallResult`. For every program. -/
theorem closedCall_resultLayouts {primitives : Primitives} {decls : List (Decl .impure)}
    {layouts : Name → Nat → Option CtorInfo} {c : FVarId → List (Alt .impure) → Bool}
    {results : Name → Option Name} {types : List (FVarId × Name)}
    (hprims : primitives.KeepsLayouts) (hkeeps : primitives.KeepsLocals)
    (hcall : ∀ f vs (s s' : Runtime.State) v, primitives.call f vs s s' v → LayoutsKept s s')
    (hprimres : ResultLayouts (primitives := primitives) layouts results primitives.call)
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      (d.params.toList.map (·.fvarId.name)).Nodup ∧
        layoutCheckedLets c (letResultTyped results types) types body = true ∧
        LetsHold (CallsLayoutTyped types decls) body ∧
        ∀ typeName, results d.name = some typeName → returnTyped types typeName body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls primitives.call
      Source.Model.enter Source.Model.leave function values state state' value)
    (hargs : CallLayouts layouts types decls function values state) :
    ∀ typeName, results function = some typeName → LayoutAt layouts typeName state' value :=
  closedCall_letLayouts hprims hkeeps hcall hprimres
    (fun _ hres => LayoutsHold.writeCallResult hres) hbodies h hargs

end CertiLean.Source.Ownership.Invariant
