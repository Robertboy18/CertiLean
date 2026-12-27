/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Assume
public import CertiLean.Source.Ownership.TreeFacts

/-!
# Assumed constructors at the calls of a program

For a program that the checker accepts with constructors assumed of the parameters of its
declarations (`Ownership.check P W ctors`), `OwningCall.closedChecked` takes the premise that the
values bound to the parameters at every call point to cells of these constructors
(`AssumedCtors`). This module states that premise over the arguments and the caller state of the
calls (`CtorsFit`) and proves, for every program, declaration, call and primitive set:

* `AssumedCtors.ofBind`: `CtorsFit` at a call gives `AssumedCtors` of the state that binds the
  parameters of the callee to the arguments, the premise of `OwningCall.closedChecked`;
* `ctorsFit_nil`: `CtorsFit` holds when no constructor is assumed;
* `Values.ctorAt_logical`: at a call, the value of an argument whose record knows a constructor
  at a reference layout is a cell of it in the caller state, as `CtorsFit` asks, under `Values`
  and `Rel` while the counted cell is present;
* `Values.ctorAt_args`: the same for every argument of a call whose arguments evaluate to its
  values in the caller state;
* `Values.ctorAt_params`: at a call of parameters of distinct names, the value of each parameter
  with an assumed constructor is a cell of it when its argument is a variable whose record knows
  that constructor (by `mem_zip_of_mem_zip_nodup`): what `CtorsFit` asks at one call;
* `exists_mem_zip_zip_of_length_eq`: the argument at the position of a parameter in a zip of the
  parameters with a list is paired with the same entry of that list;
* `knownCtors_of_args`: the premise of `Values.ctorAt_params` from a condition on the arguments
  zipped with the assumed constructors;
* `Values.ctorAt_params_of_args`: `Values.ctorAt_params` under that condition, for a caller that
  evaluates the arguments in `ghostRC`;
* `knownArgs_of_beq`: that condition from records found by `State.get?` and constructors compared
  with `==`;
* `argsHaveCtors_ctorAt`: at a call whose arguments the checker's call-site rule accepts
  (`argsHaveCtors`, `Rule.argCtorUnknown`), the value of each parameter with an assumed
  constructor is a cell of it in the caller state: what `CtorsFit` asks at that call;
* `letValue_argsHaveCtors`: the walk accepts a call `let x := f args` only if `argsHaveCtors`
  accepts its arguments against the constructors that its context checks at the calls of `f`;
* `letValue_ctorAt`: both together, at every call `let x := f args` that the walk accepts;
* `mem_zip_swap`: a pair in a zip, swapped, is in the zip of the swapped lists;
* `argsHaveCtors_ctorsAt`, `letValue_ctorsAt`: the same by position, the values of the arguments
  against the constructors (`CtorsAt`), the condition under which `FinalTree.owningCall` asks the
  callee's contract and which `Tracks.lift_finalTree` gives at every call it lifts;
* `CtorsFit.ofCtorsAt`: `CtorsFit` from `CtorsAt` at every call of a declaration whose parameters
  have distinct names.

The checker checks the arguments of every call `f args` of a body it walks against the
constructors it is given for the calls of `f` (`argsHaveCtors`: `Ownership.check P W ctors
checked`), and `letValue_ctorsAt` turns that check into `CtorsAt` at one call; the trees carry it
over every call of a run (`Tracks.lift_finalTree`), and `OwningCall.closedShaped` and
`OwningCall.closedTyped` take `CtorsAt` as the call condition, from which `CtorsFit.ofCtorsAt`
gives `CtorsFit`. Not proved: `CtorsAt` at the calls that the checker does not walk (the arguments
of a partial application of a declaration, a call from outside `P`); these stay in the call
condition of those theorems.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- At every call of a declaration `d` of `P` at the values `values` from the caller state `state`
that meets `inv`, the value of each parameter that `ctors` assumes a constructor `info` of, at a
reference layout, points to a cell of `info` in `state` (`CtorAt`). -/
def CtorsFit (P : Source.Program) (ctors : List (Name × List (Option CtorInfo)))
    (inv : Name → List Runtime.Value → Runtime.State → Prop) : Prop :=
  ∀ d ∈ P.decls, ∀ values state, inv d.name values state →
    ∀ param info, (param, some info) ∈ d.params.toList.zip ((ctors.lookup d.name).getD []) →
      info.isRef = true → ∀ value, (param, value) ∈ d.params.toList.zip values →
        CtorAt state info value

/-- `CtorsFit` holds when no constructor is assumed. -/
theorem ctorsFit_nil (P : Source.Program)
    (inv : Name → List Runtime.Value → Runtime.State → Prop) : CtorsFit P [] inv := by
  intro d _ values state _ param info hmem
  simp at hmem

/-- `CtorsFit` at a call of a declaration `d` of `P` whose parameters have distinct names gives
`AssumedCtors` of the state that binds the parameters to the arguments: binding keeps the heap
and the next address and reads each parameter as its argument. -/
theorem AssumedCtors.ofBind {primitives : Primitives} {P : Source.Program}
    {ctors : List (Name × List (Option CtorInfo))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop} (hfit : CtorsFit P ctors inv)
    {d : Decl .impure} (hd : d ∈ P.decls)
    (hnames : (d.params.toList.map fun param => param.fvarId.name).Nodup)
    {values : List Runtime.Value} {state bound : Runtime.State}
    (hinv : inv d.name values state)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) d.params.toList values
      (Source.Model.enter state) = some bound) :
    AssumedCtors d.params.toList ((ctors.lookup d.name).getD []) bound bound := by
  have hbind' := (bindParams_ghostRC (rt := model primitives) _ _ _).symm.trans hbind
  obtain ⟨hheap, hnext⟩ := State.heap_next_of_bindParams hbind'
  intro param info hmem hisRef value hread
  obtain ⟨argument, hzip⟩ :=
    CertiLean.CompCert.V318.Concrete.Runtime.exists_mem_zip_of_length_eq
      (bindParams_length_eq_of_some hbind') (List.of_mem_zip hmem).1
  have hsame : value = argument := Option.some.inj (hread.symm.trans
    (CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnames hbind' hzip))
  subst hsame
  obtain ⟨address, rfl, hbelow, hcell⟩ := hfit d hd values state hinv param info hmem hisRef _ hzip
  refine ⟨address, rfl, ?_, fun object hobject => hcell object ?_⟩
  · rw [hnext]
    exact hbelow
  · rw [hheap] at hobject
    exact hobject

/-- The value of a variable whose record knows the constructor `info` at a reference layout
(`ctor?`) is a cell of `info` in the logical state, under `Values` and `Rel`, while the counted
cell is present (`VarHolds.ctor`, then `CtorAt.of_rel_present`): the fact that `CtorsFit` asks of
an argument at a call. -/
theorem Values.ctorAt_logical {byteOrder : ByteOrder} {state : Ownership.State}
    {logical counted : Runtime.State} {x : FVarId} {var : Var} {info : CtorInfo}
    {value : Runtime.Value} (hvalues : Values byteOrder state logical counted)
    (hrel : Rel logical counted) (hmem : (x, var) ∈ state) (hctor : var.ctor? = some info)
    (hisRef : info.isRef = true) (hread : logical.read x = some value)
    (hpresent : ∀ address, value = .heap address → (counted.heap address).isSome) :
    CtorAt logical info value :=
  CtorAt.of_rel_present hrel ((hvalues _ hmem value hread).ctor info hctor hisRef) hpresent

/-- At a call whose arguments `args` evaluate to `values` in the logical state, the value of each
argument that is a variable whose record knows the constructor `info` at a reference layout is a
cell of `info` in the logical state, under `Values` and `Rel`, while the counted cells of the
values are present (`Values.ctorAt_logical` at each argument). -/
theorem Values.ctorAt_args {primitives : Primitives} {byteOrder : ByteOrder}
    {state : Ownership.State} {logical counted : Runtime.State}
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted) :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (model primitives) logical args values →
      (∀ value ∈ values, ∀ address, value = .heap address → (counted.heap address).isSome) →
      ∀ x var info value, (Arg.fvar x, value) ∈ args.zip values → (x, var) ∈ state →
        var.ctor? = some info → info.isRef = true → CtorAt logical info value
  | _, _, .nil, _, _, _, _, _, hmem, _, _, _ => by cases hmem
  | _, _, .cons hhead htail, hpresent, x, var, info, value, hmem, hstate, hctor, hisRef => by
      rcases List.mem_cons.mp hmem with hsame | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
        exact Values.ctorAt_logical hvalues hrel hstate hctor hisRef (EvalArg.fvar_read hhead)
          (hpresent _ List.mem_cons_self)
      · exact Values.ctorAt_args hvalues hrel htail
          (fun value hmem => hpresent value (List.mem_cons_of_mem _ hmem)) x var info value hmem
          hstate hctor hisRef

/-- Two lists zipped with one list of parameters of distinct names: a parameter paired with `a` in
the one and with `b` in the other has `a` and `b` paired in the zip of the two lists. -/
theorem mem_zip_of_mem_zip_nodup {α β : Type} :
    ∀ {params : List (Param .impure)} {as : List α} {bs : List β} {param : Param .impure}
      {a : α} {b : β},
      (params.map fun param => param.fvarId.name).Nodup →
      (param, a) ∈ params.zip as → (param, b) ∈ params.zip bs → (a, b) ∈ as.zip bs
  | [], _, _, _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, _, _, ha, _ => by simp at ha
  | _ :: _, _ :: _, [], _, _, _, _, _, hb => by simp at hb
  | _ :: params, _ :: _, _ :: _, _, _, _, nodup, ha, hb => by
      rw [List.map_cons, List.nodup_cons] at nodup
      rw [List.zip_cons_cons, List.mem_cons] at ha hb ⊢
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · simp only [Prod.mk.injEq] at ha hb
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨-, rfl⟩ := hb
        exact Or.inl rfl
      · simp only [Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact absurd (List.mem_map.mpr ⟨_, (List.of_mem_zip hb).1, rfl⟩) nodup.1
      · simp only [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact absurd (List.mem_map.mpr ⟨_, (List.of_mem_zip ha).1, rfl⟩) nodup.1
      · exact Or.inr (mem_zip_of_mem_zip_nodup nodup.2 ha hb)

/-- At a call of parameters `params` of distinct names whose arguments `args` evaluate to `values`
in the logical state, when the argument of each parameter that `ctors` assumes a constructor
`info` of at a reference layout is a variable whose record knows `info`, the value of that
parameter is a cell of `info` in the logical state, under `Values` and `Rel`, while the counted
cells of the values are present: what `CtorsFit` asks at the call (`Values.ctorAt_args`). -/
theorem Values.ctorAt_params {primitives : Primitives} {byteOrder : ByteOrder}
    {state : Ownership.State} {logical counted : Runtime.State}
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {params : List (Param .impure)} (hnames : (params.map fun param => param.fvarId.name).Nodup)
    {ctors : List (Option CtorInfo)} {args : List (Arg .impure)} {values : List Runtime.Value}
    (hargs : EvalArgs (model primitives) logical args values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome)
    (hknown : ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true →
      ∃ x var, (param, Arg.fvar x) ∈ params.zip args ∧ (x, var) ∈ state ∧
        var.ctor? = some info) :
    ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true →
      ∀ value, (param, value) ∈ params.zip values → CtorAt logical info value := by
  intro param info hmem hisRef value hvalue
  obtain ⟨x, var, harg, hstate, hctor⟩ := hknown param info hmem hisRef
  exact Values.ctorAt_args hvalues hrel hargs hpresent x var info value
    (mem_zip_of_mem_zip_nodup hnames harg hvalue) hstate hctor hisRef

/-- An entry `param` paired with `c` in the zip of a list (of parameters, say) with a list, for a
list of arguments of the same length as the first list, has an argument paired with it whose pair
with `c` is in the zip of the arguments with the list: the entries at one position. -/
theorem exists_mem_zip_zip_of_length_eq {γ α β : Type} :
    ∀ {params : List γ} {args : List α} {cs : List β} {param : γ} {c : β},
      params.length = args.length → (param, c) ∈ params.zip cs →
        ∃ arg, (param, arg) ∈ params.zip args ∧ (arg, c) ∈ args.zip cs
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, arg :: _, _ :: _, _, _, hlen, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨arg, List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨arg', hparam, hc⟩ := exists_mem_zip_zip_of_length_eq (by simpa using hlen) h
        exact ⟨arg', List.mem_cons_of_mem _ hparam, List.mem_cons_of_mem _ hc⟩

/-- For as many arguments as parameters, when the argument paired with each constructor `info`
that `ctors` assumes at a reference layout is a variable whose record knows `info`, the argument of
each parameter with an assumed constructor is such a variable: the premise of
`Values.ctorAt_params` from a condition on the zip of the arguments with `ctors`
(`exists_mem_zip_zip_of_length_eq`). -/
theorem knownCtors_of_args {state : Ownership.State} {params : List (Param .impure)}
    {args : List (Arg .impure)} {ctors : List (Option CtorInfo)}
    (hlen : params.length = args.length)
    (hargs : ∀ arg info, (arg, some info) ∈ args.zip ctors → info.isRef = true →
      ∃ x var, arg = .fvar x ∧ (x, var) ∈ state ∧ var.ctor? = some info) :
    ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true →
      ∃ x var, (param, Arg.fvar x) ∈ params.zip args ∧ (x, var) ∈ state ∧
        var.ctor? = some info := by
  intro param info hmem hisRef
  obtain ⟨arg, hparam, harg⟩ := exists_mem_zip_zip_of_length_eq hlen hmem
  obtain ⟨x, var, rfl, hstate, hctor⟩ := hargs arg info harg hisRef
  exact ⟨x, var, hparam, hstate, hctor⟩

/-- At a call from a caller in `ghostRC (model primitives)` of parameters of distinct names, as
many as the arguments, whose arguments evaluate to `values` in the logical state: when the argument
paired with each constructor `info` that `ctors` assumes at a reference layout is a variable whose
record knows `info`, the value of each parameter with an assumed constructor is a cell of it in
the logical state, under `Values` and `Rel`, while the counted cells of the values are present
(`Values.ctorAt_params`, `knownCtors_of_args`, `evalArgs_ofGhost`). -/
theorem Values.ctorAt_params_of_args {primitives : Primitives} {byteOrder : ByteOrder}
    {state : Ownership.State} {logical counted : Runtime.State}
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {params : List (Param .impure)} (hnames : (params.map fun param => param.fvarId.name).Nodup)
    {ctors : List (Option CtorInfo)} {args : List (Arg .impure)} {values : List Runtime.Value}
    (hlen : params.length = args.length)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome)
    (hknown : ∀ arg info, (arg, some info) ∈ args.zip ctors → info.isRef = true →
      ∃ x var, arg = .fvar x ∧ (x, var) ∈ state ∧ var.ctor? = some info) :
    ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true →
      ∀ value, (param, value) ∈ params.zip values → CtorAt logical info value :=
  Values.ctorAt_params hvalues hrel hnames (evalArgs_ofGhost hargs) hpresent
    (knownCtors_of_args hlen hknown)

/-- The condition of `knownCtors_of_args` from one that finds each record by `State.get?` and
compares constructors with `==` (`CtorInfo.lawfulBEq`, `mem_of_get?`), as a checker would. -/
theorem knownArgs_of_beq {state : Ownership.State} {args : List (Arg .impure)}
    {ctors : List (Option CtorInfo)}
    (h : ∀ arg info, (arg, some info) ∈ args.zip ctors → info.isRef = true →
      ∃ x var, arg = .fvar x ∧ State.get? state x = some var ∧ (var.ctor? == some info) = true) :
    ∀ arg info, (arg, some info) ∈ args.zip ctors → info.isRef = true →
      ∃ x var, arg = .fvar x ∧ (x, var) ∈ state ∧ var.ctor? = some info := by
  intro arg info hmem hisRef
  obtain ⟨x, var, rfl, hget, hbeq⟩ := h arg info hmem hisRef
  haveI := CtorInfo.lawfulBEq
  exact ⟨x, var, rfl, mem_of_get? hget, beq_iff_eq.mp hbeq⟩

/-- At a call from a caller in `ghostRC (model primitives)` of parameters of distinct names, as
many as the arguments, whose arguments evaluate to `values` in the logical state: when
`argsHaveCtors` accepts the arguments against the constructors `ctors` assumed of the parameters
(the call-site rule of the checker, `Rule.argCtorUnknown`), the value of each parameter with an
assumed constructor at a reference layout is a cell of it in the logical state, under `Values` and
`Rel`, while the counted cells of the values are present (`argsHaveCtors_eq_true`,
`knownArgs_of_beq`, `Values.ctorAt_params_of_args`). -/
theorem argsHaveCtors_ctorAt {primitives : Primitives} {byteOrder : ByteOrder}
    {state : Ownership.State} {logical counted : Runtime.State}
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {params : List (Param .impure)} (hnames : (params.map fun param => param.fvarId.name).Nodup)
    {ctors : List (Option CtorInfo)} {args : List (Arg .impure)} {values : List Runtime.Value}
    (hlen : params.length = args.length)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome)
    (h : argsHaveCtors state args ctors = true) :
    ∀ param info, (param, some info) ∈ params.zip ctors → info.isRef = true →
      ∀ value, (param, value) ∈ params.zip values → CtorAt logical info value :=
  Values.ctorAt_params_of_args hvalues hrel hnames hlen hargs hpresent
    (knownArgs_of_beq (argsHaveCtors_eq_true h))

/-- `let x := f args` accepted by `letValue`, for a call with arguments of a function `f` without
derived borrows: `argsHaveCtors` accepts the arguments against the constructors that the context
checks at the calls of `f` (`Rule.argCtorUnknown`). -/
theorem letValue_argsHaveCtors {ctx : Ctx} {state state'' : Ownership.State}
    {decl : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hvalue : decl.value = .fap f args) (hargs : args.isEmpty = false)
    (hderived : derivedParents f = none) (hlet : letValue ctx state decl = .ok state'') :
    argsHaveCtors state args.toList ((ctx.calls.lookup f).getD []) = true := by
  unfold letValue at hlet
  rw [hvalue] at hlet
  simp only [hargs, hderived, Bool.false_eq_true, ↓reduceIte] at hlet
  cases hsig : signature ctx f with
  | none => simp [hsig] at hlet
  | some flags =>
      simp only [hsig] at hlet
      obtain ⟨_, hreq, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hlet
      cases hb : argsHaveCtors state args.toList ((ctx.calls.lookup f).getD [])
      · simp [require, hb] at hreq
      · rfl

/-- At `let x := f args` accepted by `letValue`, a call with arguments of a function `f` without
derived borrows, from a caller in `ghostRC (model primitives)` whose arguments evaluate to `values`
in the logical state, under `Values` and `Rel` while the counted cells of the values are present:
for parameters of `f` of distinct names, as many as the arguments, the value of each parameter with
a constructor at a reference layout that the context checks at the calls of `f` is a cell of it in
the logical state, what `CtorsFit` asks at this call (`letValue_argsHaveCtors`,
`argsHaveCtors_ctorAt`). -/
theorem letValue_ctorAt {primitives : Primitives} {byteOrder : ByteOrder} {ctx : Ctx}
    {state state'' : Ownership.State} {logical counted : Runtime.State}
    {decl : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hvalue : decl.value = .fap f args) (hargs : args.isEmpty = false)
    (hderived : derivedParents f = none) (hlet : letValue ctx state decl = .ok state'')
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {params : List (Param .impure)} (hnames : (params.map fun param => param.fvarId.name).Nodup)
    {values : List Runtime.Value} (hlen : params.length = args.toList.length)
    (heval : EvalArgs (ghostRC (model primitives)) logical args.toList values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome) :
    ∀ param info, (param, some info) ∈ params.zip ((ctx.calls.lookup f).getD []) →
      info.isRef = true → ∀ value, (param, value) ∈ params.zip values →
        CtorAt logical info value :=
  argsHaveCtors_ctorAt hvalues hrel hnames hlen heval hpresent
    (letValue_argsHaveCtors hvalue hargs hderived hlet)

/-- A pair in the zip of two lists is, swapped, in the zip of the two lists swapped. -/
theorem mem_zip_swap {α β : Type} {a : α} {b : β} :
    ∀ {as : List α} {bs : List β}, (a, b) ∈ as.zip bs → (b, a) ∈ bs.zip as
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl rfl
      · exact .inr (mem_zip_swap h)

/-- At a call from a caller in `ghostRC (model primitives)` whose arguments `args` evaluate to
`values` in the logical state: when `argsHaveCtors` accepts the arguments against the constructors
`ctors` (the call-site rule of the checker, `Rule.argCtorUnknown`), the values are cells of these
constructors by position in the logical state (`CtorsAt`, the condition under which
`FinalTree.owningCall` asks the callee's contract), under `Values` and `Rel`, while the counted
cells of the values are present (`exists_mem_zip_zip_of_length_eq`, `knownArgs_of_beq`,
`Values.ctorAt_args`). -/
theorem argsHaveCtors_ctorsAt {primitives : Primitives} {byteOrder : ByteOrder}
    {state : Ownership.State} {logical counted : Runtime.State}
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {ctors : List (Option CtorInfo)} {args : List (Arg .impure)} {values : List Runtime.Value}
    (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome)
    (h : argsHaveCtors state args ctors = true) : CtorsAt ctors logical values := by
  intro value info hmem hisRef
  obtain ⟨arg, hvalue, harg⟩ := exists_mem_zip_zip_of_length_eq hargs.length_eq hmem
  obtain ⟨x, var, rfl, hstate, hctor⟩ :=
    knownArgs_of_beq (argsHaveCtors_eq_true h) arg info harg hisRef
  exact Values.ctorAt_args hvalues hrel (evalArgs_ofGhost hargs) hpresent x var info value
    (mem_zip_swap hvalue) hstate hctor hisRef

/-- At `let x := f args` accepted by `letValue`, a call with arguments of a function `f` without
derived borrows, from a caller in `ghostRC (model primitives)` whose arguments evaluate to `values`
in the logical state, under `Values` and `Rel` while the counted cells of the values are present:
the values are cells, by position, of the constructors that the context checks at the calls of `f`
(`CtorsAt`; `letValue_argsHaveCtors`, `argsHaveCtors_ctorsAt`), the condition under which
`FinalTree.owningCall` asks the callee's contract. -/
theorem letValue_ctorsAt {primitives : Primitives} {byteOrder : ByteOrder} {ctx : Ctx}
    {state state'' : Ownership.State} {logical counted : Runtime.State}
    {decl : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hvalue : decl.value = .fap f args) (hargs : args.isEmpty = false)
    (hderived : derivedParents f = none) (hlet : letValue ctx state decl = .ok state'')
    (hvalues : Values byteOrder state logical counted) (hrel : Rel logical counted)
    {values : List Runtime.Value}
    (heval : EvalArgs (ghostRC (model primitives)) logical args.toList values)
    (hpresent : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome) :
    CtorsAt ((ctx.calls.lookup f).getD []) logical values :=
  argsHaveCtors_ctorsAt hvalues hrel heval hpresent
    (letValue_argsHaveCtors hvalue hargs hderived hlet)

/-- `CtorsFit` from `CtorsAt` at every call: when the parameters of every declaration `d` of `P`
have distinct names and, at every call of `d` that meets `inv`, the values are, by position, cells
of the constructors that `ctors` assumes of the parameters of `d` (`CtorsAt`, the condition under
which a `FinalTree` with these constructors asks the contract of a call), the value of each
parameter with an assumed constructor is a cell of it (`mem_zip_of_mem_zip_nodup`). -/
theorem CtorsFit.ofCtorsAt {P : Source.Program} {ctors : List (Name × List (Option CtorInfo))}
    {inv : Name → List Runtime.Value → Runtime.State → Prop}
    (hnames : ∀ d ∈ P.decls, (d.params.toList.map fun param => param.fvarId.name).Nodup)
    (h : ∀ d ∈ P.decls, ∀ values state, inv d.name values state →
      CtorsAt ((ctors.lookup d.name).getD []) state values) :
    CtorsFit P ctors inv := by
  intro d hd values state hinv param info hmem hisRef value hvalue
  exact h d hd values state hinv value info (mem_zip_of_mem_zip_nodup (hnames d hd) hvalue hmem)
    hisRef

end CertiLean.Source.Ownership.Invariant
