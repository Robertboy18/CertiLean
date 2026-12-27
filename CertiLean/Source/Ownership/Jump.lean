/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.SelfTail.Bind
public import CertiLean.Source.Ownership.Final

/-!
# Checked jumps: the entry state of a join point and the lift of a jump

The checker (`Source.Ownership.check`, walk `checkCodeWithFuel`) checks the body of a join point
`jp k params := body` from the entry state of its witness, and at each `jmp k args` in check mode
it compares the site with that entry state (`checkCodeWithFuel_jump`). This module shows, for
every program and every such jump, that the comparison carries the invariant `Tracks` (`Holds`
with `Values`) from the site to the entry state:

* `checkCodeWithFuel_jp_entry`: what the acceptance of `jp k params := body; next` in check mode
  gives (the entry state of the witness, its domain and kinds, the body, and the `isShared` switch
  or `next` that follows); `checkCodeWithFuel_joinPoint_entry` is the case without a switch.
* `Values.jump_params`: after the binding of the parameters (`bindParams`) the entry records of
  the parameters hold of the values of the arguments (`VarHolds.of_paramImplies`, from what the
  checker compares, `checkCodeWithFuel_jump_paramImplies`, carried through the binding by
  `VarHolds.bindParams`).
* `Tracks.jump_entry`: `Tracks` holds for `join.entry` after the binding, from
  `Tracks.check_jump_bindParams` (`Holds`), `Values.jump_entry` (`Values` of the visible site with
  the entry records, and of the parameters) and `perm_of_get?` (the entry state is that state up to
  order).
* `Tracks.lift_jump`: a run of the jump to a join point whose body lifts from its entry state
  (`BodyLifts`) lifts to a counted run (the lift of the body from `Tracks.jump_entry`).
  `bindParams_heap`: the variables of the body hold objects after the binding when each is a
  variable of the site that holds an object and has no parameter name, or a parameter whose
  argument is such a variable of the site.

The jump must start from `Tracks` (`Holds` and `Values`): inside a `FinalTree`, whose lift carries
only `Holds`, jumps are not covered. `Values.pushFresh` is the step of `Values` at a new variable
with the record `freshVar` of its type (as at `box` and at calls), at a type that is not a
reference for a value that is not a heap reference.
The lifts of a `FinalTree` body and of `jp k params := body; jmp k args` are in
`Ownership/Tree.lean`.

The premises beyond the checker's acceptance are static facts about the witness and the scope
(`EntryOrigins`, the variables of the entry state, which `Tracks.lift_joinPoint`
(`Ownership/Tree.lean`) derives from the domain check (`mem_of_entryDomain`,
`nodup_of_entryDomain`), the domain of the join point among the variables of the site), and that a
parameter of entry kind `scalar` or `persistent` receives a persistent value: for such a parameter
the checker also accepts an owned variable, or an argument that is not a variable of the site.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- Binding the parameters `params` to the values `values` in both states (`bindParams` in
`model primitives` and `model primitives'`) gives `VarHolds` for the parameter records
`paramRecords params records` and the entries of `acc`, when each record holds of its value, the
entries of `acc` hold of their values, the variables in scope `keys` and the entries of `acc` have
no parameter name, and the parameters have distinct names. -/
theorem VarHolds.bindParams {byteOrder : ByteOrder} {keys : List FVarId}
    {primitives primitives' : Primitives} :
    ∀ {params : List (Param .impure)} {records : List Var} {values : List Runtime.Value}
      {acc : Ownership.State} {logical counted bound countedBound : Runtime.State},
      counted.HeapBelowNext →
      (∀ y ∈ keys, ∀ param ∈ params, y.name ≠ param.fvarId.name) →
      (∀ entry ∈ acc, ∀ param ∈ params, entry.1.name ≠ param.fvarId.name) →
      (params.map (·.fvarId.name)).Nodup →
      records.length = values.length →
      (∀ pair ∈ records.zip values, VarHolds byteOrder keys logical counted pair.1 pair.2) →
      (∀ entry ∈ acc, ∀ value, logical.read entry.1 = some value →
        VarHolds byteOrder keys logical counted entry.2 value) →
      CertiLean.bindParams (model primitives) params values logical = some bound →
      CertiLean.bindParams (model primitives') params values counted = some countedBound →
      ∀ entry ∈ paramRecords params records ++ acc, ∀ value, bound.read entry.1 = some value →
        VarHolds byteOrder keys bound countedBound entry.2 value
  | [], [], [], _, _, _, _, _, _, _, _, _, _, _, hacc, hbind, hcounted => by
      cases hbind; cases hcounted
      simpa [paramRecords] using hacc
  | param :: params, record :: records, value :: values, acc, logical, counted, _, _, hbelow,
      hkeys, hfresh, hnodup, hlength, hrecords, hacc, hbind, hcounted => by
      have hrecord := hrecords (record, value) (by simp)
      simp only [CertiLean.bindParams] at hbind hcounted
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hmono : ∀ {var : Var} {value' : Runtime.Value},
          VarHolds byteOrder keys logical counted var value' →
          VarHolds byteOrder keys (logical.write param.fvarId value)
            (counted.write param.fvarId value) var value' := fun hv =>
        hv.mono (fun y hy => hy)
          (fun y hy => State.read_write_of_name_ne _ _ _ _ (hkeys y hy param List.mem_cons_self))
          hbelow (fun _ _ => rfl) (Nat.le_refl _)
      have hacc' : ∀ entry ∈ (param.fvarId, record) :: acc, ∀ value',
          (logical.write param.fvarId value).read entry.1 = some value' →
          VarHolds byteOrder keys (logical.write param.fvarId value)
            (counted.write param.fvarId value) entry.2 value' := by
        intro entry hmem value' hread
        rcases List.mem_cons.mp hmem with rfl | hmem
        · have : value' = value := by simpa [State.read, State.write] using hread.symm
          subst this
          exact hmono hrecord
        · rw [State.read_write_of_name_ne _ _ _ _ (hfresh entry hmem param List.mem_cons_self)]
            at hread
          exact hmono (hacc entry hmem value' hread)
      have hfresh' : ∀ entry ∈ (param.fvarId, record) :: acc, ∀ other ∈ params,
          entry.1.name ≠ other.fvarId.name := by
        intro entry hmem other hother
        rcases List.mem_cons.mp hmem with rfl | hmem
        · intro hname
          exact hnodup.1 (List.mem_map.mpr ⟨other, hother, hname.symm⟩)
        · exact hfresh entry hmem other (List.mem_cons_of_mem _ hother)
      have hrecords' : ∀ pair ∈ records.zip values, VarHolds byteOrder keys
          (logical.write param.fvarId value) (counted.write param.fvarId value) pair.1 pair.2 :=
        fun pair hpair => hmono (hrecords pair (by simp [hpair]))
      have hrec : paramRecords (param :: params) (record :: records) ++ acc =
          paramRecords params records ++ (param.fvarId, record) :: acc := by
        simp [paramRecords]
      rw [hrec]
      exact VarHolds.bindParams (primitives := primitives) (primitives' := primitives')
        (logical := logical.write param.fvarId value) (counted := counted.write param.fvarId value)
        hbelow
        (fun y hy other hother => hkeys y hy other (List.mem_cons_of_mem _ hother))
        hfresh' hnodup.2 (Nat.succ.inj hlength) hrecords' hacc' hbind hcounted
  | [], _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, hbind, _ => by cases hbind
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, hbind, _ => by cases hbind
  | [], _ :: _, [], _, _, _, _, _, _, _, _, _, hlength, _, _, _, _ => by simp at hlength
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, _, hlength, _, _, _, _ => by simp at hlength

/-- The checker accepts `jmp target args` with `fuel + 1` in check mode to the join point `join`:
for each parameter, what the record of its argument in `state` claims (none for an argument that
is not a variable) implies its entry record (`paramImplies`). -/
theorem checkCodeWithFuel_jump_paramImplies {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join) :
    ((join.params.zip args.toList).zip (entryParams join args.toList)).all
      (fun ((param, arg), entry) => paramImplies param (match arg with
        | .fvar x => State.get? state x
        | _ => none) entry) = true := by
  simp only [checkCodeWithFuel, hjoin, jump, hsearch, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨state', -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, hparams, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  unfold require at hparams
  split at hparams
  · assumption
  · cases hparams

attribute [local instance] Slot.lawfulBEq CtorInfo.lawfulBEq

/-- An entry record of a parameter holds of the value of its argument, when the record of the
argument (if the argument is a variable) holds of it, `paramImplies` accepts the pair, a record of
kind `scalar` or `persistent` receives a persistent value, and the origins of the field and slot
facts of the record are among `keys'`. -/
theorem VarHolds.of_paramImplies {byteOrder : ByteOrder} {keys keys' : List FVarId}
    {logical counted : Runtime.State} {param : Param .impure} {argument : Option Var}
    {record : Var} {value : Runtime.Value}
    (hsite : ∀ var, argument = some var → VarHolds byteOrder keys logical counted var value)
    (himplies : paramImplies param argument record = true)
    (hpersistent : record.kind = .scalar ∨ record.kind = .persistent →
      counted.Persistent value)
    (hfield : ∀ origin index, record.field? = some (origin, index) → origin ∈ keys')
    (hslot : ∀ origin slot, record.slot? = some (origin, slot) → origin ∈ keys') :
    VarHolds byteOrder keys' logical counted record value := by
  simp only [paramImplies, Var.implies, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, beq_iff_eq] at himplies
  obtain ⟨⟨⟨⟨-, hctor⟩, hfield'⟩, hslot'⟩, -⟩ := himplies
  refine ⟨hpersistent, fun origin index hsome => ?_, fun info hsome hisRef => ?_,
    fun origin slot hsome => ?_⟩
  · rcases hfield' with hnone | heq
    · simp [hnone] at hsome
    · cases argument with
      | none => simp [← heq] at hsome
      | some var =>
        exact ⟨hfield origin index hsome,
          ((hsite var rfl).field origin index (heq.trans hsome)).2⟩
  · rcases hctor with hnone | heq
    · simp [hnone] at hsome
    · cases argument with
      | none => simp [← heq] at hsome
      | some var => exact (hsite var rfl).ctor info (heq.trans hsome) hisRef
  · rcases hslot' with hnone | heq
    · simp [hnone] at hsome
    · cases argument with
      | none => simp [← heq] at hsome
      | some var =>
        exact ⟨hslot origin slot hsome, ((hsite var rfl).slot origin slot (heq.trans hsome)).2⟩

/-- A pair of the records `f param` of the parameters and the values of the arguments (`EvalArgs`)
comes from a parameter and an argument at the same position, and its value is that of the
argument. -/
theorem mem_zip_evalArgs {rt : RuntimeModel} {logical : rt.State} (f : Param .impure → Var) :
    ∀ {params : List (Param .impure)} {args : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt logical args values →
      ∀ pair ∈ ((params.zip args).map fun pa => f pa.1).zip values,
        ∃ param arg, (param, arg) ∈ params.zip args ∧ pair.1 = f param ∧
          EvalArg rt logical arg pair.2
  | [], _, _, _, pair, hmem => by simp at hmem
  | _ :: _, [], [], .nil, pair, hmem => by simp at hmem
  | param :: params, arg :: args, value :: values, .cons hvalue hvalues, pair, hmem => by
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨param, arg, by simp, rfl, hvalue⟩
      · obtain ⟨param', arg', hpa, hrec, hval⟩ := mem_zip_evalArgs f hvalues pair hmem
        exact ⟨param', arg', List.mem_cons_of_mem _ hpa, hrec, hval⟩

/-- `jmp target args` in check mode from a state with `Values`, followed by the binding of the
parameters of `join` to the values of the arguments: the parameter records `paramRecords` hold of
their values, with the variables `keys` in scope, when no variable of `keys` has a parameter name,
the parameters have distinct names, a parameter whose entry kind is `scalar` or `persistent`
receives a persistent value, and the origins of the field and slot facts of the entry records of
the parameters are among `keys`. -/
theorem Values.jump_params {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {keys : List FVarId}
    {logical counted bound countedBound : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {join : Join} {values : List Runtime.Value}
    (h : Values byteOrder state logical counted) (hbelow : counted.HeapBelowNext)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args.toList values)
    (hkeys : ∀ y ∈ keys, ∀ param ∈ join.params, y.name ≠ param.fvarId.name)
    (hnodup : (join.params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (model primitives) join.params values logical = some bound)
    (hcounted : CertiLean.bindParams (model primitives') join.params values counted =
      some countedBound)
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (horigins : ∀ param ∈ join.params,
      (∀ origin index, ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).field? =
        some (origin, index) → origin ∈ keys) ∧
      (∀ origin slot, ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).slot? =
        some (origin, slot) → origin ∈ keys)) :
    ∀ entry ∈ paramRecords join.params (entryParams join args.toList), ∀ value,
      bound.read entry.1 = some value →
      VarHolds byteOrder keys bound countedBound entry.2 value := by
  let record : Param .impure → Var := fun param =>
    (join.entry.lookup param.fvarId).getD { kind := .owned 0 }
  have hrecords : entryParams join args.toList =
      (join.params.zip args.toList).map fun pa => record pa.1 := rfl
  have hall := checkCodeWithFuel_jump_paramImplies hcheck hsearch hjoin
  have hzip : ∀ l : List (Param .impure × Arg .impure),
      l.zip (l.map fun pa => record pa.1) = l.map fun pa => (pa, record pa.1) := by
    intro l; induction l <;> simp_all
  rw [hrecords, hzip, List.all_map] at hall
  obtain ⟨join', -, hjoin', -, -, -, harity⟩ := checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  have hlength : (entryParams join args.toList).length = values.length := by
    simp only [hrecords, List.length_map, List.length_zip, harity, ← hargs.length_eq, Nat.min_self]
    exact rfl
  have hpairs : ∀ pair ∈ (entryParams join args.toList).zip values,
      VarHolds byteOrder keys logical counted pair.1 pair.2 := by
    intro pair hpair
    rw [hrecords] at hpair
    obtain ⟨param, arg, hpa, hrec, hval⟩ := mem_zip_evalArgs record hargs pair hpair
    have himp := List.all_eq_true.mp hall _ hpa
    rw [hrec]
    refine VarHolds.of_paramImplies (keys := state.map (·.1)) ?_ himp
      (fun hk => hpersistent param arg hpa hk _ hval)
      (horigins param (List.of_mem_zip hpa).1).1 (horigins param (List.of_mem_zip hpa).1).2
    intro var hvar
    cases arg with
    | fvar x =>
      cases hval with
      | fvar hread => exact h (x, var) (mem_of_get? hvar) _ hread
    | erased => simp at hvar
    | type => simp at hvar
  intro entry hmem value hread
  exact VarHolds.bindParams (acc := []) (primitives := primitives) (primitives' := primitives')
    hbelow hkeys (by simp) hnodup hlength hpairs (by simp) hbind hcounted entry
    (by simpa using hmem) value hread

/-- `jmp target args` in check mode under `Tracks` to the join point `join`, followed by the
binding of the parameters of `join` to the values of the arguments: the counted state binds the
parameters as well, and `Tracks` holds for the entry state `join.entry` (the state from which the
checker checks the body of the join point), when
* the entry records of the parameters have their entry kinds (`paramEntryKind`), no variable of
  `state` has the name of a parameter and the parameters have distinct names (as in
  `Tracks.check_jump_bindParams`);
* the variables of `join.entry` are distinct and are variables of the domain of `join` or
  parameters, and the domain of `join` is among the variables of `state`;
* the origins of the field and slot facts of the entry records are in the domain of `join`
  (`EntryOrigins`), and a parameter whose entry kind is `scalar` or `persistent` receives a
  persistent value. -/
theorem Tracks.jump_entry {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted bound : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {values : List Runtime.Value} {join : Join}
    (h : Tracks byteOrder state frame cells logical counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hentry : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args.toList values)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hnodup : (join.params.map (·.fvarId.name)).Nodup)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
      some bound)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId))
    (horigins : EntryOrigins join) (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value) :
    ∃ countedBound, CertiLean.bindParams (model primitives') join.params values counted =
        some countedBound ∧
      Tracks byteOrder join.entry frame cells bound countedBound := by
  obtain ⟨state', countedBound, htransfer, hcounted, hholds⟩ :=
    h.check_jump_bindParams (primitives' := primitives') hcheck hsearch hjoin hentry hargs hfresh
      hnodup hbind
  have hbind' := (bindParams_ghostRC (rt := model primitives) join.params values logical).symm.trans
    hbind
  obtain ⟨join', state'', hjoin', htransfer', -, hall, harity⟩ :=
    checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  rw [htransfer] at htransfer'
  cases htransfer'
  have hvisible := mem_visible (join := join) htransfer
  let record : Param .impure → Var := fun param =>
    (join.entry.lookup param.fvarId).getD { kind := .owned 0 }
  have hrecords : entryParams join args.toList =
      (join.params.zip args.toList).map fun pa => record pa.1 := rfl
  have hsome : ∀ param ∈ join.params, ∃ var, join.entry.lookup param.fvarId = some var := by
    intro param hparam
    have hp := List.all_eq_true.mp hentry param hparam
    revert hp
    cases join.entry.lookup param.fvarId <;> simp
  have hzip : ∀ (params : List (Param .impure)) (as : List (Arg .impure)),
      ∀ pair ∈ (params.map (·.fvarId)).zip ((params.zip as).map fun pa => record pa.1),
        ∃ param ∈ params, pair = (param.fvarId, record param) := by
    intro params
    induction params with
    | nil => simp
    | cons param params ih =>
      intro as pair hpair
      cases as with
      | nil => simp at hpair
      | cons a as =>
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hpair
        rcases hpair with rfl | hpair
        · exact ⟨param, List.mem_cons_self .., rfl⟩
        · obtain ⟨other, hother, rfl⟩ := ih as pair hpair
          exact ⟨other, List.mem_cons_of_mem _ hother, rfl⟩
  have hparams : ∀ pair ∈ paramRecords join.params (entryParams join args.toList),
      ∃ param ∈ join.params, pair = (param.fvarId, record param) := by
    intro pair hpair
    rw [paramRecords, List.mem_reverse, hrecords] at hpair
    exact hzip _ _ pair hpair
  have hkeysW : (withEntry join.entry ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1)).map (·.1) = ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1).map (·.1) := by
    simp [withEntry, List.map_map, Function.comp_def]
  have hentryMem : ∀ {x var}, join.entry.lookup x = some var → x ∈ join.entry.map (·.1) :=
    fun hlookup => List.mem_map_of_mem (f := (·.1)) (mem_of_get? ((get?_eq_lookup _ _).trans hlookup))
  have hvals := Values.jump_entry (primitives := primitives) (primitives' := primitives')
    h.values h.below hcheck hsearch hjoin htransfer horigins hscope
    (fun entry hentry' param hparam => hfresh entry.1 (List.mem_map_of_mem hentry') param hparam)
    hbind' hcounted (fun entry hmem value hread => by
      refine (Values.jump_params (keys := ((Ownership.normalize state').filter
          fun entry => join.domain.contains entry.1).map (·.1)) h.values h.below hcheck hsearch
        hjoin hargs (fun y hy => hfresh y ((hvisible y).1 hy).2) hnodup hbind' hcounted hpersistent
        (fun param hparam => ?_) entry hmem value hread).mono
        (fun y hy => by rw [List.map_append, hkeysW]; exact List.mem_append_right _ hy)
        (fun _ _ => rfl) hholds.below (fun _ _ => rfl) (Nat.le_refl _)
      obtain ⟨var, hvar⟩ := hsome param hparam
      obtain ⟨hf, hs⟩ := horigins (param.fvarId, var)
        (mem_of_get? ((get?_eq_lookup _ _).trans hvar))
      rw [hvar]
      exact ⟨fun origin index hfi => (hvisible origin).2 ⟨hf origin index hfi,
          hscope origin (hf origin index hfi)⟩,
        fun origin slot hsl => (hvisible origin).2 ⟨hs origin slot hsl,
          hscope origin (hs origin slot hsl)⟩⟩)
  have hkeys : ∀ x, x ∈ (paramRecords join.params (entryParams join args.toList) ++
      withEntry join.entry ((Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1)).map (·.1) ↔ x ∈ join.entry.map (·.1) := by
    intro x
    rw [List.map_append, List.mem_append, hkeysW]
    constructor
    · rintro (hp | hw)
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
        obtain ⟨param, hparam, rfl⟩ := hparams pair hpair
        obtain ⟨var, hvar⟩ := hsome param hparam
        exact hentryMem hvar
      · obtain ⟨⟨y, var⟩, hmem, rfl⟩ := List.mem_map.mp hw
        have hy := List.all_eq_true.mp hall (y, var) hmem
        cases hlookup : join.entry.lookup y with
        | none => simp [hlookup] at hy
        | some record => exact hentryMem hlookup
    · intro hx
      rcases hentryKeys x hx with hd | hp
      · exact Or.inr ((hvisible x).2 ⟨hd, hscope x hd⟩)
      · left
        have hlen : (join.params.map (·.fvarId)).length ≤ (entryParams join args.toList).length := by
          simp [entryParams, harity]
        rw [paramRecords, List.map_reverse, List.mem_reverse,
          show (fun pair : FVarId × Var => pair.1) = Prod.fst from rfl, List.map_fst_zip hlen]
        exact hp
  have hget : ∀ pair ∈ paramRecords join.params (entryParams join args.toList) ++
      withEntry join.entry ((Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1), join.entry.get? pair.1 = some pair.2 := by
    intro pair hpair
    rw [get?_eq_lookup]
    rcases List.mem_append.mp hpair with hp | hw
    · obtain ⟨param, hparam, rfl⟩ := hparams pair hp
      obtain ⟨var, hvar⟩ := hsome param hparam
      simp [record, hvar]
    · obtain ⟨⟨y, var⟩, hmem, rfl⟩ := List.mem_map.mp hw
      have hy := List.all_eq_true.mp hall (y, var) hmem
      cases hlookup : join.entry.lookup y with
      | none => simp [hlookup] at hy
      | some record => simp [hlookup]
  exact ⟨countedBound, hcounted, (Tracks.mk hholds hvals).perm
    (perm_of_get? hholds.nodup hnodupEntry hkeys hget).symm⟩

/-- In a state with `ObjectsPresent`, the values of arguments (`EvalArgs`) that are objects are
present. -/
theorem ObjectsPresent.evalArgs_heap {primitives : Primitives} {state : Runtime.State}
    (hpresent : ObjectsPresent state) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (model primitives) state arguments values →
      ∀ value ∈ values, ∀ address, value = .heap address → (state.heap address).isSome
  | _, _, .nil => fun _ hmem => by cases hmem
  | _, _, .cons .erased htail => fun value hmem address hvalue => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases hvalue
      · exact hpresent.evalArgs_heap htail value hmem address hvalue
  | _, _, .cons (.fvar hread) htail => fun value hmem address hvalue => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · subst hvalue
        exact hpresent.locals _ _ hread
      · exact hpresent.evalArgs_heap htail value hmem address hvalue

/-- Binding parameters to values whose objects are present keeps `ObjectsPresent`. -/
theorem ObjectsPresent.bindParams {primitives : Primitives} :
    ∀ {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State},
      ObjectsPresent state →
      (∀ value ∈ values, ∀ address, value = .heap address → (state.heap address).isSome) →
      CertiLean.bindParams (model primitives) params values state = some bound →
      ObjectsPresent bound
  | [], [], _, _, hpresent, _, hbind => by
      cases Option.some.inj hbind
      exact hpresent
  | [], _ :: _, _, _, _, _, hbind => by simp [CertiLean.bindParams] at hbind
  | _ :: _, [], _, _, _, _, hbind => by simp [CertiLean.bindParams] at hbind
  | param :: _, value :: _, _, _, hpresent, hvalues, hbind => by
      simp only [CertiLean.bindParams] at hbind
      exact ObjectsPresent.bindParams
        (hpresent.write param.fvarId (hvalues value List.mem_cons_self))
        (fun other hother => hvalues other (List.mem_cons_of_mem _ hother)) hbind

/-- A new variable `x` of type `type`, whose name no variable of `state` has, with the record
`freshVar type` (one token at a reference type, otherwise `scalar`; no field, constructor or slot
fact): `Values` holds after both states write the same value to `x`, when `type` is a reference
type or the value is not a heap reference. With `Values.allocate` before it, this is the step of
`Values` at `box`, at a call that allocates a new object in both states, at a call that changes
neither state and at the result of a call under `OwningCall`. -/
theorem Values.pushFresh {byteOrder : ByteOrder} {state : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {x : FVarId} {type : Expr}
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name) (value : Runtime.Value)
    (htype : (refType type).isSome = true ∨ ∀ address, value ≠ .heap address) :
    Values byteOrder ((x, freshVar type) :: state) (logical.write x value)
      (counted.write x value) := by
  refine h.push hfresh hbelow ⟨fun hk address hv => ?_, fun origin index hfield => ?_,
    fun info hctor _ => ?_, fun origin slot hslot => ?_⟩
  · cases hdef : refType type with
    | some definite => rcases hk with hk | hk <;> simp [freshVar, hdef] at hk
    | none => exact absurd hv (htype.resolve_left (by simp [hdef]) address)
  · cases hdef : refType type <;> simp [freshVar, hdef] at hfield
  · cases hdef : refType type <;> simp [freshVar, hdef] at hctor
  · cases hdef : refType type <;> simp [freshVar, hdef] at hslot

/-- A parameter paired with an argument (`params.zip args`) is paired with the value of that
argument (`EvalArgs`) in `params.zip values`. -/
theorem exists_zip_evalArgs {rt : RuntimeModel} {logical : rt.State} :
    ∀ {params : List (Param .impure)} {args : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt logical args values →
      ∀ {param : Param .impure} {arg : Arg .impure}, (param, arg) ∈ params.zip args →
        ∃ value, (param, value) ∈ params.zip values ∧ EvalArg rt logical arg value
  | [], _, _, _, _, _, hmem => by simp at hmem
  | _ :: _, [], [], .nil, _, _, hmem => by simp at hmem
  | param :: params, arg :: args, value :: values, .cons hvalue hvalues, _, _, hmem => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem
      · exact ⟨value, by simp, hvalue⟩
      · obtain ⟨value', hpair, harg⟩ := exists_zip_evalArgs hvalues hmem
        exact ⟨value', List.mem_cons_of_mem _ hpair, harg⟩

/-- After a jump binds the parameters `params`, with distinct names, to the values of the
arguments `args` (`EvalArgs`, `bindParams` of `ghostRC (model primitives)`), every variable of
`vars` holds an object when it is a variable of the site that holds an object and has no
parameter name, or a parameter whose argument is a variable of the site that holds an object. -/
theorem bindParams_heap {primitives : Primitives} {params : List (Param .impure)}
    {args : List (Arg .impure)} {values : List Runtime.Value} {logical bound : Runtime.State}
    {vars : List FVarId} (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values logical = some bound)
    (hnodup : (params.map (·.fvarId.name)).Nodup)
    (hvars : ∀ x ∈ vars,
      ((∃ address, logical.read x = some (.heap address)) ∧
        ∀ param ∈ params, param.fvarId.name ≠ x.name) ∨
      ∃ param y, (param, Arg.fvar y) ∈ params.zip args ∧ param.fvarId = x ∧
        ∃ address, logical.read y = some (.heap address)) :
    ∀ x ∈ vars, ∃ address, bound.read x = some (.heap address) := by
  have hbind' := (bindParams_ghostRC (rt := model primitives) params values logical).symm.trans
    hbind
  intro x hx
  rcases hvars x hx with ⟨⟨address, hread⟩, hfresh⟩ | ⟨param, y, hpair, rfl, address, hread⟩
  · exact ⟨address, (CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_forall_ne
      hbind' hfresh).trans hread⟩
  · obtain ⟨value, hvalue, harg⟩ := exists_zip_evalArgs hargs hpair
    cases harg with
    | fvar hy =>
      have hy : logical.read y = some value := hy
      rw [hread] at hy
      cases hy
      exact ⟨address,
        CertiLean.CompCert.V318.Concrete.Runtime.bindParams_read_of_mem_zip hnodup hbind' hvalue⟩

/-- `BodyLifts primitives primitives' byteOrder joins entry vars body`: every logical run of `body`
under `ghostRC (model primitives)` and the join environment `joins`, from a logical state that the
checker state `entry` tracks (`Tracks` with no reuse cells) and in which every variable of `vars`
holds an object, lifts from every counted state with `ObjectsPresent` and `ChildrenPresent` to a
counted run under `Runtime.model primitives'` with the concrete `dec` and the same outcome
(`Lifted`, with the frame of the `Tracks`). -/
def BodyLifts (primitives primitives' : Primitives) (byteOrder : ByteOrder) (joins : JoinEnv)
    (entry : Ownership.State) (vars : List FVarId) (body : Code .impure) : Prop :=
  ∀ (logical counted : Runtime.State) (frame : List Runtime.Value)
    (result : ExecResult (ghostRC (model primitives))),
    Tracks byteOrder entry frame [] logical counted →
    (∀ x ∈ vars, ∃ address, logical.read x = some (.heap address)) →
    ObjectsPresent counted → ChildrenPresent counted →
    Exec (ghostRC (model primitives)) joins logical body result →
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted body resultC ∧
      Lifted frame result resultC

/-- For a jump `jmp target args` that the checker accepts in check mode to the join point `join`
from a state with `Tracks` and no reuse cells, under a join environment that maps `target` to a
declaration `decl` with the parameters of `join`, and under the premises of `Tracks.jump_entry`:
when every run of the body from the states that bind the parameters, with `Tracks` for
`join.entry` there, has a counted run related by `outcome`, so has every logical run of the
jump. -/
theorem Tracks.lift_jumpWith {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {joins : JoinEnv} {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {join : Join} {decl : FunDecl .impure}
    {result : ExecResult (ghostRC (model primitives))}
    {outcome : ExecResult (ghostRC (model primitives)) →
      ExecResult (model primitives'.withConcreteReferenceEffects) → Prop}
    (h : Tracks byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hdecl : joins target = some decl) (hparams : decl.params.toList = join.params)
    (hentry : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hnodup : (join.params.map (·.fvarId.name)).Nodup)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId))
    (horigins : EntryOrigins join) (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hbody : ∀ values bound countedBound,
      EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      CertiLean.bindParams (model primitives'.withConcreteReferenceEffects) join.params values
        counted = some countedBound →
      Tracks byteOrder join.entry frame [] bound countedBound →
      Exec (ghostRC (model primitives)) joins bound decl.value result →
      ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins countedBound
        decl.value resultC ∧ outcome result resultC) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ outcome result resultC := by
  obtain ⟨decl', values, bound, hdecl', hargs, hbind, hrun⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp hexec
  rw [hdecl] at hdecl'
  cases hdecl'
  rw [hparams] at hbind
  obtain ⟨countedBound, hcounted, htracks⟩ :=
    h.jump_entry (primitives' := primitives'.withConcreteReferenceEffects) hcheck hsearch hjoin
      hentry hargs hfresh hnodup hbind hnodupEntry hentryKeys horigins hscope hpersistent
  obtain ⟨resultC, hrunC, hout⟩ := hbody values bound countedBound hargs hbind hcounted htracks hrun
  exact ⟨resultC, .jump hdecl (h.rel.evalArgs hargs) (by rw [hparams]; exact hcounted) hrunC, hout⟩

/-- For a jump `jmp target args` that the checker accepts in check mode to the join point `join`
from a state with `Tracks` and no reuse cells, under a join environment that maps `target` to a
declaration `decl` with the parameters of `join` whose body lifts from the entry state
`join.entry` (`BodyLifts`, for example a `FinalTree` that the checker accepts there,
`FinalTree.bodyLifts`): under the premises of `Tracks.jump_entry`, when the variables `vars` hold
objects after the binding of the parameters, and a counted state with `ObjectsPresent` and
`ChildrenPresent`, every logical run of the jump lifts to a counted run with the concrete `dec`
and the same outcome (`Lifted`, with the frame of the site). -/
theorem Tracks.lift_jump {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {joins : JoinEnv} {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {join : Join} {decl : FunDecl .impure}
    {vars : List FVarId} {result : ExecResult (ghostRC (model primitives))}
    (h : Tracks byteOrder state frame [] logical counted)
    (hexec : Exec (ghostRC (model primitives)) joins logical (.jmp target args) result)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hdecl : joins target = some decl) (hparams : decl.params.toList = join.params)
    (hlifts : BodyLifts primitives primitives' byteOrder joins join.entry vars decl.value)
    (hentry : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ join.params, x.name ≠ param.fvarId.name)
    (hnodup : (join.params.map (·.fvarId.name)).Nodup)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId))
    (horigins : EntryOrigins join) (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hpersistent : ∀ param arg, (param, arg) ∈ join.params.zip args.toList →
      ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((join.entry.lookup param.fvarId).getD { kind := .owned 0 }).kind = .persistent →
      ∀ value, EvalArg (ghostRC (model primitives)) logical arg value →
        counted.Persistent value)
    (hvars : ∀ values bound, EvalArgs (ghostRC (model primitives)) logical args.toList values →
      CertiLean.bindParams (ghostRC (model primitives)) join.params values logical =
        some bound →
      ∀ x ∈ vars, ∃ address, bound.read x = some (.heap address))
    (hpresent : ObjectsPresent counted) (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted
        (.jmp target args) resultC ∧ Lifted frame result resultC :=
  h.lift_jumpWith hexec hcheck hsearch hjoin hdecl hparams hentry hfresh hnodup hnodupEntry
    hentryKeys horigins hscope hpersistent fun values bound _ hargs hbind hcounted htracks hrun =>
      hlifts _ _ _ _ htracks (hvars values bound hargs hbind)
        (ObjectsPresent.bindParams hpresent (hpresent.evalArgs_heap
          (h.rel.evalArgs (primitives' := primitives'.withConcreteReferenceEffects) hargs))
          hcounted)
        (ChildrenPresent.bindParams hchildren hcounted) hrun

/-- The checker accepts `jp decl next` with `fuel + 1` in check mode: the witness gives `decl` an
entry state `entry` with the variables of `state` and the parameters (`entryDomain`), the checker
accepts the body from `entry`, and, under the context with the join point
`⟨decl.params.toList, state.map (·.1), entry⟩`: when an `isShared` switch `sw` follows
(`resetSwitchOf?`), `entry` has the kinds of `ResetSwitch.entryKinds` and `resetSwitch` accepts
the switch from `state`; otherwise `entry` has the entry kinds of the parameters
(`paramEntryKind`) and the checker accepts `next` from `state`. -/
theorem checkCodeWithFuel_jp_entry {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out} (hsearch : ctx.search = false)
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out) :
    ∃ entry, ctx.entries.lookup decl.fvarId = some entry ∧
      entryDomain state decl.params.toList entry = true ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      match resetSwitchOf? fuel decl next with
      | some sw => sw.entryKinds entry = true ∧
          resetSwitch { ctx with joins := (decl.fvarId,
            ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } state decl.fvarId
            ⟨decl.params.toList, state.map (·.1), entry⟩ sw = .ok out
      | none => decl.params.toList.all (fun param => match entry.lookup param.fvarId with
            | some var => paramEntryKind param var
            | none => false) = true ∧
          checkCodeWithFuel fuel { ctx with joins := (decl.fvarId,
            ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } state next = .ok out := by
  simp only [checkCodeWithFuel, hsearch, Bool.false_eq_true, ↓reduceIte] at h
  cases hentry : ctx.entries.lookup decl.fvarId with
  | none => simp [hentry] at h
  | some entry =>
    simp only [hentry] at h
    obtain ⟨_, hdomain, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
    obtain ⟨_, hkinds, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
    obtain ⟨_, hbody, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
    refine ⟨entry, rfl, ?_, ?_, ?_⟩
    · unfold require at hdomain
      split at hdomain
      · assumption
      · cases hdomain
    · cases hrun : checkCodeWithFuel fuel ctx entry decl.value with
      | error e =>
        rw [hrun] at hbody
        cases hbody
      | ok o => exact ⟨o, rfl⟩
    · obtain ⟨program, witness, entries, joins, search⟩ := ctx
      simp only at hsearch
      subst hsearch
      cases hreset : resetSwitchOf? fuel decl next <;> simp only [hreset] at hkinds h ⊢ <;>
        unfold require at hkinds <;> split at hkinds <;> first | exact ⟨‹_›, h⟩ | cases hkinds

/-- `checkCodeWithFuel_jp_entry` when no `isShared` switch follows the join point. -/
theorem checkCodeWithFuel_joinPoint_entry {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = none) (hsearch : ctx.search = false)
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out) :
    ∃ entry, ctx.entries.lookup decl.fvarId = some entry ∧
      entryDomain state decl.params.toList entry = true ∧
      decl.params.toList.all (fun param => match entry.lookup param.fvarId with
        | some var => paramEntryKind param var
        | none => false) = true ∧
      (∃ outBody, checkCodeWithFuel fuel ctx entry decl.value = .ok outBody) ∧
      checkCodeWithFuel fuel { ctx with joins := (decl.fvarId,
        ⟨decl.params.toList, state.map (·.1), entry⟩) :: ctx.joins } state next = .ok out := by
  obtain ⟨entry, hentry, hdomain, hbody, h⟩ := checkCodeWithFuel_jp_entry hsearch h
  simp only [hswitch] at h
  exact ⟨entry, hentry, hdomain, h.1, hbody, h.2⟩

/-- A list that contains every element of a list `r` without duplicates and is no longer than
`r` has no other element. -/
theorem subset_of_length_le {α : Type} [BEq α] [LawfulBEq α] {l r : List α} (hr : r.Nodup)
    (hsub : r ⊆ l) (hlength : l.length ≤ r.length) : l ⊆ r := by
  intro x hx
  refine Classical.byContradiction fun hout => ?_
  have hsub' : r ⊆ l.erase x :=
    fun y hy => (List.mem_erase_of_ne fun hyx => hout (by rw [← hyx]; exact hy)).2 (hsub hy)
  have hle := hr.length_le_of_subset hsub'
  rw [List.length_erase_of_mem hx] at hle
  have hpos := List.length_pos_of_mem hx
  omega

/-- A list that contains every element of a list `r` without duplicates and is no longer than
`r` has no duplicates. -/
theorem nodup_of_length_le {α : Type} [BEq α] [LawfulBEq α] {l r : List α} (hr : r.Nodup)
    (hsub : r ⊆ l) (hlength : l.length ≤ r.length) : l.Nodup := by
  induction l generalizing r with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hshort : ¬ r ⊆ t := fun hsub' => by
      have := hr.length_le_of_subset hsub'
      simp at hlength
      omega
    have hnot : a ∉ t := fun hat => hshort fun y hy => by
      rcases List.mem_cons.1 (hsub hy) with rfl | hyt
      · exact hat
      · exact hyt
    have har : a ∈ r := Classical.byContradiction fun har => hshort fun y hy => by
      rcases List.mem_cons.1 (hsub hy) with rfl | hyt
      · exact absurd hy har
      · exact hyt
    refine List.nodup_cons.2 ⟨hnot, ih (hr.erase a) (fun y hy => ?_) ?_⟩
    · obtain ⟨hya, hyr⟩ := (hr.mem_erase_iff).1 hy
      rcases List.mem_cons.1 (hsub hyr) with rfl | hyt
      · exact absurd rfl hya
      · exact hyt
    · rw [List.length_erase_of_mem har]
      simp at hlength
      omega

/-- The checker's domain check at a join point (`entryDomain`: the entry state has one record
more than the state per parameter and a record for every variable of the state and every
parameter), with distinct variables of the state, distinct names of the parameters and no
variable of the state named as a parameter: the variables of the state and the parameters are
distinct, all among the variables of the entry state, which has no more records. -/
theorem entryDomain_required {state : Ownership.State} {params : List (Param .impure)}
    {entry : Ownership.Entry} (h : entryDomain state params entry = true)
    (hnodupState : (state.map (·.1)).Nodup) (hnodup : (params.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ params, x.name ≠ param.fvarId.name) :
    (state.map (·.1) ++ params.map (·.fvarId)).Nodup ∧
      state.map (·.1) ++ params.map (·.fvarId) ⊆ entry.map (·.1) ∧
      (entry.map (·.1)).length ≤ (state.map (·.1) ++ params.map (·.fvarId)).length := by
  simp only [entryDomain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hlength, hstate⟩, hparams⟩ := h
  have hnodupParams : (params.map (·.fvarId)).Nodup :=
    List.pairwise_map.2 ((List.pairwise_map.1 hnodup).imp fun hne heq =>
      hne (congrArg FVarId.name heq))
  refine ⟨List.nodup_append.2 ⟨hnodupState, hnodupParams, ?_⟩, fun x hx => ?_, by simp [hlength]⟩
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨param, hparam, rfl⟩ := List.mem_map.1 hy
    exact hfresh _ hx param hparam rfl
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.1 hx
      obtain ⟨other, hother, heq⟩ := hstate pair hpair
      exact List.mem_map.2 ⟨other, hother, by simpa using heq⟩
    · obtain ⟨param, hparam, rfl⟩ := List.mem_map.1 hx
      obtain ⟨other, hother, heq⟩ := hparams param hparam
      exact List.mem_map.2 ⟨other, hother, by simpa using heq⟩

/-- Under the premises of `entryDomain_required`, the entry state has no variable but those of the
state and the parameters. -/
theorem mem_of_entryDomain {state : Ownership.State} {params : List (Param .impure)}
    {entry : Ownership.Entry} (h : entryDomain state params entry = true)
    (hnodupState : (state.map (·.1)).Nodup) (hnodup : (params.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ params, x.name ≠ param.fvarId.name) :
    ∀ x ∈ entry.map (·.1), x ∈ state.map (·.1) ∨ x ∈ params.map (·.fvarId) :=
  have ⟨hr, hsub, hlength⟩ := entryDomain_required h hnodupState hnodup hfresh
  fun _ hx => List.mem_append.1 (subset_of_length_le hr hsub hlength hx)

/-- Under the premises of `entryDomain_required`, the variables of the entry state are distinct. -/
theorem nodup_of_entryDomain {state : Ownership.State} {params : List (Param .impure)}
    {entry : Ownership.Entry} (h : entryDomain state params entry = true)
    (hnodupState : (state.map (·.1)).Nodup) (hnodup : (params.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ state.map (·.1), ∀ param ∈ params, x.name ≠ param.fvarId.name) :
    (entry.map (·.1)).Nodup :=
  have ⟨hr, hsub, hlength⟩ := entryDomain_required h hnodupState hnodup hfresh
  nodup_of_length_le hr hsub hlength

end CertiLean.Source.Ownership.Invariant
