/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.ReuseBody

import all Lean.Compiler.LCNF.Basic

/-!
# The reuse switch that the ownership checker accepts

`reuseSwitch_spec`: a reuse switch `cases f` that the checker accepts (`reuseSwitch`) reads the
token `t` whose flag is `f`, with its origin and size, from the checker state
(`State.tokenOf?`), the switch off the alternatives (`reuseSwitchOf?`) and its join point, and
meets the conditions the checker requires of it: the size, the stores of the fast arm (at
distinct positions below the size, and every position it does not store holds the argument
projected from that position of the origin), the tag, the layout of the known constructor of
the origin, and the scalar stores of the slow arm (each stores the value projected from the same
slot of the origin; stated with the derived `==` of slots, as the checker tests it).

`Exec.storedFields_cell` and `Exec.reuseSwitch_fast_cell`: what the cell holds after the fast arm
of a reuse switch in `Runtime.model`, for a constructor object at the cell and stores at distinct
positions (as `reuseSwitch_spec` gives them): the header with the tag the arm sets, the same
scalar fields, the same number of object fields, the value of the stored argument at each stored
position and the old field at every other position. `Exec.storedFields_cellStores` and
`Exec.reuseSwitch_fast` (Source/Ownership/ReuseBody.lean) give only the stores (`CellStores`).
`Exec.storedFields_cell_of_eval` and `Exec.reuseSwitch_fast_cell_of_eval` are their converses,
with no run: when every store is at a position below the number of object fields, at distinct
positions, of an argument that evaluates to an object value, the stores exist, the cell then holds
the same, and every run of the body of the target from the state after the stores is a run of the
arm (of the switch).

`Exec.storedScalars_payload`, `Exec.reuseSwitch_slow_allocate` and
`Exec.reuseSwitch_slow_payload`: what the slow arm of a reuse switch allocates in `logicalModel`:
a constructor object with the header of the initial constructor object, the object fields the
arguments evaluate to and scalar regions of the lengths the constructor gives.
`Exec.storedScalars_allocation` and `Exec.reuseSwitch_slow` (Source/Ownership/ReuseBody.lean) give
only the header and the synchronous children.

`Exec.reuseSwitch_related`: for a reuse switch that the checker accepts, on a constructor without
scalar fields, with the fast arm in the counted run and the slow arm in the logical run, the states
at the join point are related by `RelRenamedOutside (reuseRename cell logical.next) dead`, from
`Values` of the checker state, `RelOutside dead` and `BelowNext dead` at the switch. It discharges
the premise of `Exec.reuseSwitch_reuse_allocate` (Source/Ownership/ReuseBody.lean) that the reused
cell is the allocated object up to its count. With scalar fields that premise can fail at the
join point: the fast arm keeps the old scalar fields, which the allocation has as `0`.
`Exec.reuseSwitch_related_of_cell` proves that relation from the stores of the fast arm, given as
a premise together with a property of the state after them; `Exec.reuseSwitch_related` takes
them from the counted run and `Exec.reuseSwitch_related_of_logical` from
`Exec.reuseSwitch_fast_cell_of_eval`, with no counted run: there every counted run of the body of
`r` from the state after the stores is a counted run of the switch.
-/

@[expose] public section

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- An accepted `require` has a true condition. -/
private theorem require_eq_ok {condition : Bool} {rule : Rule} {u : Unit}
    (h : require condition rule = .ok u) : condition = true := by
  cases condition
  · cases h
  · rfl

/-- An accepted reuse switch: the token `t` of the flag `cases.discr`, with its origin and size,
the switch `sw` that `reuseSwitchOf?` reads off the alternatives, its join point, the size of the
allocated constructor and of its arguments, the stores of the fast arm, the known constructor
`info` of the origin, whose layout is that of the allocation and whose tag is the allocation's
unless the fast arm sets it, and the scalar stores of the slow arm. -/
theorem reuseSwitch_spec {ctx : Ctx} {state : State} {fuel : Nat} {cases : Cases .impure}
    {out : Out} (h : reuseSwitch ctx state fuel cases = .ok out) :
    ∃ (t origin : FVarId) (size : Nat) (sw : ReuseSwitch) (join : Join) (info : CtorInfo),
      State.tokenOf? state cases.discr = some (t, origin, size) ∧
      reuseSwitchOf? fuel t cases.alts.toList = some sw ∧
      ctx.joins.lookup sw.target = some join ∧
      sw.info.size = size ∧ sw.args.length = size ∧
      (sw.stores.map (·.1)).Nodup ∧ (∀ store ∈ sw.stores, store.1 < size) ∧
      (∀ i, i < size → ∀ arg, sw.args[i]? = some arg →
        sw.stores.lookup i = some arg ∨
          sw.stores.lookup i = none ∧ ∃ y, arg = .fvar y ∧
            (State.get? state y).bind (·.field?) = some (origin, i)) ∧
      (State.get? state origin).bind (·.ctor?) = some info ∧
      info.size = sw.info.size ∧ info.usize = sw.info.usize ∧ info.ssize = sw.info.ssize ∧
      (sw.tag? = some sw.info.cidx ∨ sw.tag? = none ∧ info.cidx = sw.info.cidx) ∧
      ∀ store ∈ sw.scalars, ∃ slot, store.1 = some slot ∧
        ((State.get? state store.2).bind (·.slot?) == some (origin, slot)) = true := by
  unfold reuseSwitch at h
  split at h
  · rename_i t origin size htoken
    split at h
    · rename_i sw hsw
      split at h
      · rename_i join hjoin
        obtain ⟨_, hsizes, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        have hsizes := require_eq_ok hsizes
        obtain ⟨_, hself, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        have hself := require_eq_ok hself
        obtain ⟨_, htag, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
        have htag := require_eq_ok htag
        split at h
        · rename_i info hinfo
          obtain ⟨_, hlayout, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          have hlayout := require_eq_ok hlayout
          obtain ⟨_, hscalars, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
          have hscalars := require_eq_ok hscalars
          simp only [Bool.and_eq_true, beq_iff_eq] at hsizes
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hlayout
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hself
          obtain ⟨⟨hdistinct, hbelow⟩, hpositions⟩ := hself
          obtain ⟨⟨⟨hsize, husize⟩, hssize⟩, hcidx⟩ := hlayout
          refine ⟨t, origin, size, sw, join, info, htoken, hsw, hjoin, hsizes.1, hsizes.2,
            Invariant.nodup_of_distinct hdistinct, hbelow, ?_, hinfo, hsize, husize, hssize, ?_,
            ?_⟩
          · intro i hi arg harg
            have hi := hpositions i (List.mem_range.mpr hi)
            rw [harg] at hi
            cases hlookup : sw.stores.lookup i with
            | some value =>
              rw [hlookup] at hi
              exact .inl (congrArg some (beq_iff_eq.mp hi))
            | none =>
              rw [hlookup] at hi
              cases arg with
              | fvar y => exact .inr ⟨rfl, y, rfl, beq_iff_eq.mp hi⟩
              | erased => cases hi
              | type _ h => nomatch h
          · cases htag? : sw.tag? with
            | none =>
              rw [htag?] at hcidx
              simp only [Option.isSome_none, Bool.false_eq_true, false_or] at hcidx
              exact .inr ⟨rfl, hcidx⟩
            | some cidx =>
              rw [htag?] at htag
              simp only [Option.all_some, beq_iff_eq] at htag
              exact .inl (congrArg some htag)
          · intro store hstore
            have hstore' := List.all_eq_true.mp hscalars store hstore
            obtain ⟨slot?, y⟩ := store
            cases slot? with
            | none => cases hstore'
            | some slot => exact ⟨slot, rfl, hstore'⟩
        · cases h
      · cases h
    · cases h
  · cases h

end CertiLean.Source.Ownership

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- An argument evaluates the same way before and after a change of an object, which keeps the
locals. -/
private theorem EvalArg.replaceObject_iff {primitives : Runtime.Primitives}
    {state : Runtime.State} {address : Address} {object : HeapObject} {arg : Arg .impure}
    {value : Runtime.Value} :
    EvalArg (Runtime.model primitives) (state.replaceObject address object) arg value ↔
      EvalArg (Runtime.model primitives) state arg value := by
  constructor <;> intro h <;> rcases EvalArg.erased_or_fvar h with ⟨rfl, rfl⟩ | ⟨y, rfl, hread⟩
  all_goals first | exact .erased | exact .fvar hread

/-- The cell after an object store of the value of `v` at `i` and then stores at other
positions: the value of the stored argument at each stored position and the old field at every
other position. -/
private theorem storedFields_fields_cons {primitives : Runtime.Primitives}
    {state : Runtime.State} {address : Address} {object : HeapObject} {i : Nat}
    {v : Arg .impure} {value : Runtime.Value} {stores : List (Nat × Arg .impure)}
    {objectFields fields : List Runtime.Value} (hnotin : i ∉ stores.map (·.1))
    (hindex : i < objectFields.length)
    (hvalue : EvalArg (Runtime.model primitives) state v value)
    (hfields : ∀ j, (∃ arg value, stores.lookup j = some arg ∧
        EvalArg (Runtime.model primitives) (state.replaceObject address object) arg value ∧
          fields[j]? = some value) ∨
      stores.lookup j = none ∧ fields[j]? = (objectFields.set i value)[j]?) (j : Nat) :
    (∃ arg value, ((i, v) :: stores).lookup j = some arg ∧
        EvalArg (Runtime.model primitives) state arg value ∧ fields[j]? = some value) ∨
      ((i, v) :: stores).lookup j = none ∧ fields[j]? = objectFields[j]? := by
  by_cases hj : j = i
  · subst hj
    have hnone : stores.lookup j = none := by
      simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_eq]
      rintro _ member rfl
      exact hnotin (List.mem_map_of_mem member)
    refine Or.inl ⟨v, value, by simp [List.lookup], hvalue, ?_⟩
    rcases hfields j with ⟨arg, _, hlookupArg, _, _⟩ | ⟨_, hfield⟩
    · rw [hnone] at hlookupArg
      cases hlookupArg
    · rw [hfield]
      exact (by simp [hindex] : (objectFields.set j value)[j]? = some value)
  · have hji : (j == i) = false := by simpa using hj
    have hcons : ((i, v) :: stores).lookup j = stores.lookup j := by
      simp only [List.lookup, hji]
    rcases hfields j with ⟨arg, value', hlookupArg, hvalue', hfield⟩ | ⟨hlookupArg, hfield⟩
    · exact Or.inl ⟨arg, value', by rw [hcons]; exact hlookupArg,
        EvalArg.replaceObject_iff.mp hvalue', hfield⟩
    · refine Or.inr ⟨by rw [hcons]; exact hlookupArg, ?_⟩
      rw [hfield]
      simp [Ne.symm hj]

/-- A run of the fast arm `(oset t[i] := v)*; jmp r t` of the reuse switch (`storedFields`) in
`Runtime.model`, with `t` bound to `.heap cell` and a constructor object at `cell`, stores at
distinct positions (`Nodup`) into `cell` (`CellStores`), and continues with the body of `r` with
its parameters bound to `.heap cell`. After the stores, `cell` holds the constructor with the same
header and scalar fields, the same number of object fields, the value of the stored argument at
each stored position and the old field at every other position. -/
theorem Exec.storedFields_cell {primitives : Runtime.Primitives} {joins : JoinEnv}
    {t r : FVarId} {cell : Address} :
    ∀ {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
      {state : Runtime.State} {result : ExecResult (Runtime.model primitives)}
      {header : Runtime.Header} {objectFields : List Runtime.Value} {usizeFields : List UInt64}
      {scalarBytes : List UInt8},
      storedFields t fuel code = some (stores, r) →
      (stores.map (·.1)).Nodup →
      state.read t = some (.heap cell) →
      state.heap cell = some ⟨header, .constructor objectFields usizeFields scalarBytes⟩ →
      Exec (Runtime.model primitives) joins state code result →
      ∃ (stored : Runtime.State) (decl : FunDecl .impure) (atEntry : Runtime.State)
        (fields : List Runtime.Value),
        CellStores cell state stored ∧
        stored.heap cell = some ⟨header, .constructor fields usizeFields scalarBytes⟩ ∧
        fields.length = objectFields.length ∧
        (∀ i, (∃ arg value, stores.lookup i = some arg ∧
            EvalArg (Runtime.model primitives) state arg value ∧ fields[i]? = some value) ∨
          stores.lookup i = none ∧ fields[i]? = objectFields[i]?) ∧
        joins r = some decl ∧
        bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
          some atEntry ∧
        Exec (Runtime.model primitives) joins atEntry decl.value result
  | 0, _, _, _, _, _, _, _, _, hparse, _, _, _, _ => by simp [storedFields] at hparse
  | fuel + 1, _, _, state, _, header, objectFields, usizeFields, scalarBytes, hparse, hnodup, ht,
      hcell, hexec => by
    rcases storedFields_succ_eq_some hparse with
      ⟨i, v, next, stores', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨object, value, middle, hobject, hvalue, hset, hnext⟩ :=
        (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp hexec
      change Runtime.Value at value
      change state.read t = _ at hobject
      rw [ht] at hobject
      obtain rfl := Option.some.inj hobject
      change ObjectSet _ _ _ state middle at hset
      cases hset with
      | constructor hlookup hpayload hindex hvalueObject =>
        rw [hcell] at hlookup
        obtain rfl := Option.some.inj hlookup
        have hpayload' : Payload.constructor objectFields usizeFields scalarBytes = _ := hpayload
        injection hpayload' with h1 h2 h3
        subst h1 h2 h3
        simp only [List.map_cons, List.nodup_cons] at hnodup
        obtain ⟨hnotin, hnodup'⟩ := hnodup
        have hcell' : (state.replaceObject cell
            (HeapObject.withObjectField ⟨header, .constructor objectFields usizeFields scalarBytes⟩
              i value)).heap cell =
            some ⟨header, .constructor (objectFields.set i value) usizeFields scalarBytes⟩ :=
          Heap.insert_self _ _ _
        have ht' : (state.replaceObject cell
            (HeapObject.withObjectField ⟨header, .constructor objectFields usizeFields scalarBytes⟩
              i value)).read t = some (.heap cell) := ht
        obtain ⟨stored, decl, atEntry, fields, hstores, hstoredCell, hlength, hfields, hjoin,
            hbind, hbody⟩ := Exec.storedFields_cell hrest hnodup' ht' hcell' hnext
        exact ⟨stored, decl, atEntry, fields,
          .objectSet (.constructor hcell rfl hindex hvalueObject) hstores, hstoredCell,
          by rw [hlength, List.length_set], storedFields_fields_cons hnotin hindex hvalue hfields,
          hjoin, hbind, hbody⟩
    · obtain ⟨decl, values, atEntry, hjoin, hevals, hbind, hbody⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp hexec
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hnil =>
        cases hnil
        cases hfirst with
        | fvar hfirst =>
          change state.read t = _ at hfirst
          rw [ht] at hfirst
          obtain rfl := Option.some.inj hfirst
          exact ⟨state, decl, atEntry, objectFields, .nil state, hcell, rfl,
            fun _ => Or.inr ⟨rfl, rfl⟩, hjoin, hbind, hbody⟩

/-- The converse of `Exec.storedFields_cell`: from a state in which `t` is bound to `.heap cell`,
`cell` holds a constructor object, and every store of the fast arm `(oset t[i] := v)*; jmp r t`
(`storedFields`) is at a position below the number of object fields, at distinct positions
(`Nodup`), of an argument that evaluates to an object value, there are the stores into `cell`
(`CellStores`) after which `cell` holds the constructor with the same header and scalar fields,
the same number of object fields, the value of the stored argument at each stored position and
the old field at every other position; and every run of the body of `r` with its parameters bound
to `.heap cell` at that state is a run of the arm, in `Runtime.model`. -/
theorem Exec.storedFields_cell_of_eval {primitives : Runtime.Primitives} {joins : JoinEnv}
    {t r : FVarId} {cell : Address} :
    ∀ {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
      {state : Runtime.State} {header : Runtime.Header} {objectFields : List Runtime.Value}
      {usizeFields : List UInt64} {scalarBytes : List UInt8},
      storedFields t fuel code = some (stores, r) →
      (stores.map (·.1)).Nodup →
      state.read t = some (.heap cell) →
      state.heap cell = some ⟨header, .constructor objectFields usizeFields scalarBytes⟩ →
      (∀ store ∈ stores, store.1 < objectFields.length ∧
        ∃ value : Runtime.Value,
          EvalArg (Runtime.model primitives) state store.2 value ∧ value.IsObject) →
      ∃ (stored : Runtime.State) (fields : List Runtime.Value),
        CellStores cell state stored ∧
        stored.heap cell = some ⟨header, .constructor fields usizeFields scalarBytes⟩ ∧
        fields.length = objectFields.length ∧
        (∀ i, (∃ arg value, stores.lookup i = some arg ∧
            EvalArg (Runtime.model primitives) state arg value ∧ fields[i]? = some value) ∨
          stores.lookup i = none ∧ fields[i]? = objectFields[i]?) ∧
        ∀ {decl : FunDecl .impure} {atEntry : Runtime.State}
          {result : ExecResult (Runtime.model primitives)},
          joins r = some decl →
          bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
            some atEntry →
          Exec (Runtime.model primitives) joins atEntry decl.value result →
          Exec (Runtime.model primitives) joins state code result
  | 0, _, _, _, _, _, _, _, hparse, _, _, _, _ => by simp [storedFields] at hparse
  | fuel + 1, _, _, state, header, objectFields, usizeFields, scalarBytes, hparse, hnodup, ht,
      hcell, hevals => by
    rcases storedFields_succ_eq_some hparse with
      ⟨i, v, next, stores', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨hindex, value, hvalue, hvalueObject⟩ := hevals (i, v) (List.mem_cons.mpr (.inl rfl))
      simp only [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hnotin, hnodup'⟩ := hnodup
      have hset : ObjectSet (.heap cell) i value state (state.replaceObject cell
          (HeapObject.withObjectField ⟨header, .constructor objectFields usizeFields scalarBytes⟩
            i value)) :=
        .constructor hcell rfl hindex hvalueObject
      have hcell' : (state.replaceObject cell
          (HeapObject.withObjectField ⟨header, .constructor objectFields usizeFields scalarBytes⟩
            i value)).heap cell =
          some ⟨header, .constructor (objectFields.set i value) usizeFields scalarBytes⟩ :=
        Heap.insert_self _ _ _
      have ht' : (state.replaceObject cell
          (HeapObject.withObjectField ⟨header, .constructor objectFields usizeFields scalarBytes⟩
            i value)).read t = some (.heap cell) := ht
      obtain ⟨stored, fields, hstores, hstoredCell, hlength, hfields, hrun⟩ :=
        Exec.storedFields_cell_of_eval hrest hnodup' ht' hcell' fun store hstore => by
          obtain ⟨hlt, value', hvalue', hobject'⟩ := hevals store (List.mem_cons_of_mem _ hstore)
          exact ⟨by rw [List.length_set]; exact hlt, value', EvalArg.replaceObject_iff.mpr hvalue',
            hobject'⟩
      refine ⟨stored, fields, .objectSet hset hstores, hstoredCell,
        by rw [hlength, List.length_set], storedFields_fields_cons hnotin hindex hvalue hfields,
        fun hjoin hbind hbody => ?_⟩
      exact (Exec.objectSet_iff _ _ _ _ _ _ _ _).mpr
        ⟨.heap cell, value, _, ht, hvalue, hset, hrun hjoin hbind hbody⟩
    · refine ⟨state, objectFields, .nil state, hcell, rfl, fun _ => Or.inr ⟨rfl, rfl⟩,
        fun hjoin hbind hbody => ?_⟩
      exact (Exec.jump_iff _ _ _ _ _ _).mpr
        ⟨_, [.heap cell], _, hjoin, by rw [hargs]; exact .cons (.fvar ht) .nil, hbind, hbody⟩

/-- A run of the reuse switch `cases f` (`reuseSwitchOf?` on the token `t`) in `Runtime.model`
with `f` bound to `0`, `t` to `.heap cell` and a constructor object at `cell` takes the fast arm.
When it stores at distinct positions, it stores into `cell` (`CellStores`) and continues with the
body of the target with its parameters bound to `.heap cell`. Then `cell` holds the constructor
with the tag the arm sets (or the old tag), the same scalar fields, the same number of object
fields, the value of the stored argument at each stored position and the old field at every other
position. -/
theorem Exec.reuseSwitch_fast_cell {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {cell : Address}
    {state : Runtime.State} {result : ExecResult (Runtime.model primitives)}
    {header : Runtime.Header} {objectFields : List Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hnodup : (sw.stores.map (·.1)).Nodup)
    (hflag : state.read cases.discr = some (.scalar (.uint8 0)))
    (ht : state.read t = some (.heap cell))
    (hcell : state.heap cell = some ⟨header, .constructor objectFields usizeFields scalarBytes⟩)
    (hexec : Exec (Runtime.model primitives) joins state (.cases cases) result) :
    ∃ (stored : Runtime.State) (decl : FunDecl .impure) (atEntry : Runtime.State)
      (fields : List Runtime.Value),
      CellStores cell state stored ∧
      stored.heap cell = some ⟨{ header with tag := sw.tag?.getD header.tag },
        .constructor fields usizeFields scalarBytes⟩ ∧
      fields.length = objectFields.length ∧
      (∀ i, (∃ arg value, sw.stores.lookup i = some arg ∧
          EvalArg (Runtime.model primitives) state arg value ∧ fields[i]? = some value) ∨
        sw.stores.lookup i = none ∧ fields[i]? = objectFields[i]?) ∧
      joins sw.target = some decl ∧
      bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
        some atEntry ∧
      Exec (Runtime.model primitives) joins atEntry decl.value result := by
  obtain ⟨fastInfo, slowInfo, fast, next, args, halts, hfastCidx, -, hfast, -, -, -⟩ :=
    reuseSwitchOf?_eq_some hswitch
  obtain ⟨discr, tag, body, hdiscr, htag, hselect, hbody⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp hexec
  change state.read cases.discr = _ at hdiscr
  rw [hflag] at hdiscr
  obtain rfl := Option.some.inj hdiscr
  obtain rfl := Option.some.inj ((Runtime.Value.readTag?_uint8 _ _ _).symm.trans htag)
  rw [halts] at hselect
  have hsel : selectAlt? 0
      [Alt.ctorAlt fastInfo fast, Alt.ctorAlt slowInfo (.let sw.alloc next)] = some fast := by
    simp [selectAlt?, findCtorBody?, hfastCidx]
  obtain rfl := Option.some.inj (hselect.symm.trans hsel)
  rcases hfast with ⟨tag, code, rfl, htag?, hcode⟩ | ⟨htag?, hfast⟩
  · obtain ⟨object, middle, hobject, hset, hnext⟩ := (Exec.setTag_iff _ _ _ _ _ _ _).mp hbody
    change state.read t = _ at hobject
    rw [ht] at hobject
    obtain rfl := Option.some.inj hobject
    change SetTag _ _ state middle at hset
    cases hset with
    | constructor hlookup _ =>
      rw [hcell] at hlookup
      obtain rfl := Option.some.inj hlookup
      have hcell' : (state.replaceObject cell
          (HeapObject.withTag ⟨header, .constructor objectFields usizeFields scalarBytes⟩
            tag)).heap cell =
          some ⟨{ header with tag }, .constructor objectFields usizeFields scalarBytes⟩ :=
        Heap.insert_self _ _ _
      have ht' : (state.replaceObject cell
          (HeapObject.withTag ⟨header, .constructor objectFields usizeFields scalarBytes⟩
            tag)).read t = some (.heap cell) := ht
      obtain ⟨stored, decl, atEntry, fields, hstores, hstoredCell, hlength, hfields, hjoin,
          hbind, hbody⟩ := Exec.storedFields_cell hcode hnodup ht' hcell' hnext
      refine ⟨stored, decl, atEntry, fields, .setTag (.constructor hcell rfl) hstores,
        by rw [htag?]; exact hstoredCell, hlength, fun i => ?_, hjoin, hbind, hbody⟩
      rcases hfields i with ⟨arg, value, hlookupArg, hvalue, hfield⟩ | hrest
      · exact Or.inl ⟨arg, value, hlookupArg, EvalArg.replaceObject_iff.mp hvalue, hfield⟩
      · exact Or.inr hrest
  · obtain ⟨stored, decl, atEntry, fields, hstores, hstoredCell, hlength, hfields, hjoin,
        hbind, hbody⟩ := Exec.storedFields_cell hfast hnodup ht hcell hbody
    exact ⟨stored, decl, atEntry, fields, hstores, by rw [htag?]; exact hstoredCell, hlength,
      hfields, hjoin, hbind, hbody⟩

/-- The converse of `Exec.reuseSwitch_fast_cell`: from a state in which the flag `f` of the reuse
switch `cases f` (`reuseSwitchOf?` on the token `t`) is bound to `0`, `t` to `.heap cell`,
`cell` holds a constructor object, and every store of the fast arm is at a position below the
number of object fields, at distinct positions, of an argument that evaluates to an object value,
there are the stores into `cell` (`CellStores`) after which `cell` holds the constructor with the
tag the arm sets (or the old tag), the same scalar fields, the same number of object fields, the
value of the stored argument at each stored position and the old field at every other position;
and every run of the body of the target with its parameters bound to `.heap cell` at that state
is a run of the switch, in `Runtime.model`. -/
theorem Exec.reuseSwitch_fast_cell_of_eval {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {cell : Address}
    {state : Runtime.State} {header : Runtime.Header} {objectFields : List Runtime.Value}
    {usizeFields : List UInt64} {scalarBytes : List UInt8}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hnodup : (sw.stores.map (·.1)).Nodup)
    (hflag : state.read cases.discr = some (.scalar (.uint8 0)))
    (ht : state.read t = some (.heap cell))
    (hcell : state.heap cell = some ⟨header, .constructor objectFields usizeFields scalarBytes⟩)
    (hevals : ∀ store ∈ sw.stores, store.1 < objectFields.length ∧
      ∃ value : Runtime.Value,
        EvalArg (Runtime.model primitives) state store.2 value ∧ value.IsObject) :
    ∃ (stored : Runtime.State) (fields : List Runtime.Value),
      CellStores cell state stored ∧
      stored.heap cell = some ⟨{ header with tag := sw.tag?.getD header.tag },
        .constructor fields usizeFields scalarBytes⟩ ∧
      fields.length = objectFields.length ∧
      (∀ i, (∃ arg value, sw.stores.lookup i = some arg ∧
          EvalArg (Runtime.model primitives) state arg value ∧ fields[i]? = some value) ∨
        sw.stores.lookup i = none ∧ fields[i]? = objectFields[i]?) ∧
      ∀ {decl : FunDecl .impure} {atEntry : Runtime.State}
        {result : ExecResult (Runtime.model primitives)},
        joins sw.target = some decl →
        bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
          some atEntry →
        Exec (Runtime.model primitives) joins atEntry decl.value result →
        Exec (Runtime.model primitives) joins state (.cases cases) result := by
  obtain ⟨fastInfo, slowInfo, fast, next, args, halts, hfastCidx, -, hfast, -, -, -⟩ :=
    reuseSwitchOf?_eq_some hswitch
  have hsel : selectAlt? 0
      [Alt.ctorAlt fastInfo fast, Alt.ctorAlt slowInfo (.let sw.alloc next)] = some fast := by
    simp [selectAlt?, findCtorBody?, hfastCidx]
  -- A run of the fast arm is a run of the switch.
  have hcases : ∀ {result : ExecResult (Runtime.model primitives)},
      Exec (Runtime.model primitives) joins state fast result →
      Exec (Runtime.model primitives) joins state (.cases cases) result := fun hbody =>
    (Exec.cases_iff _ _ _ _ _).mpr
      ⟨.scalar (.uint8 0), 0, fast, hflag, Runtime.Value.readTag?_uint8 _ _ _,
        by rw [halts]; exact hsel, hbody⟩
  rcases hfast with ⟨tag, code, rfl, htag?, hcode⟩ | ⟨htag?, hfast⟩
  · have hset : SetTag (.heap cell) tag state (state.replaceObject cell
        (HeapObject.withTag ⟨header, .constructor objectFields usizeFields scalarBytes⟩ tag)) :=
      .constructor hcell rfl
    have hcell' : (state.replaceObject cell
        (HeapObject.withTag ⟨header, .constructor objectFields usizeFields scalarBytes⟩
          tag)).heap cell =
        some ⟨{ header with tag }, .constructor objectFields usizeFields scalarBytes⟩ :=
      Heap.insert_self _ _ _
    have ht' : (state.replaceObject cell
        (HeapObject.withTag ⟨header, .constructor objectFields usizeFields scalarBytes⟩
          tag)).read t = some (.heap cell) := ht
    obtain ⟨stored, fields, hstores, hstoredCell, hlength, hfields, hrun⟩ :=
      Exec.storedFields_cell_of_eval hcode hnodup ht' hcell' fun store hstore => by
        obtain ⟨hlt, value, hvalue, hobject⟩ := hevals store hstore
        exact ⟨hlt, value, EvalArg.replaceObject_iff.mpr hvalue, hobject⟩
    refine ⟨stored, fields, .setTag hset hstores, by rw [htag?]; exact hstoredCell, hlength,
      fun i => ?_, fun hjoin hbind hbody => hcases ((Exec.setTag_iff _ _ _ _ _ _ _).mpr
        ⟨.heap cell, _, ht, hset, hrun hjoin hbind hbody⟩)⟩
    rcases hfields i with ⟨arg, value, hlookupArg, hvalue, hfield⟩ | hrest
    · exact Or.inl ⟨arg, value, hlookupArg, EvalArg.replaceObject_iff.mp hvalue, hfield⟩
    · exact Or.inr hrest
  · obtain ⟨stored, fields, hstores, hstoredCell, hlength, hfields, hrun⟩ :=
      Exec.storedFields_cell_of_eval hfast hnodup ht hcell hevals
    exact ⟨stored, fields, hstores, by rw [htag?]; exact hstoredCell, hlength, hfields,
      fun hjoin hbind hbody => hcases (hrun hjoin hbind hbody)⟩

/-- A run of the scalar stores `(sset a | uset a)*; jmp r a` of the slow arm of the reuse switch
(`storedScalars`) in `logicalModel`, from an `Allocation` of a constructor object `object` with
`a` bound to `.heap logical.next`, is an `Allocation` of a constructor object with the header and
the object fields of `object` and scalar regions of the lengths of those of `object`, and
continues with the body of `r` with its parameters bound to `.heap logical.next`. -/
theorem Exec.storedScalars_payload {primitives : Runtime.Primitives} {joins : JoinEnv}
    {a r : FVarId} {dead : List Name} {logical : Runtime.State}
    {objectFields : List Runtime.Value} :
    ∀ {fuel : Nat} {code : Code .impure} {ys : List (Option Slot × FVarId)}
      {state : Runtime.State} {object : HeapObject} {usizeFields : List UInt64}
      {scalarBytes : List UInt8} {result : ExecResult (logicalModel primitives)},
      storedScalars a fuel code = some (ys, r) →
      Allocation dead logical state object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
      state.read a = some (.heap logical.next) →
      Exec (logicalModel primitives) joins state code result →
      ∃ (stored : Runtime.State) (object' : HeapObject) (usizeFields' : List UInt64)
        (scalarBytes' : List UInt8) (decl : FunDecl .impure) (atEntry : Runtime.State),
        Allocation dead logical stored object' ∧ object'.header = object.header ∧
        object'.payload = .constructor objectFields usizeFields' scalarBytes' ∧
        usizeFields'.length = usizeFields.length ∧ scalarBytes'.length = scalarBytes.length ∧
        joins r = some decl ∧
        bindParams (logicalModel primitives) decl.params.toList [.heap logical.next] stored =
          some atEntry ∧
        Exec (logicalModel primitives) joins atEntry decl.value result
  | 0, _, _, _, _, _, _, _, hparse, _, _, _, _ => by simp [storedScalars] at hparse
  | fuel + 1, _, _, state, object, usizeFields, scalarBytes, _, hparse, halloc, hpayload, ha,
      hexec => by
    rcases storedScalars_succ_eq_some hparse with
      ⟨i, offset, y, type, next, ys', rfl, hrest, rfl⟩ | ⟨i, y, next, ys', rfl, hrest, rfl⟩ |
        ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨target, _, middle, htarget, _, hset, hnext⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      change state.read a = _ at htarget
      rw [ha] at htarget
      obtain rfl := Option.some.inj htarget
      change ScalarSet _ _ _ _ _ _ state middle at hset
      have hstore : ∀ (offset : Nat) (bytes : List UInt8),
          (object.withScalarBytes offset bytes).payload =
            .constructor objectFields usizeFields (replaceRange scalarBytes offset bytes) :=
        fun _ _ => by simp [HeapObject.withScalarBytes, hpayload]
      cases hset with
      | constructor hlookup hpayload' _ _ _ hbound =>
        rw [halloc.lookup] at hlookup
        obtain rfl := Option.some.inj hlookup
        rw [hpayload] at hpayload'
        obtain ⟨-, -, rfl⟩ := Payload.constructor.inj hpayload'
        obtain ⟨stored, object', usizeFields', scalarBytes', decl, atEntry, halloc', hheader,
          hpayload'', husize, hscalar, hjoin, hbind, hbody⟩ :=
          Exec.storedScalars_payload hrest (halloc.replaceObject _) (hstore _ _) ha hnext
        exact ⟨stored, object', usizeFields', scalarBytes', decl, atEntry, halloc',
          hheader.trans (HeapObject.withScalarBytes_header _ _ _), hpayload'', husize,
          hscalar.trans (List.length_replaceRange _ _ _ hbound), hjoin, hbind, hbody⟩
    · obtain ⟨target, _, middle, htarget, _, hset, hnext⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp hexec
      change state.read a = _ at htarget
      rw [ha] at htarget
      obtain rfl := Option.some.inj htarget
      change USizeSet _ _ _ state middle at hset
      have hstore : ∀ (index : Nat) (value : UInt64),
          (object.withUSizeField index value).payload =
            .constructor objectFields (usizeFields.set index value) scalarBytes :=
        fun _ _ => by simp [HeapObject.withUSizeField, hpayload]
      cases hset with
      | constructor hlookup _ _ _ =>
        rw [halloc.lookup] at hlookup
        obtain rfl := Option.some.inj hlookup
        obtain ⟨stored, object', usizeFields', scalarBytes', decl, atEntry, halloc', hheader,
          hpayload'', husize, hscalar, hjoin, hbind, hbody⟩ :=
          Exec.storedScalars_payload hrest (halloc.replaceObject _) (hstore _ _) ha hnext
        exact ⟨stored, object', usizeFields', scalarBytes', decl, atEntry, halloc',
          hheader.trans (HeapObject.withUSizeField_header _ _ _), hpayload'',
          by rw [husize]; simp, hscalar, hjoin, hbind, hbody⟩
    · obtain ⟨decl, values, atEntry, hjoin, hevals, hbind, hbody⟩ :=
        (Exec.jump_iff _ _ _ _ _ _).mp hexec
      rw [hargs] at hevals
      cases hevals with
      | cons hfirst hnil =>
        cases hnil
        cases hfirst with
        | fvar hfirst =>
          change state.read a = _ at hfirst
          rw [ha] at hfirst
          obtain rfl := Option.some.inj hfirst
          exact ⟨state, object, usizeFields, scalarBytes, decl, atEntry, halloc, rfl, hpayload,
            rfl, rfl, hjoin, hbind, hbody⟩

/-- The start of a run of the reuse switch `cases f` (`reuseSwitchOf?`) in `logicalModel` with `f`
bound to `1` and a constructor with a runtime field: the slow arm evaluates the arguments to
`values`, allocates the initial constructor object with the fields `values` at `state.next`,
binds the allocated variable to it and runs the scalar stores (`storedScalars`). -/
theorem Exec.reuseSwitch_slow_allocate {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {state : Runtime.State}
    {result : ExecResult (logicalModel primitives)}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hflag : state.read cases.discr = some (.scalar (.uint8 1)))
    (hreference : sw.info.isScalar = false)
    (hexec : Exec (logicalModel primitives) joins state (.cases cases) result) :
    ∃ (values : List Runtime.Value) (next : Code .impure),
      EvalArgs (logicalModel primitives) state sw.args values ∧
      storedScalars sw.alloc.fvarId fuel next = some (sw.scalars, sw.target) ∧
      Exec (logicalModel primitives) joins
        (State.write (state.allocate (HeapObject.initialConstructor sw.info values)).1
          sw.alloc.fvarId (.heap state.next)) next result := by
  obtain ⟨fastInfo, slowInfo, fast, next, args, halts, hfastCidx, hslowCidx, -, hvalue, hargs,
    hscalars⟩ := reuseSwitchOf?_eq_some hswitch
  obtain ⟨discr, tag, body, hdiscr, htag, hselect, hbody⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp hexec
  change state.read cases.discr = _ at hdiscr
  rw [hflag] at hdiscr
  obtain rfl := Option.some.inj hdiscr
  obtain rfl := Option.some.inj ((Runtime.Value.readTag?_uint8 _ _ _).symm.trans htag)
  rw [halts] at hselect
  have hsel : selectAlt? 1 [Alt.ctorAlt fastInfo fast, Alt.ctorAlt slowInfo (.let sw.alloc next)] =
      some (.let sw.alloc next) := by
    simp [selectAlt?, findCtorBody?, hfastCidx, hslowCidx]
  obtain rfl := Option.some.inj (hselect.symm.trans hsel)
  obtain ⟨allocState, value, heval, hnext⟩ := (Exec.let_iff _ _ _ _ _ _).mp hbody
  rw [hvalue] at heval
  obtain ⟨values, hevals, hctor⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp heval
  have hctor' : State.allocateConstructor state sw.info values = (allocState, value) :=
    (ConstructorAllocation.reference_iff hreference).mp hctor
  simp only [State.allocateConstructor, State.allocate] at hctor'
  obtain ⟨rfl, rfl⟩ := hctor'
  exact ⟨values, next, hargs ▸ hevals, hscalars, hnext⟩

/-- A run of the reuse switch `cases f` (`reuseSwitchOf?`) in `logicalModel` with `f` bound to
`1` and a constructor with a runtime field takes the slow arm: it evaluates the arguments to
`values`, allocates at `state.next` an object with the header of the initial constructor
object, the object fields `values` and scalar regions of the lengths the constructor gives
(`Allocation` outside the name of the allocated variable), and continues with the body of the
target with its parameters bound to `.heap state.next`. -/
theorem Exec.reuseSwitch_slow_payload {primitives : Runtime.Primitives} {joins : JoinEnv}
    {fuel : Nat} {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {state : Runtime.State}
    {result : ExecResult (logicalModel primitives)}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hflag : state.read cases.discr = some (.scalar (.uint8 1)))
    (hreference : sw.info.isScalar = false)
    (hexec : Exec (logicalModel primitives) joins state (.cases cases) result) :
    ∃ (values : List Runtime.Value) (stored : Runtime.State) (allocated : HeapObject)
      (usizeFields : List UInt64) (scalarBytes : List UInt8) (decl : FunDecl .impure)
      (atEntry : Runtime.State),
      EvalArgs (logicalModel primitives) state sw.args values ∧
      Allocation [sw.alloc.fvarId.name] state stored allocated ∧
      allocated.header = (HeapObject.initialConstructor sw.info values).header ∧
      allocated.payload = .constructor values usizeFields scalarBytes ∧
      usizeFields.length = sw.info.usize ∧ scalarBytes.length = sw.info.ssize ∧
      joins sw.target = some decl ∧
      bindParams (logicalModel primitives) decl.params.toList [.heap state.next] stored =
        some atEntry ∧
      Exec (logicalModel primitives) joins atEntry decl.value result := by
  obtain ⟨values, next, hevals, hscalars, hnext⟩ :=
    Exec.reuseSwitch_slow_allocate hswitch hflag hreference hexec
  obtain ⟨stored, allocated, usizeFields, scalarBytes, decl, atEntry, halloc, hheader,
    hpayload, husize, hscalar, hjoin, hbind, hbody⟩ :=
    Exec.storedScalars_payload hscalars
      ((Allocation.allocate [sw.alloc.fvarId.name] state
        (HeapObject.initialConstructor sw.info values)).write (List.mem_singleton_self _)
          (.heap state.next)) rfl (by simp [State.read, State.write]) hnext
  exact ⟨values, stored, allocated, usizeFields, scalarBytes, decl, atEntry, hevals, halloc,
    hheader, hpayload, by rw [husize]; simp, by rw [hscalar]; simp, hjoin, hbind, hbody⟩

/-- Each argument of an evaluated argument list evaluates to the value at its position. -/
private theorem EvalArgs.getElem? {rt : RuntimeModel} {state : rt.State} :
    ∀ {args : List (Arg .impure)} {values : List rt.Value}, EvalArgs rt state args values →
      ∀ {i : Nat} {arg : Arg .impure}, args[i]? = some arg →
        ∃ value, values[i]? = some value ∧ EvalArg rt state arg value
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hfirst _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hfirst⟩
  | _, _, .cons _ hrest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact EvalArgs.getElem? hrest h

/-- An argument that is erased or a variable outside `dead` has the same value in the counted
run and in the logical run of states related by `RelOutside dead`. -/
private theorem EvalArg.eq_of_relOutside {primitives logicalPrimitives : Runtime.Primitives}
    {dead : List Name} {logical counted : Runtime.State} (hrel : RelOutside dead logical counted)
    {arg : Arg .impure} {value value' : Runtime.Value} (hdead : ∀ y, arg = .fvar y → y.name ∉ dead)
    (h : EvalArg (Runtime.model primitives) counted arg value)
    (h' : EvalArg (logicalModel logicalPrimitives) logical arg value') : value = value' := by
  rcases EvalArg.erased_or_fvar h with ⟨rfl, rfl⟩ | ⟨y, rfl, hread⟩
  · rcases EvalArg.erased_or_fvar h' with ⟨-, rfl⟩ | ⟨_, hy, -⟩
    · rfl
    · cases hy
  · rcases EvalArg.erased_or_fvar h' with ⟨hy, -⟩ | ⟨_, hy, hread'⟩
    · cases hy
    · cases hy
      have hsame : counted.read y = logical.read y := hrel.read y (hdead y rfl)
      exact Option.some.inj (hread.symm.trans (hsame.trans hread'))

/-- The relation at the join point of a reuse switch `cases f` that the checker accepts
(`reuseSwitch`) in the body of a `resetjp`, for a constructor without scalar fields, from the
stores of the fast arm in the counted state and a run of the slow arm in the logical run (`f`
bound to `1`, the origin of the token `t` of `f` to `.heap cell`). `hfast` gives, for the
constructor object at `cell` with its object fields as many as the size of the switch, and stores
at distinct positions below that size, a state `stored` with a property `P`, the stores into `cell`
(`CellStores`) and what `cell` then holds: the tag the arm sets (or the old tag), the same number
of object fields, the value of the stored argument at each stored position and the old field at
every other position. From `Values` of the checker state, `RelOutside dead` and `BelowNext dead`,
when the allocated variable is dead, no argument of the constructor is dead and the cell's header
records the size of the constructor: the logical run allocates at `logical.next` (`Allocation`)
and continues with the body of the target `r`, whose one parameter is bound to `.heap
logical.next`, and the states at the entry of `r` with that parameter bound to `.heap cell` after
the stores and to `.heap logical.next` after the allocation are related by
`RelRenamedOutside (reuseRename cell logical.next) dead`; and `cell` after the stores holds,
up to its count, the initial constructor object of the logical values of the arguments. -/
theorem Exec.reuseSwitch_related_of_cell {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {cases : Cases .impure} {dead : List Name}
    {t origin : FVarId} {size : Nat} {sw : ReuseSwitch} {cell : Address} {object : HeapObject}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)} {P : Runtime.State → Prop}
    (hcheck : reuseSwitch ctx checked fuel cases = .ok out)
    (hvalues : Values byteOrder checked logical counted)
    (hrel : RelOutside dead logical counted) (hbelow : BelowNext dead logical)
    (hflagLogical : logical.read cases.discr = some (.scalar (.uint8 1)))
    (htoken : Source.Ownership.State.tokenOf? checked cases.discr = some (t, origin, size))
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (horigin : logical.read origin = some (.heap cell))
    (hcell : counted.heap cell = some object) (hother : object.header.other = sw.info.size)
    (hscalarFree : sw.info.usize = 0 ∧ sw.info.ssize = 0)
    (hreference : sw.info.isScalar = false) (hdead : sw.alloc.fvarId.name ∈ dead)
    (hargs : ∀ y, Arg.fvar y ∈ sw.args → y.name ∉ dead)
    (hjoins : logicalJoins sw.target = joins sw.target)
    (hfast : ∀ {objectFields : List Runtime.Value},
      object.payload = .constructor objectFields [] [] → objectFields.length = size →
      (sw.stores.map (·.1)).Nodup → (∀ store ∈ sw.stores, store.1 < size) →
      ∃ (stored : Runtime.State) (fields : List Runtime.Value), P stored ∧
        CellStores cell counted stored ∧
        stored.heap cell = some ⟨{ object.header with tag := sw.tag?.getD object.header.tag },
          .constructor fields [] []⟩ ∧
        fields.length = objectFields.length ∧
        ∀ i, (∃ arg value, sw.stores.lookup i = some arg ∧
            EvalArg (Runtime.model primitives) counted arg value ∧ fields[i]? = some value) ∨
          sw.stores.lookup i = none ∧ fields[i]? = objectFields[i]?)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (stored stored' : Runtime.State) (allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      P stored ∧ CellStores cell counted stored ∧ Allocation dead logical stored' allocated ∧
      joins sw.target = some decl ∧ decl.params.toList = [r] ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        (stored'.write r.fvarId (.heap logical.next)) decl.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next) dead
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) ∧
      ∃ (reused : HeapObject) (values : List Runtime.Value), stored.heap cell = some reused ∧
        EvalArgs (logicalModel logicalPrimitives) logical sw.args values ∧
        HeapObject.initialConstructor sw.info values =
          reused.withReferences (.singleThreaded 1) := by
  obtain ⟨t', origin', size', sw', -, info, htoken', hsw', -, hsize, hlength, hnodup, hbelowSize,
    hpositions, hinfo, hinfoSize, hinfoUsize, hinfoSsize, htag, -⟩ := reuseSwitch_spec hcheck
  rw [htoken] at htoken'
  obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ origin = origin' ∧ size = size' := by simpa using htoken'
  rw [hswitch] at hsw'
  obtain rfl := Option.some.inj hsw'
  have hget : ∀ {α : Type} {x : FVarId} {select : Var → Option α} {a : α},
      (Source.Ownership.State.get? checked x).bind select = some a →
        ∃ var, Source.Ownership.State.get? checked x = some var ∧ select var = some a := by
    intro α x select a h
    cases hx : Source.Ownership.State.get? checked x with
    | none => rw [hx] at h; cases h
    | some var => rw [hx] at h; exact ⟨var, rfl, h⟩
  obtain ⟨var, hvar, hctor⟩ := hget hinfo
  have hisRef : info.isRef = true := by
    simp only [CtorInfo.isScalar, Bool.not_eq_false'] at hreference
    simpa [CtorInfo.isRef, hinfoSize, hinfoUsize, hinfoSsize] using hreference
  obtain ⟨address, haddress, -, hat⟩ :=
    (hvalues (origin, var) (mem_of_get? hvar) _ horigin).ctor info hctor hisRef
  obtain rfl : cell = address := by cases haddress; rfl
  obtain ⟨header, payload⟩ := object
  obtain ⟨htagCell, objectFields, usizeFields, scalarBytes, hpayload, hfieldsLength, husize,
    hssize⟩ := hat _ hcell
  change payload = _ at hpayload
  subst hpayload
  obtain rfl : usizeFields = [] :=
    List.length_eq_zero_iff.mp (husize.trans (hinfoUsize.trans hscalarFree.1))
  obtain rfl : scalarBytes = [] :=
    List.length_eq_zero_iff.mp (hssize.trans (hinfoSsize.trans hscalarFree.2))
  obtain ⟨stored, fields, hP, hstores, hstoredCell, hlen, hfields⟩ :=
    hfast rfl (hfieldsLength.trans (hinfoSize.trans hsize)) hnodup hbelowSize
  obtain ⟨values, stored', allocated, usizeFields, scalarBytes, decl, atEntry', hevals, halloc,
    hheader, hpayload, husize', hssize', hjoin', hbind', hbody'⟩ :=
    Exec.reuseSwitch_slow_payload hswitch hflagLogical hreference hlogical
  have hjoin : joins sw.target = some decl := hjoins.symm.trans hjoin'
  obtain ⟨r, hparams, rfl⟩ := bindParams_eq_some_singleton hbind'
  obtain rfl : usizeFields = [] := List.length_eq_zero_iff.mp (husize'.trans hscalarFree.1)
  obtain rfl : scalarBytes = [] := List.length_eq_zero_iff.mp (hssize'.trans hscalarFree.2)
  have hfieldsEq : fields = values := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < size
    · obtain ⟨arg, harg⟩ : ∃ arg, sw.args[i]? = some arg :=
        ⟨sw.args[i]'(hlength ▸ hi), List.getElem?_eq_getElem _⟩
      obtain ⟨value, hvalue, hlogicalArg⟩ := EvalArgs.getElem? hevals harg
      have hvalue : (values[i]? : Option Runtime.Value) = some value := hvalue
      rw [hvalue]
      rcases hpositions i hi arg harg with hstored | ⟨hnone, y, rfl, hfield⟩
      · rcases hfields i with ⟨arg', value', hlookup, hcountedArg, hfield⟩ | ⟨hlookup, -⟩
        · rw [hstored] at hlookup
          obtain rfl := Option.some.inj hlookup
          rw [hfield]
          exact congrArg some (EvalArg.eq_of_relOutside hrel
            (fun y hy => hargs y (hy ▸ List.mem_of_getElem? harg)) hcountedArg hlogicalArg)
        · rw [hstored] at hlookup
          cases hlookup
      · rcases hfields i with ⟨_, _, hlookup, -, -⟩ | ⟨-, hfield'⟩
        · rw [hnone] at hlookup
          cases hlookup
        · rw [hfield']
          obtain ⟨varY, hvarY, hfieldY⟩ := hget hfield
          have hread : logical.read y = some value := by
            cases hlogicalArg with
            | fvar h => exact h
          obtain ⟨-, address, haddress, -, hfieldAt⟩ :=
            (hvalues (y, varY) (mem_of_get? hvarY) value hread).field origin i hfieldY
          rw [horigin] at haddress
          obtain rfl : cell = address := by cases haddress; rfl
          obtain ⟨objectFields', _, _, hpayload', hfieldValue⟩ := hfieldAt _ hcell
          obtain ⟨rfl, -, -⟩ := Payload.constructor.inj hpayload'
          exact hfieldValue
    · have hvaluesLength : values.length = sw.args.length := EvalArgs.length_eq hevals
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hmatch : allocated = (⟨{ header with tag := sw.tag?.getD header.tag },
      .constructor fields [] []⟩ : HeapObject).withReferences (.singleThreaded 1) := by
    obtain ⟨allocatedHeader, allocatedPayload⟩ := allocated
    change allocatedHeader = _ at hheader
    change allocatedPayload = _ at hpayload
    subst hheader hpayload hfieldsEq
    obtain ⟨references, tag, other⟩ := header
    change tag = info.cidx at htagCell
    change other = sw.info.size at hother
    simp only [HeapObject.withReferences, HeapObject.initialConstructor, HeapObject.mk.injEq,
      Header.mk.injEq, true_and, and_true]
    refine ⟨?_, hother.symm⟩
    rcases htag with h | ⟨h, hcidx⟩
    · simp [h]
    · simp [h, htagCell, hcidx]
  have halloc' := halloc.mono fun name hname => by
    rw [List.mem_singleton.mp hname]
    exact hdead

  have hinit : HeapObject.initialConstructor sw.info values = allocated := by
    obtain ⟨allocatedHeader, allocatedPayload⟩ := allocated
    change allocatedHeader = _ at hheader
    change allocatedPayload = _ at hpayload
    subst hheader hpayload
    simp [HeapObject.initialConstructor, hscalarFree.1, hscalarFree.2]
  refine ⟨stored, stored', allocated, decl, r, hP, hstores, halloc', hjoin, hparams, hbody', ?_,
    _, values, hstoredCell, hevals, hinit.trans hmatch⟩
  have hrel' := hrel.reuse_allocate hbelow hstores hstoredCell halloc'
    ⟨values, by rw [hpayload]; rfl, hbelow.evalArgs hevals hargs⟩ ⟨_, hmatch⟩
  simpa [Value.rename] using hrel'.write r.fvarId (.heap logical.next)

/-- A run of a reuse switch `cases f` that the checker accepts (`reuseSwitch`) in the body of a
`resetjp`, for a constructor without scalar fields, with the fast arm in the counted run (`f`
bound to `0`, the token `t` of `f` to `.heap cell`) and the slow arm in the logical run (`f`
bound to `1`, the origin of `t` to `.heap cell`). From `Values` of the checker state,
`RelOutside dead` and `BelowNext dead`, when the allocated variable is dead, no argument of the
constructor is dead and the cell's header records the size of the constructor: the counted run
stores into `cell` (`CellStores`), the logical run allocates at `logical.next` (`Allocation`),
both continue with the body of the target `r` with its one parameter bound to `.heap cell` and
`.heap logical.next`, and these states are related by
`RelRenamedOutside (reuseRename cell logical.next) dead`: the reused cell is the allocated
object up to its count. The constructor's scalar fields are excluded (`hscalarFree`): the
fast arm keeps the old scalar fields, which the slow arm's allocation has as `0`. It is
`Exec.reuseSwitch_related_of_cell` with the stores of the fast arm of the counted run
(`Exec.reuseSwitch_fast_cell`). -/
theorem Exec.reuseSwitch_related {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {cases : Cases .impure} {dead : List Name}
    {t origin : FVarId} {size : Nat} {sw : ReuseSwitch} {cell : Address} {object : HeapObject}
    {logical counted : Runtime.State} {result : ExecResult (Runtime.model primitives)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : reuseSwitch ctx checked fuel cases = .ok out)
    (hvalues : Values byteOrder checked logical counted)
    (hrel : RelOutside dead logical counted) (hbelow : BelowNext dead logical)
    (hflag : counted.read cases.discr = some (.scalar (.uint8 0)))
    (hflagLogical : logical.read cases.discr = some (.scalar (.uint8 1)))
    (htoken : Source.Ownership.State.tokenOf? checked cases.discr = some (t, origin, size))
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (ht : counted.read t = some (.heap cell)) (horigin : logical.read origin = some (.heap cell))
    (hcell : counted.heap cell = some object) (hother : object.header.other = sw.info.size)
    (hscalarFree : sw.info.usize = 0 ∧ sw.info.ssize = 0)
    (hreference : sw.info.isScalar = false) (hdead : sw.alloc.fvarId.name ∈ dead)
    (hargs : ∀ y, Arg.fvar y ∈ sw.args → y.name ∉ dead)
    (hjoins : logicalJoins sw.target = joins sw.target)
    (hexec : Exec (Runtime.model primitives) joins counted (.cases cases) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (stored stored' : Runtime.State) (allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores cell counted stored ∧ Allocation dead logical stored' allocated ∧
      joins sw.target = some decl ∧ decl.params.toList = [r] ∧
      Exec (Runtime.model primitives) joins (stored.write r.fvarId (.heap cell)) decl.value
        result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        (stored'.write r.fvarId (.heap logical.next)) decl.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next) dead
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) := by
  obtain ⟨stored, stored', allocated, decl, r, ⟨decl', atEntry, hjoin', hbind, hbody⟩, hstores,
      halloc, hjoin, hparams, hbody', hrel', -⟩ :=
    Exec.reuseSwitch_related_of_cell (P := fun stored => ∃ (decl : FunDecl .impure)
        (atEntry : Runtime.State), joins sw.target = some decl ∧
        bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
          some atEntry ∧ Exec (Runtime.model primitives) joins atEntry decl.value result)
      hcheck hvalues hrel hbelow hflagLogical htoken hswitch horigin hcell hother hscalarFree
      hreference hdead hargs hjoins (fun hpayload _ hnodup _ => by
        obtain ⟨header, payload⟩ := object
        change payload = _ at hpayload
        subst hpayload
        obtain ⟨stored, decl, atEntry, fields, hstores, hstoredCell, hlen, hfields, hjoin, hbind,
          hbody⟩ := Exec.reuseSwitch_fast_cell hswitch hnodup hflag ht hcell hexec
        exact ⟨stored, fields, ⟨decl, atEntry, hjoin, hbind, hbody⟩, hstores, hstoredCell, hlen,
          hfields⟩) hlogical
  rw [hjoin] at hjoin'
  obtain rfl := Option.some.inj hjoin'
  rw [hparams] at hbind
  simp only [bindParams] at hbind
  obtain rfl := Option.some.inj hbind
  exact ⟨stored, stored', allocated, decl, r, hstores, halloc, hjoin, hparams, hbody, hbody',
    hrel'⟩

/-- The lift step at a reuse switch `cases f` that the checker accepts (`reuseSwitch`) in the
body of a `resetjp`, for a constructor without scalar fields, with no counted run: in the counted
state `f` is bound to `0`, the token `t` of `f` to `.heap cell`, and every stored argument
evaluates to an object value; the logical run takes the slow arm (`f` bound to `1`, the origin of
`t` to `.heap cell`). From `Values` of the checker state, `RelOutside dead` and `BelowNext dead`,
when the allocated variable is dead, no argument of the constructor is dead and the cell's header
records the size of the constructor: there are the stores into `cell` (`CellStores`), the logical
run allocates at `logical.next` (`Allocation`) and continues with the body of the target `r`
with its one parameter bound to `.heap logical.next`, the states at the entry of `r` with that
parameter bound to `.heap cell` after the stores and to `.heap logical.next` after the allocation
are related by `RelRenamedOutside (reuseRename cell logical.next) dead`, every counted run of
the body of `r` from the first of these is a counted run of the switch, and `cell` after the
stores holds, up to its count, the initial constructor object of the logical values of the
arguments. -/
theorem Exec.reuseSwitch_related_of_logical {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {cases : Cases .impure} {dead : List Name}
    {t origin : FVarId} {size : Nat} {sw : ReuseSwitch} {cell : Address} {object : HeapObject}
    {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : reuseSwitch ctx checked fuel cases = .ok out)
    (hvalues : Values byteOrder checked logical counted)
    (hrel : RelOutside dead logical counted) (hbelow : BelowNext dead logical)
    (hflag : counted.read cases.discr = some (.scalar (.uint8 0)))
    (hflagLogical : logical.read cases.discr = some (.scalar (.uint8 1)))
    (htoken : Source.Ownership.State.tokenOf? checked cases.discr = some (t, origin, size))
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (ht : counted.read t = some (.heap cell)) (horigin : logical.read origin = some (.heap cell))
    (hcell : counted.heap cell = some object) (hother : object.header.other = sw.info.size)
    (hscalarFree : sw.info.usize = 0 ∧ sw.info.ssize = 0)
    (hreference : sw.info.isScalar = false) (hdead : sw.alloc.fvarId.name ∈ dead)
    (hargs : ∀ y, Arg.fvar y ∈ sw.args → y.name ∉ dead)
    (hjoins : logicalJoins sw.target = joins sw.target)
    (hobjects : ∀ store ∈ sw.stores,
      ∃ value : Runtime.Value,
        EvalArg (Runtime.model primitives) counted store.2 value ∧ value.IsObject)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (stored stored' : Runtime.State) (allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores cell counted stored ∧ Allocation dead logical stored' allocated ∧
      joins sw.target = some decl ∧ decl.params.toList = [r] ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        (stored'.write r.fvarId (.heap logical.next)) decl.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next) dead
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) ∧
      (∀ {result : ExecResult (Runtime.model primitives)},
        Exec (Runtime.model primitives) joins (stored.write r.fvarId (.heap cell)) decl.value
          result →
        Exec (Runtime.model primitives) joins counted (.cases cases) result) ∧
      ∃ (reused : HeapObject) (values : List Runtime.Value), stored.heap cell = some reused ∧
        EvalArgs (logicalModel logicalPrimitives) logical sw.args values ∧
        HeapObject.initialConstructor sw.info values =
          reused.withReferences (.singleThreaded 1) := by
  obtain ⟨stored, stored', allocated, decl, r, hrun, hstores, halloc, hjoin, hparams, hbody',
      hrel', hmatchCell⟩ :=
    Exec.reuseSwitch_related_of_cell (P := fun stored => ∀ {decl : FunDecl .impure}
        {atEntry : Runtime.State} {result : ExecResult (Runtime.model primitives)},
        joins sw.target = some decl →
        bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
          some atEntry →
        Exec (Runtime.model primitives) joins atEntry decl.value result →
        Exec (Runtime.model primitives) joins counted (.cases cases) result)
      hcheck hvalues hrel hbelow hflagLogical htoken hswitch horigin hcell hother hscalarFree
      hreference hdead hargs hjoins (fun hpayload hlength hnodup hbelowSize => by
        obtain ⟨header, payload⟩ := object
        change payload = _ at hpayload
        subst hpayload
        obtain ⟨stored, fields, hstores, hstoredCell, hlen, hfields, hrun⟩ :=
          Exec.reuseSwitch_fast_cell_of_eval hswitch hnodup hflag ht hcell fun store hstore =>
            ⟨lt_of_lt_of_eq (hbelowSize store hstore) hlength.symm, hobjects store hstore⟩
        exact ⟨stored, fields, hrun, hstores, hstoredCell, hlen, hfields⟩) hlogical
  refine ⟨stored, stored', allocated, decl, r, hstores, halloc, hjoin, hparams, hbody', hrel',
    fun hbody => hrun hjoin ?_ hbody, hmatchCell⟩
  rw [hparams]
  rfl

end CertiLean
