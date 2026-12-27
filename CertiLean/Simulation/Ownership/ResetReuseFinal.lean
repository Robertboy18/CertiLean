/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Ownership.ResetDeleteLift
public import CertiLean.Simulation.Ownership.ResetReuseLift

/-!
# `Backed` along the move of a reuse allocation

The moved lift of a `resetjp` reuse at count 1 (`Exec.resetSwitch_mixed_moved_lift`) asks for
`Backed` between the logical state after the allocation, moved to the reuse cell
(`State.reuseMoved`), and the counted state after the stores into that cell. This module moves
`Backed` along such a renaming of the addresses, for every program.

`Descends.rename_of_supportIn`: a descent from a root with addresses present outside `cell`
passes along a renaming `f` into a state that holds, at the image of every present address
outside `cell`, the objects with the renamed synchronous children, when the objects outside
`cell` have present children and none has an edge into `cell`. Every object on the path is then
present and outside `cell` (`Descends.supportIn_presentOutside`), so the path never reads the
children of `cell`, which the stores change. `Backs.rename_of_supportIn`,
`KindBacked.rename_of_supportIn` and `Backed.rename_of_supportIn` follow, for frame roots and
backers with such addresses.

`Tracks.frame_tail` drops a root from the front of the frame of `Tracks`.
`backer_alive_of_checkCodeWithFuel_jump`: a checked jump keeps alive every backer of a borrowed
record of the entry state of its target for a variable of the domain.
`paramKind_of_checkCodeWithFuel_jump`: a checked jump that passes a variable with a token outside
the domain has no borrowed entry record for that parameter.

`Backed.reuseMoved` takes the renaming `reuseRename cell next` of the move of the allocation at
`next` to `cell`: the counted state after the allocation holds the allocated object at `next`,
and the later counted state holds an object with the same fields at `cell` and the objects of
the counted state elsewhere below `next` (`reuseRename_objects`, `reuseRename_persistent`).
`Backed.reuseMoved_entry` applies it at the entry state of a join point with one parameter bound
to the allocation, the target of a checked jump from a state whose alive variables read values
with addresses present outside `cell`. `CellStores.reuseMoved_heap` gives its premises on the
heaps and the next addresses of the counted states before and after the stores.
`Backed.reuseMoved_jump` composes `Backed.jump_entry`, `paramKind_of_checkCodeWithFuel_jump` and
`Backed.reuseMoved_entry`: from `Tracks` and `Backed` at the site of a checked jump that passes the
allocated variable, `Backed` holds at the moved entry of the join point.

`Exec.resetSwitch_mixed_moved_parts` gives the moved entry of the join point `r` of a `resetjp`
reuse at count 1 with both runs of its body, from `Exec.resetSwitch_mixed_moved_entry`,
`Exec.resetSwitch_mixed_moved_run` and `Exec.resetSwitch_mixed_moved_counted`;
`Exec.resetSwitch_mixed_moved_lift_of_body` composes them with a lift of the logical runs of the
body of `r` from the moved entry state (`LogicalBodyLifts`), and
`Exec.resetSwitch_mixed_moved_lift_reads_of_body` asks for one read check instead of two.
`Exec.resetSwitch_mixed_moved_lift` is the first at a `FinalTree` body without jumps
(`LogicalBodyLifts.of_finalTree`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- `Tracks` with a root in front of the frame gives `Tracks` without it: the tokens of the frame
own each address at most as often as before and are among the tokens before. -/
theorem Tracks.frame_tail {byteOrder : ByteOrder} {state : Ownership.State}
    {root : Runtime.Value} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State}
    (h : Tracks byteOrder state (root :: frame) cells logical counted) :
    Tracks byteOrder state frame cells logical counted where
  toHolds := h.toHolds.mono (fun address => by
      rw [ownedAddressCount_append, ownedAddressCount_append, ownedAddressCount_cons]
      omega)
    (fun value hvalue => by
      rcases List.mem_append.mp hvalue with hmem | hmem
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem))
    h.nodup
  values := h.values

/-- **A checked jump keeps alive the backers of the borrowed entry records.** For every program:
when the checker accepts `jmp target args` in check mode from `state`, without repeated
variables, every backer of a borrowed record of the entry state of the join point `join` of
`target` for a variable of `state` in the domain of `join` is alive in `state`. The site record
of that variable agrees with the entry record after `normalize`, so it is an alive borrow without
a token whose backers are those of the entry record. -/
theorem backer_alive_of_checkCodeWithFuel_jump {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {join : Join} {x backer : FVarId} {entry : Var} {backers : List FVarId} {tokens : Nat}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hnodup : (state.map (·.1)).Nodup) (hx : x ∈ state.map (·.1))
    (hdomain : join.domain.contains x = true) (hentry : join.entry.lookup x = some entry)
    (hkind : entry.kind = .borrowed backers tokens) (hbacker : backer ∈ backers) :
    state.alive backer = true := by
  obtain ⟨join', state', hjoin', htransfer, -, hvisible, -⟩ := checkCodeWithFuel_jump h hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  have hconsume := consumeArgs_of_transfer htransfer
  refine alive_of_consumeArgs hconsume ?_
  rw [← keys_consumeArgs hconsume] at hx hnodup
  obtain ⟨⟨x', var⟩, hmem, hx'⟩ := List.mem_map.mp hx
  simp only at hx'
  subst hx'
  have hget : state'.get? x' = some var := get?_of_mem hnodup hmem
  -- The normalized site record of `x'` agrees with the borrowed entry record.
  have hagree : ∀ var', (x', var') ∈ Ownership.normalize state' →
      var'.kind.agrees entry.kind = true := by
    intro var' hnorm
    have hfilter : (x', var') ∈ (Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1 := List.mem_filter.mpr ⟨hnorm, hdomain⟩
    have hcheck := (List.all_eq_true.mp hvisible) _ hfilter
    simp only [hentry, Bool.and_eq_true, Bool.or_eq_true] at hcheck
    exact hcheck.1.resolve_right fun hbox => by simp [hkind] at hbox
  cases halive : state'.alive x' with
  | false =>
      have hdead := hagree { var with kind := .owned 0 }
        (List.mem_map.mpr ⟨(x', var), hmem, by simp [halive]⟩)
      rw [hkind] at hdead
      exact Bool.noConfusion hdead
  | true =>
      cases hk : var.kind with
      | borrowed site n =>
          cases n with
          | zero =>
              have hsite := hagree var (List.mem_map.mpr ⟨(x', var), hmem, by simp [halive, hk]⟩)
              rw [hk, hkind] at hsite
              simp only [Kind.agrees, Bool.and_eq_true, beq_iff_eq] at hsite
              have hmemSite : backer ∈ site := by
                have hsame := hsite.2
                simp only [sameElements, Bool.and_eq_true, List.all_eq_true] at hsame
                simpa using hsame.2 backer hbacker
              cases hdead : state'.alive backer with
              | true => rfl
              | false =>
                  have hsiteDead := alive_eq_false_of_backer hget hk hmemSite hdead
                  rw [halive] at hsiteDead
                  cases hsiteDead
          | succ n =>
              have howned := hagree { var with kind := .owned (n + 1) }
                (List.mem_map.mpr ⟨(x', var), hmem, by simp [halive, hk]⟩)
              rw [hkind] at howned
              exact Bool.noConfusion howned
      | _ =>
          have hother := hagree var (List.mem_map.mpr ⟨(x', var), hmem, by simp [halive, hk]⟩)
          rw [hk, hkind] at hother
          exact Bool.noConfusion hother

/-- **A checked jump that passes an owned variable outside the domain has no borrowed parameter
for it.** For every program: when the checker accepts `jmp target [x]` in check mode from
`state` to the join point `join` with the one parameter `param`, and `x` holds a token in `state`
and is outside the domain of `join`, the entry record of `param` is not borrowed: `transfer`
would keep the token of `x`, and `normalize` keeps it outside the domain, a leak. -/
theorem paramKind_of_checkCodeWithFuel_jump {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join}
    {param : Param .impure} {x : FVarId} {var : Var} {n : Nat}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hparams : join.params = [param]) (hargs : args.toList = [.fvar x])
    (hnodup : (state.map (·.1)).Nodup) (hmem : (x, var) ∈ state)
    (hkind : var.kind = .owned (n + 1)) (hdomain : join.domain.contains x = false) :
    ∀ entry, join.entry.lookup param.fvarId = some entry → ∀ backers tokens,
      entry.kind ≠ .borrowed backers tokens := by
  intro entry hentry backers tokens hk
  obtain ⟨join', state', hjoin', htransfer, hlocal, -, -⟩ := checkCodeWithFuel_jump h hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  have hconsume := consumeArgs_of_transfer htransfer
  rw [hargs] at hconsume
  simp only [entryParams, hparams, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, hentry, Option.getD_some, transferArgs, hk, consumeArgs] at hconsume
  cases hconsume
  have halive : state.alive x = true := by
    simp [State.alive, aliveWithFuel, get?_of_mem hnodup hmem, hkind]
  have hlocalMem : (x, var) ∈ (Ownership.normalize state).filter
      fun entry => !join.domain.contains entry.1 :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x, var), hmem, by simp [halive, hkind]⟩,
      by rw [hdomain]; rfl⟩
  have htoken := List.all_eq_true.mp hlocal _ hlocalMem
  simp [hkind] at htoken

/-- A descent from a root with addresses present outside `cell` passes along a renaming `f` of
the addresses to a state `counted'` that holds, at the image of every present address outside
`cell`, which is below its next address, only objects with the renamed synchronous children, when
every object of `counted` but the one at `cell` has present synchronous children and no object
outside `cell` has an edge into `cell`. -/
theorem Descends.rename_of_supportIn {counted counted' : Runtime.State}
    {root value : Runtime.Value} {cell : Address} {f : Address → Address}
    (h : Descends counted root value) (hchildren : ChildrenPresentExcept counted cell)
    (hbelow : counted.HeapBelowNext) (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hroot : root.SupportIn (PresentOutside counted cell))
    (hmap : ∀ address object, address ≠ cell → counted.heap address = some object →
      f address < counted'.next ∧ ∀ object', counted'.heap (f address) = some object' →
        object'.payload.synchronousChildren? =
          object.payload.synchronousChildren?.map (·.map (Value.rename f))) :
    Descends counted' (root.rename f) (value.rename f) := by
  induction h with
  | refl => exact .refl
  | @child address value hsource _ hchild ih =>
      obtain ⟨hne, hsome⟩ :=
        (hsource.supportIn_presentOutside hchildren hbelow hedges hroot).kept_of_heap
      obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨children, hsync, hmem⟩ := hchild object hlookup
      obtain ⟨hlt, hobjects⟩ := hmap address object hne hlookup
      have ih' : Descends counted' (root.rename f) (.heap (f address)) := ih
      exact .child ih' hlt fun object' hlookup' =>
        ⟨children.map (Value.rename f), (hobjects object' hlookup').trans (by simp [hsync]),
          List.mem_map_of_mem hmem⟩

/-- `Backs` along the renaming of `Descends.rename_of_supportIn`, when the roots have addresses
present outside `cell` and rename to roots of `roots'`, the object at `cell` is not persistent
and the renaming keeps persistent values persistent. -/
theorem Backs.rename_of_supportIn {counted counted' : Runtime.State}
    {roots roots' : List Runtime.Value} {value : Runtime.Value} {cell : Address}
    {f : Address → Address} (h : Backs counted roots value)
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hroots : ∀ root ∈ roots, root.SupportIn (PresentOutside counted cell) ∧
      root.rename f ∈ roots')
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hpersistent : ∀ root, counted.Persistent root → counted'.Persistent (root.rename f))
    (hmap : ∀ address object, address ≠ cell → counted.heap address = some object →
      f address < counted'.next ∧ ∀ object', counted'.heap (f address) = some object' →
        object'.payload.synchronousChildren? =
          object.payload.synchronousChildren?.map (·.map (Value.rename f))) :
    Backs counted' roots' (value.rename f) := by
  obtain ⟨root, hroot, hdescends⟩ := h
  have hsupport : root.SupportIn (PresentOutside counted cell) := by
    rcases hroot with hmem | hpers
    · exact (hroots root hmem).1
    · cases root with
      | heap address =>
          obtain ⟨object, hlookup, huncounted⟩ := hpers address rfl
          refine Value.supportIn_heap ⟨fun haddress => ?_, by simp [hlookup]⟩
          subst haddress
          exact hcell object hlookup huncounted
      | tagged n => exact Value.SupportIn.tagged _ n
      | scalar s => exact fun _ _ _ => rfl
  exact ⟨root.rename f, hroot.imp (fun hmem => (hroots root hmem).2) (hpersistent root),
    hdescends.rename_of_supportIn hchildren hbelow hedges hsupport hmap⟩

/-- `KindBacked` along the renaming of `Descends.rename_of_supportIn`, when every backer of a
borrow in `keys` with a value in `logical` is in `keys'`, reads the renamed value in `logical'`,
and that value has addresses present outside `cell`. -/
theorem KindBacked.rename_of_supportIn {keys keys' : List FVarId}
    {frame frame' : List Runtime.Value} {logical logical' counted counted' : Runtime.State}
    {kind : Kind} {value : Runtime.Value} {cell : Address} {f : Address → Address}
    (h : KindBacked keys frame logical counted kind value)
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) ∧
      root.rename f ∈ frame')
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hpersistent : ∀ root, counted.Persistent root → counted'.Persistent (root.rename f))
    (hmap : ∀ address object, address ≠ cell → counted.heap address = some object →
      f address < counted'.next ∧ ∀ object', counted'.heap (f address) = some object' →
        object'.payload.synchronousChildren? =
          object.payload.synchronousChildren?.map (·.map (Value.rename f)))
    (hbackers : ∀ backers tokens, kind = .borrowed backers tokens → ∀ backer ∈ backers,
      backer ∈ keys → ∀ backerValue, logical.read backer = some backerValue →
        backer ∈ keys' ∧ logical'.read backer = some (backerValue.rename f) ∧
          backerValue.SupportIn (PresentOutside counted cell)) :
    KindBacked keys' frame' logical' counted' kind (value.rename f) := by
  have hbacks : ∀ {value : Runtime.Value}, Backs counted frame value →
      Backs counted' frame' (value.rename f) := fun hvalue =>
    hvalue.rename_of_supportIn hchildren hbelow hedges hframe hcell hpersistent hmap
  cases kind with
  | borrowed backers tokens =>
      rcases h with hvalue | ⟨backer, hmem, hkey, backerValue, hread, hdescends⟩
      · exact .inl (hbacks hvalue)
      · obtain ⟨hkey', hread', hsupport⟩ :=
          hbackers backers tokens rfl backer hmem hkey backerValue hread
        exact .inr ⟨backer, hmem, hkey', backerValue.rename f, hread',
          hdescends.rename_of_supportIn hchildren hbelow hedges hsupport hmap⟩
  | token flag origin size => exact hbacks h
  | flag => exact hbacks h
  | scalar | owned _ | persistent => trivial

/-- **`Backed` along a renaming of the addresses.** `Backed` between `logical` and `counted`
passes to `logical'` and `counted'` when every variable of the checker state reads in `logical'`
the renamed value of `logical`, every backer of a borrowed record that is a variable of the state
reads a value with addresses present outside `cell`, the frame roots have such addresses and
rename into `frame'`, and `counted'` holds the renamed objects of `counted` outside `cell`
(`Descends.rename_of_supportIn`). -/
theorem Backed.rename_of_supportIn {state : Ownership.State}
    {frame frame' : List Runtime.Value} {logical logical' counted counted' : Runtime.State}
    {cell : Address} {f : Address → Address} (h : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) ∧
      root.rename f ∈ frame')
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hpersistent : ∀ root, counted.Persistent root → counted'.Persistent (root.rename f))
    (hmap : ∀ address object, address ≠ cell → counted.heap address = some object →
      f address < counted'.next ∧ ∀ object', counted'.heap (f address) = some object' →
        object'.payload.synchronousChildren? =
          object.payload.synchronousChildren?.map (·.map (Value.rename f)))
    (hreads : ∀ x ∈ state.map (·.1), logical'.read x = (logical.read x).map (Value.rename f))
    (hbackers : ∀ entry ∈ state, ∀ backers tokens, entry.2.kind = .borrowed backers tokens →
      ∀ backer ∈ backers, backer ∈ state.map (·.1) → ∀ backerValue,
        logical.read backer = some backerValue →
        backerValue.SupportIn (PresentOutside counted cell)) :
    Backed state frame' logical' counted' := by
  intro entry hmem value' hread'
  have hkey : entry.1 ∈ state.map (·.1) := List.mem_map_of_mem hmem
  rw [hreads entry.1 hkey] at hread'
  cases hx : logical.read entry.1 with
  | none => rw [hx] at hread'; simp at hread'
  | some value =>
      rw [hx] at hread'
      have hv : value.rename f = value' := Option.some.inj hread'
      subst hv
      exact (h entry hmem value hx).rename_of_supportIn hchildren hbelow hedges hframe hcell
        hpersistent hmap fun backers tokens hk backer hb hbk backerValue hbr =>
          ⟨hbk, by simp [hreads backer hbk, hbr],
            hbackers entry hmem backers tokens hk backer hb hbk backerValue hbr⟩

/-- The objects of a counted state whose last allocation, at `next`, holds the children
`fields` below `next`, at every address outside `cell`, are renamed by `reuseRename cell next`
into a state with the next address `next` that holds at `cell` only objects with the children
`fields` and below `next` outside `cell` the objects of the counted state, when the objects
outside `cell` and `next` have their children below `next`. -/
theorem reuseRename_objects {counted counted' : Runtime.State} {cell next : Address}
    {allocated : HeapObject} {fields : List Runtime.Value}
    (hbelow : counted.HeapBelowNext) (hnext : counted.next = next + 1) (hcell : cell < next)
    (hallocated : counted.heap next = some allocated)
    (hsync : allocated.payload.synchronousChildren? = some fields)
    (hfields : ∀ value ∈ fields, value.Below next)
    (hcellObject : ∀ object', counted'.heap cell = some object' →
      object'.payload.synchronousChildren? = some fields)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hnext' : counted'.next = next)
    (hchildren : ∀ address object, address ≠ cell → address ≠ next →
      counted.heap address = some object → ∀ children,
        object.payload.synchronousChildren? = some children → ∀ value ∈ children,
          value.Below next) :
    ∀ address object, address ≠ cell → counted.heap address = some object →
      reuseRename cell next address < counted'.next ∧ ∀ object',
        counted'.heap (reuseRename cell next address) = some object' →
        object'.payload.synchronousChildren? = object.payload.synchronousChildren?.map
          (·.map (Value.rename (reuseRename cell next))) := by
  intro address object hne hlookup
  rw [hnext']
  by_cases haddress : address = next
  · rw [haddress] at hlookup ⊢
    rw [hallocated] at hlookup
    rw [← Option.some.inj hlookup, reuseRename_self]
    refine ⟨hcell, fun object' hlookup' => ?_⟩
    rw [hcellObject object' hlookup', hsync]
    exact congrArg some (Value.map_rename_eq_self fun value hvalue =>
      Value.rename_reuseRename_of_below (hfields value hvalue)).symm
  · have hlt : address < next := by
      have hsucc : address < next + 1 := hnext ▸ hbelow address object hlookup
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hsucc) haddress
    rw [reuseRename_of_lt hlt, hother address hne hlt, hlookup]
    refine ⟨hlt, fun object' hlookup' => ?_⟩
    rw [← Option.some.inj hlookup']
    cases hs : object.payload.synchronousChildren? with
    | none => rfl
    | some children =>
        exact congrArg some (Value.map_rename_eq_self fun value hvalue =>
          Value.rename_reuseRename_of_below
            (hchildren address object hne haddress hlookup children hs value hvalue)).symm

/-- `reuseRename cell next` keeps the persistent values of a counted state whose last
allocation, at `next`, is not persistent, in a state that holds below `next` outside `cell` the
objects of the counted state, when the object at `cell` is not persistent. -/
theorem reuseRename_persistent {counted counted' : Runtime.State} {cell next : Address}
    {allocated : HeapObject} (hbelow : counted.HeapBelowNext) (hnext : counted.next = next + 1)
    (hallocated : counted.heap next = some allocated)
    (hcounted : allocated.header.references ≠ .uncounted)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted) :
    ∀ value, counted.Persistent value →
      counted'.Persistent (value.rename (reuseRename cell next)) := by
  intro value hvalue
  cases value with
  | heap address =>
      obtain ⟨object, hlookup, huncounted⟩ := hvalue address rfl
      have hne : address ≠ cell := fun h => hcell object (h ▸ hlookup) huncounted
      have hne' : address ≠ next := fun h => by
        rw [h, hallocated] at hlookup
        have := Option.some.inj hlookup
        subst this
        exact hcounted huncounted
      have hlt : address < next := by
        have hsucc : address < next + 1 := hnext ▸ hbelow address object hlookup
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hsucc) hne'
      intro address' heq
      obtain rfl : reuseRename cell next address = address' := by simpa [Value.rename] using heq
      rw [reuseRename_of_lt hlt, hother address hne hlt]
      exact ⟨object, hlookup, huncounted⟩
  | tagged _ => intro _ h; simp [Value.rename] at h
  | scalar _ => intro _ h; simp [Value.rename] at h

/-- **`Backed` at the move of a reuse allocation.** `Backed.rename_of_supportIn` at the renaming
`reuseRename cell next`: `Backed` between `logical` and a counted state whose last allocation,
at `next`, holds the fields `fields` below `next`, passes to `logical.reuseMoved cell next` and a
counted state with the next address `next` that holds at `cell` only objects with the children
`fields` and below `next` outside `cell` the objects of the counted state. The premises: the
objects outside `cell` have present children, those outside `cell` and `next` have them below
`next`, no object outside `cell` has an edge into `cell`, neither `cell` nor the allocation is
persistent, the frame roots are present outside `cell` and below `next`, and the backers of the
borrowed records read values with addresses present outside `cell`. -/
theorem Backed.reuseMoved {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} {cell next : Address} {allocated : HeapObject}
    {fields : List Runtime.Value} (h : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hnext : counted.next = next + 1) (hcellNext : cell < next)
    (hallocated : counted.heap next = some allocated)
    (hsync : allocated.payload.synchronousChildren? = some fields)
    (hcounted : allocated.header.references ≠ .uncounted)
    (hfields : ∀ value ∈ fields, value.Below next)
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hcellObject : ∀ object', counted'.heap cell = some object' →
      object'.payload.synchronousChildren? = some fields)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hnext' : counted'.next = next)
    (hchildrenBelow : ∀ address object, address ≠ cell → address ≠ next →
      counted.heap address = some object → ∀ children,
        object.payload.synchronousChildren? = some children → ∀ value ∈ children,
          value.Below next)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) ∧ root.Below next)
    (hbackers : ∀ entry ∈ state, ∀ backers tokens, entry.2.kind = .borrowed backers tokens →
      ∀ backer ∈ backers, backer ∈ state.map (·.1) → ∀ backerValue,
        logical.read backer = some backerValue →
        backerValue.SupportIn (PresentOutside counted cell)) :
    Backed state frame (logical.reuseMoved cell next) counted' :=
  h.rename_of_supportIn hchildren hbelow hedges
    (fun root hroot => ⟨(hframe root hroot).1, by
      rw [Value.rename_reuseRename_of_below (hframe root hroot).2]
      exact hroot⟩)
    hcell (reuseRename_persistent hbelow hnext hallocated hcounted hother hcell)
    (reuseRename_objects hbelow hnext hcellNext hallocated hsync hfields hcellObject hother hnext'
      hchildrenBelow)
    (fun _ _ => rfl) hbackers

/-- **`Backed` at the moved entry of a join point with one parameter.** For every program:
`Backed.reuseMoved` at the entry state of the join point `join` of a jump that the checker
accepts in check mode from `state`, after the binding of the parameter `param` to the allocation
at `next`, when every variable of `state` is fresh for `param`, the domain of `join` is in scope,
the backers of its borrowed entry records lie in the domain (`entryBackers`), the entry record of
`param` is not borrowed, and every alive variable of `state` reads in `logical` a value with
addresses present outside `cell`: the backer premise of `Backed.reuseMoved` then follows from
`backer_alive_of_checkCodeWithFuel_jump`. -/
theorem Backed.reuseMoved_entry {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join}
    {param : Param .impure} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} {cell next : Address} {allocated : HeapObject}
    {fields : List Runtime.Value}
    (h : Backed join.entry frame (logical.write param.fvarId (.heap next)) counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hparams : join.params = [param]) (hnodup : (state.map (·.1)).Nodup)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ param.fvarId.name)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ x ∈ join.entry.map (·.1), x ∈ join.domain ∨ x ∈ join.params.map (·.fvarId))
    (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1)) (hbackers : entryBackers join = true)
    (hparamKind : ∀ var, join.entry.lookup param.fvarId = some var → ∀ backers tokens,
      var.kind ≠ .borrowed backers tokens)
    (hpresent : ∀ y, state.alive y = true → ∀ value, logical.read y = some value →
      value.SupportIn (PresentOutside counted cell))
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hnext : counted.next = next + 1) (hcellNext : cell < next)
    (hallocated : counted.heap next = some allocated)
    (hsync : allocated.payload.synchronousChildren? = some fields)
    (hcounted : allocated.header.references ≠ .uncounted)
    (hfields : ∀ value ∈ fields, value.Below next)
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hcellObject : ∀ object', counted'.heap cell = some object' →
      object'.payload.synchronousChildren? = some fields)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hnext' : counted'.next = next)
    (hchildrenBelow : ∀ address object, address ≠ cell → address ≠ next →
      counted.heap address = some object → ∀ children,
        object.payload.synchronousChildren? = some children → ∀ value ∈ children,
          value.Below next)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) ∧ root.Below next) :
    Backed join.entry frame ((logical.write param.fvarId (.heap next)).reuseMoved cell next)
      counted' := by
  refine h.reuseMoved hchildren hbelow hedges hnext hcellNext hallocated hsync hcounted hfields
    hcell hcellObject hother hnext' hchildrenBelow hframe ?_
  rintro ⟨x, var⟩ hmem backers tokens hk backer hb - backerValue hread
  change var.kind = _ at hk
  have hkey : x ∈ join.entry.map (·.1) := List.mem_map_of_mem hmem
  have hlookup : join.entry.lookup x = some var :=
    (get?_eq_lookup _ _).symm.trans (get?_of_mem hnodupEntry hmem)
  rcases hentryKeys x hkey with hdom | hparam
  · have hbdom : backer ∈ join.domain := mem_domain_of_entryBackers hbackers hmem hk hb
    have halive := backer_alive_of_checkCodeWithFuel_jump hcheck hsearch hjoin hnodup
      (hscope x hdom) (List.contains_iff_mem.mpr hdom) hlookup hk hb
    rw [CertiLean.Runtime.State.read_write, ite_eq_right (hfresh backer (hscope backer hbdom))]
      at hread
    exact hpresent backer halive backerValue hread
  · rw [hparams] at hparam
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hparam
    subst hparam
    exact absurd hk (hparamKind var hlookup backers tokens)

/-- The heap premises of `Backed.reuseMoved_entry` at the move of an allocation to a reuse cell,
for every state: the allocation happens in a state `slow` with the heap and the next address of
the state `base` before the stores into `cell`, and two locals are written after it; the stores
give `stored`, taken with any locals and one write. Outside `cell` and below the next address of
`slow` both states hold the same objects; the allocated object, at that address, is counted and
has the allocated fields as its children; the next address of the stored state is that of
`slow`, and the allocating state is one beyond it. -/
theorem _root_.CertiLean.Runtime.CellStores.reuseMoved_heap {cell : Address}
    {slow base stored : Runtime.State} {info : CtorInfo} {fields : List Value}
    {x y z : FVarId} {v w u : Value} {locals : FVarId → Option Value}
    (hstores : CellStores cell base stored) (hheap : slow.heap = base.heap)
    (hnext : slow.next = base.next) :
    (∀ address, address ≠ cell → address < slow.next →
      ({ stored with locals }.write z u).heap address =
        (((slow.allocateConstructor info fields).1.write x v).write y w).heap address) ∧
    ({ stored with locals }.write z u).next = slow.next ∧
    (((slow.allocateConstructor info fields).1.write x v).write y w).next = slow.next + 1 ∧
    (((slow.allocateConstructor info fields).1.write x v).write y w).heap slow.next =
      some (HeapObject.initialConstructor info fields) ∧
    (HeapObject.initialConstructor info fields).payload.synchronousChildren? = some fields ∧
    (HeapObject.initialConstructor info fields).header.references ≠ .uncounted := by
  obtain ⟨-, hnextS, hother⟩ := hstores.frame
  refine ⟨fun address hne hlt => ?_, ?_, rfl, State.allocateConstructor_lookup slow info fields,
    rfl, fun h => by cases h⟩
  · change stored.heap address = slow.heap.insert slow.next _ address
    rw [hother address hne, Heap.insert_other _ _ _ _ (Nat.ne_of_lt hlt), hheap]
  · change stored.next = slow.next
    rw [hnextS, hnext]

/-- **`Backed` at the moved entry of a reuse join point, from the jump site.** For every program:
when the checker accepts `jmp target [x]` in check mode from a state with `Tracks` and `Backed`,
where `x` holds a token, lies outside the domain of the join point `join` with the one parameter
`param` and reads the allocation at `next`, the entry state of `join` is `Backed` after the
binding of `param` and the move of the allocation to `cell`, under the premises of
`Backed.jump_entry` on the domain and the heap premises of `Backed.reuseMoved_entry`. The entry
record of `param` is not borrowed by `paramKind_of_checkCodeWithFuel_jump`. -/
theorem Backed.reuseMoved_jump {byteOrder : ByteOrder}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted counted' : Runtime.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join}
    {param : Param .impure} {x : FVarId} {var : Var} {n : Nat} {cell next : Address}
    {allocated : HeapObject} {fields : List Runtime.Value}
    (h : Tracks byteOrder state frame cells logical counted)
    (hbacked : Backed state frame logical counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hparams : join.params = [param]) (hargs : args.toList = [.fvar x])
    (hentry : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true)
    (hmem : (x, var) ∈ state) (hkind : var.kind = .owned (n + 1))
    (hdomainX : join.domain.contains x = false) (hread : logical.read x = some (.heap next))
    (hfresh : ∀ y ∈ state.map (·.1), y.name ≠ param.fvarId.name)
    (hnodupEntry : (join.entry.map (·.1)).Nodup)
    (hentryKeys : ∀ y ∈ join.entry.map (·.1), y ∈ join.domain ∨ y ∈ join.params.map (·.fvarId))
    (hdomain : ∀ y ∈ join.domain, y ∈ join.entry.map (·.1))
    (hscope : ∀ y ∈ join.domain, y ∈ state.map (·.1)) (hbackers : entryBackers join = true)
    (hpresent : ∀ y, state.alive y = true → ∀ value, logical.read y = some value →
      value.SupportIn (PresentOutside counted cell))
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hnext : counted.next = next + 1) (hcellNext : cell < next)
    (hallocated : counted.heap next = some allocated)
    (hsync : allocated.payload.synchronousChildren? = some fields)
    (hcounted : allocated.header.references ≠ .uncounted)
    (hfields : ∀ value ∈ fields, value.Below next)
    (hcell : ∀ object, counted.heap cell = some object → object.header.references ≠ .uncounted)
    (hcellObject : ∀ object', counted'.heap cell = some object' →
      object'.payload.synchronousChildren? = some fields)
    (hother : ∀ address, address ≠ cell → address < next →
      counted'.heap address = counted.heap address)
    (hnext' : counted'.next = next)
    (hchildrenBelow : ∀ address object, address ≠ cell → address ≠ next →
      counted.heap address = some object → ∀ children,
        object.payload.synchronousChildren? = some children → ∀ value ∈ children,
          value.Below next)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) ∧ root.Below next) :
    Backed join.entry frame ((logical.write param.fvarId (.heap next)).reuseMoved cell next)
      counted' := by
  have hbound := Backed.jump_entry (primitives := Source.Model.prims)
    (primitives' := Source.Model.prims)
    (values := [.heap next]) (bound := logical.write param.fvarId (.heap next))
    (countedBound := counted.write param.fvarId (.heap next)) h hbacked hcheck hsearch hjoin
    hentry (by rw [hargs]; exact .cons (.fvar hread) .nil)
    (fun y hy p hp => by
      rw [hparams, List.mem_singleton] at hp
      subst hp
      exact hfresh y hy)
    (by rw [hparams]; simp) (by rw [hparams]; rfl) (by rw [hparams]; rfl)
    hnodupEntry hentryKeys hdomain hscope hbackers
  exact Backed.reuseMoved_entry hbound hcheck hsearch hjoin hparams h.nodup hfresh hnodupEntry
    hentryKeys hscope hbackers
    (paramKind_of_checkCodeWithFuel_jump hcheck hsearch hjoin hparams hargs h.nodup hmem hkind
      hdomainX)
    hpresent hchildren h.below hedges hnext hcellNext hallocated hsync hcounted hfields hcell
    hcellObject hother hnext' hchildrenBelow hframe

/-- For every state: a variable `x` that reads an object in `logical` (a tagged one only when
`tagged` holds) reads one after the allocation of a constructor bound to `alloc` at `next`, the
move of `next` to `cell` (`State.reuseMoved`) and the binding of `param` to `.heap cell`. The two
bound variables read heap references, and the renaming keeps objects and tagged values. This
gives the premise on the pending variables of `Exec.resetSwitch_mixed_moved_lift` at the moved
entry from the same fact before the allocation. -/
theorem readsObject_reuseMoved {logical : Runtime.State} {info : CtorInfo}
    {fields : List Value} {alloc param x : FVarId} {cell next : Address} {tagged : Prop}
    (h : ∃ value, logical.read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → tagged) :
    ∃ value, ((((logical.allocateConstructor info fields).1.write alloc (.heap next)).reuseMoved
        cell next).write param (.heap cell)).read x = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload → tagged := by
  rw [State.read_write]
  split
  · exact ⟨_, rfl, trivial, fun _ h => by cases h⟩
  · show ∃ value, (((logical.allocateConstructor info fields).1.write alloc
        (.heap next)).read x).map (Value.rename (reuseRename cell next)) = some value ∧ _
    rw [State.read_write]
    split
    · exact ⟨_, rfl, trivial, fun _ h => by simp [Value.rename] at h⟩
    · obtain ⟨value, hread, hobject, htagged⟩ := h
      rw [State.read_allocateConstructor, hread]
      refine ⟨_, rfl, hobject.rename _, fun payload hp => htagged payload ?_⟩
      cases value <;> simp_all [Value.rename, Value.IsObject]

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- **The moved entry of a `resetjp` reuse at count 1, with both runs of its target.**
`Exec.resetSwitch_mixed_moved_entry`, `Exec.resetSwitch_mixed_moved_run` and
`Exec.resetSwitch_mixed_moved_counted` at the same states, from one use of
`Exec.resetSwitch_mixed_moved_tracks`: the fields of the allocation are objects, the checker
accepts the body of `r` from its entry state,
`Tracks` holds there between the moved state and the counted state after the stores with the
moved locals (both with the parameter `param` of `r` bound to `.heap cell`), the objects of the
counted state after the stores have present children, when the backers of the borrowed records
of `rEntry` lie in the domain of `r` (`entryBackers`) `Backed` holds there too
(`Backed.reuseMoved_jump` at the slow jump site), the logical run of
the body renames to a run from the moved state on every set `live` of variables that are entry
variables of `r` alive in `rEntry` (`alive_of_checkCodeWithFuel_jump`: alive at the jump) or read
values present outside `cell`, and a counted run of the body from the moved
locals gives a counted run of the `resetjp` from `counted`. The premises are those of the three
theorems. -/
theorem Exec.resetSwitch_mixed_moved_parts {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hjoins : ((logicalJoins.insert decl).insert rdecl) rsw.target =
      ((joins.insert decl).insert rdecl) rsw.target)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure) (rOut : Out),
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      rdecl.params.toList = [param] ∧
      allObjectValues fields ∧
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧
      Tracks byteOrder rEntry frame []
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId (.heap cell))
        ({ stored with
          locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
            .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
            fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
            atJump.next).locals }.write param.fvarId (.heap cell)) ∧
      ChildrenPresent stored ∧
      (entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true →
        Backed rEntry frame
          (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
            (.heap cell))
          ({ stored with
            locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
              .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
              fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
              atJump.next).locals }.write param.fvarId (.heap cell))) ∧
      (∀ live : FVarId → Prop, (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap atJump.next)).read y = some value →
          (y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
            value.SupportIn (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell)) →
        ReadsIn (fun y => y.name = param.fvarId.name ∨ live y) (fun _ => False) rdecl.value →
        ∃ movedResult, Exec (logicalModel logicalPrimitives)
            ((logicalJoins.insert decl).insert rdecl)
            (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
              sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
              rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write
              param.fvarId (.heap cell))
            rdecl.value movedResult ∧
          ExecResult.RenamedOn (reuseRename cell atJump.next)
            (fun y => y.name = param.fvarId.name ∨ live y) logicalResult movedResult) ∧
      (∀ resultM : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
        ReadsIn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
          sw.check.name :: sw.released.map (·.1.name)) (fun _ => False) rdecl.value →
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl)
          ({ stored with
            locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
              .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
              fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
              atJump.next).locals }.write param.fvarId (.heap cell))
          rdecl.value resultM →
        ∃ resultC, Exec (Runtime.model primitives.withConcreteReferenceEffects)
            (joins.insert decl) counted next resultC ∧
          ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
            sw.token.name :: sw.check.name :: sw.released.map (·.1.name)) resultM resultC) := by
  obtain ⟨atJump, stored, stored', _, target, r, rEntry', fields, args, join, slow, _,
      hdecrements, hstores, halloc, htarget', hparams, -, hrel, hrun, hrEntry', hargs', hjoin,
      hjmp, hkeys, hlogical', hmoved, ⟨hpresentC, hcellChildren, htracksSlow, hbackedSlow,
        hchildrenSlow, hedgesSlow, hcellSlow, hbelowFields, hobjectFields, hallocKind, hcellNext,
        hchildrenBelow, hframeBelow, hpresentSlow⟩, hrenamed⟩ :=
    Exec.resetSwitch_mixed_moved_tracks (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive
      hdropped hfields hbound hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo
      htype hother hscalarFree hreference hallocFresh hargs hobjects hjoins hpending
  obtain rfl := Option.some.inj (hrEntry.symm.trans hrEntry')
  -- The checker's facts on `r`: the domain of its entry state, the entry kinds of its
  -- parameters and the acceptance of its body.
  obtain ⟨entry', hentry', -, -, ⟨outBody, hcheckBody⟩, -⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  obtain rfl := Option.some.inj (hentry.symm.trans hentry')
  rw [hvalue] at hcheckBody
  obtain ⟨rEntry'', hrEntry'', hdomain, ⟨rOut, hrcheck⟩, hnext⟩ :=
    checkCodeWithFuel_jp_entry hsearch hcheckBody
  obtain rfl := Option.some.inj (hrEntry.symm.trans hrEntry'')
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨hkinds, -⟩ := hnext
  -- The jump goes to `r`.
  have hins : ∀ env : JoinEnv, (env.insert rdecl) rdecl.fvarId = some rdecl := fun env => by
    simp [JoinEnv.insert]
  rw [htarget] at hjoin hjmp htarget'
  obtain rfl : (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join) = join := by
    simpa [List.lookup] using hjoin
  rw [hins] at htarget'
  obtain rfl := Option.some.inj htarget'
  -- The moved state reads `.heap cell` for the allocated variable.
  have hallocRead : ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
      .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
      fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).read
      rsw.alloc.fvarId = some (.heap cell) := by
    rw [State.reuseMoved_write, State.read_write]
    simp [Value.rename]
  -- `Tracks` at the entry of `r`.
  have hnodupEntry : (entry.map (·.1)).Nodup := by
    have h := hmoved.nodup
    rw [hkeys] at h
    exact (List.nodup_cons.mp h).2
  have hfreshEntry : ∀ x ∈ entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name := fun x hx => hrfresh x (List.mem_cons_of_mem _ hx)
  have hnodupParams : (rdecl.params.toList.map (·.fvarId.name)).Nodup := by
    rw [hparams]
    simp
  have hpersistent : ∀ (p : Param .impure) (arg : Arg .impure),
      (p, arg) ∈ rdecl.params.toList.zip [.fvar rsw.alloc.fvarId] →
      ((rEntry.lookup p.fvarId).getD { kind := .owned 0 }).kind = .scalar ∨
        ((rEntry.lookup p.fvarId).getD { kind := .owned 0 }).kind = .persistent → False := by
    intro p arg hmem hkind
    have hp : p ∈ rdecl.params.toList := (List.of_mem_zip hmem).1
    have hk := List.all_eq_true.mp hkinds p hp
    cases hvar : rEntry.lookup p.fvarId with
    | none => simp [hvar] at hk
    | some var =>
      rw [hvar] at hk hkind
      obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp (hrtypes p hp)
      simp only [paramEntryKind, hdefinite, Option.getD_some] at hk hkind
      rcases hkind with hkind | hkind <;> rw [hkind] at hk <;> simp at hk
  obtain ⟨countedBound, hcountedBind, htracksEntry⟩ :=
    Tracks.jump_entry (primitives := logicalPrimitives)
      (primitives' := primitives.withConcreteReferenceEffects)
      (bound := (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write r.fvarId
          (.heap cell)))
      hmoved hjmp hsearch hjoin hkinds (by rw [hargs']; exact .cons (.fvar hallocRead) .nil)
      (fun x hx => hrfresh x (hkeys ▸ hx)) hnodupParams (by rw [hparams]; rfl)
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry) hrorigins
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx)
      (fun p arg hmem hkind => (hpersistent p arg (hargs' ▸ hmem) hkind).elim)
  rw [hparams] at hcountedBind
  obtain rfl := (Option.some.inj hcountedBind).symm
  -- The logical jump binds the parameter of `r` to the allocated address.
  rw [htarget] at hlogical'
  obtain ⟨ldecl, lvalues, lbound, hldecl, hlargs, hlbind, hlbody⟩ :=
    (Exec.jump_iff _ _ _ _ _ _).mp hlogical'
  rw [hins] at hldecl
  obtain rfl := Option.some.inj hldecl
  rw [hargs'] at hlargs
  cases hlargs with
  | cons hl hlrest =>
  cases hlrest
  cases hl with
  | fvar hl =>
  have hlread : ∀ {s : Runtime.State} {x : FVarId} {v : Value},
      (logicalModel logicalPrimitives).read s x = some v → s.read x = some v := fun h => h
  have hl' := hlread hl
  simp only [State.read_write, ↓reduceIte] at hl'
  obtain rfl := Option.some.inj hl'
  obtain ⟨param, hparams', rfl⟩ := bindParams_eq_some_singleton hlbind
  rw [hparams] at hparams'
  obtain ⟨rfl, -⟩ := List.cons.inj hparams'
  refine ⟨atJump, stored, fields, r, rOut, hdecrements, hstores, hparams, hobjectFields, hrcheck,
    htracksEntry, hpresentC, fun hrbackers => ?_, fun live hlive hreads => ?_,
    fun resultM hreads hrunM => ?_⟩
  · -- `Backed` at the moved entry of `r` (`Backed.reuseMoved_jump`): the slow jump site is
    -- `Backed`, the allocation at the next address moves to `cell`, and `r` binds `cell`.
    obtain ⟨var, hvarMem, hvarKind⟩ := hallocKind
    obtain ⟨hotherH, hnextH', hnextH, hallocatedH, hsyncH, hcountedH⟩ :=
      CellStores.reuseMoved_heap (info := rsw.info) (fields := fields) (x := rsw.alloc.fvarId)
        (v := .heap atJump.next) (y := rsw.alloc.fvarId) (w := .heap atJump.next)
        (z := r.fvarId) (u := .heap cell)
        (locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
          .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
          fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
          atJump.next).locals)
        (slow := ((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
          (.scalar (.uint8 1))).write sw.token .erased).write sw.flag (.scalar (.uint8 1)))
        hstores rfl rfl
    have hallocOther : ∀ (s : Runtime.State) {address : Address}, address ≠ s.next →
        (s.allocateConstructor rsw.info fields).1.heap address = s.heap address :=
      fun s address hne => by
        simp [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ hne]
    have hslowHeap : ∀ {address : Address}, address ≠ atJump.next →
        (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
          (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).heap address = atJump.heap address :=
      fun hne => hallocOther _ hne
    have hsomeSlow : ∀ address, (atJump.heap address).isSome = true →
        ((((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
          (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).heap address).isSome = true := by
      intro address hsome
      by_cases ha : address = atJump.next
      · subst ha
        exact Option.isSome_iff_exists.mpr ⟨_, hallocatedH⟩
      · rw [hslowHeap ha]
        exact hsome
    have hrn : (Value.heap atJump.next).rename (reuseRename cell atJump.next) = .heap cell := by
      simp [Value.rename]
    have hB := Backed.reuseMoved_jump (n := 0) (next := atJump.next) htracksSlow.frame_tail
      hbackedSlow hjmp hsearch
      hjoin hparams hargs' hkinds hvarMem hvarKind
      (Bool.eq_false_iff.mpr fun h => hallocFresh _ (List.contains_iff_mem.mp h) rfl)
      (by simp [State.read_write])
      (fun y hy => hrfresh y (hkeys ▸ hy) r (by rw [hparams]; exact List.mem_singleton_self _))
      (nodup_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (mem_of_entryDomain hdomain hnodupEntry hnodupParams hfreshEntry)
      (fun x hx => (entryDomain_required hdomain hnodupEntry hnodupParams hfreshEntry).2.1
        (List.mem_append_left _ hx))
      (fun x hx => hkeys ▸ List.mem_cons_of_mem _ hx) hrbackers hpresentSlow hchildrenSlow
      hedgesSlow hnextH hcellNext hallocatedH hsyncH hcountedH hbelowFields
      (fun o ho => by
        obtain rfl := Option.some.inj (hcellSlow.symm.trans ho)
        rw [hexclusive]
        exact fun h => by cases h)
      (by exact hcellChildren) hotherH hnextH'
      (fun address o hne hne' ho => hchildrenBelow address o hne ((hslowHeap hne').symm.trans ho))
      (fun root hroot => ⟨(hframeBelow root hroot).1.mono fun a ha => ⟨ha.1, hsomeSlow a ha.2⟩,
        (hframeBelow root hroot).2⟩)
    rw [State.reuseMoved_write, hrn] at hB
    exact hB
  · -- The allocated address is kept: present after the allocation and other than `cell`.
    have hcell : cell < atJump.next := by
      have hnext := Decrements.preserves_next hdecrements
      change atJump.next = counted.next at hnext
      rw [hnext]
      exact htracks.below cell object hlookup
    have hkeptNext : (Value.heap atJump.next).SupportIn
        (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell) :=
      Value.supportIn_heap ⟨Nat.ne_of_gt hcell, by rw [State.allocateConstructor_lookup]; rfl⟩
    -- An entry variable of `r` alive in its entry state is alive at the jump.
    have hst := (hrenamed live fun y value hy hread => (hlive y value hy hread).imp_left
      fun h => alive_of_checkCodeWithFuel_jump hjmp hsearch hjoin
        (by rw [hkeys]; exact List.mem_cons_of_mem _ h.1) (List.contains_iff_mem.mpr h.1)
        h.2).write_live r.fvarId hkeptNext
    obtain ⟨movedResult, hrun, hres⟩ :=
      Exec.rename (jumps := fun _ => False) hletsR hlbody (fun _ _ h => h.elim) hreads hst
    refine ⟨movedResult, ?_, hres⟩
    simpa [Value.rename] using hrun
  · -- The logical run allocates at the next address of the counted state at the jump.
    have hnext : logical.next = atJump.next := by
      have h := Decrements.preserves_next hdecrements
      change atJump.next = counted.next at h
      rw [h]
      exact htracks.rel.next.symm
    have hagree := RelRenamedOutside.agreesOn_reuseMoved (fields := fields) (info := rsw.info)
      (value := .heap atJump.next) hrel halloc (List.mem_cons_self ..)
    rw [hnext] at hagree
    obtain ⟨resultC, hrunC, hres⟩ := Exec.agreesOn_dead (jumps := fun _ => False)
      hletsO.withConcreteReferenceEffects
      (Primitives.withConcreteReferenceEffects_observation primitives) hrunM
      (fun _ _ hjump _ => False.elim hjump) hreads hagree
    exact ⟨resultC, hrun hrunC, hres⟩

/-- **The run of the target of a `resetjp` reuse at count 1 lifts, for every body that lifts.**
`Exec.resetSwitch_mixed_moved_lift` with its premises on the body of `r` (a `FinalTree` with
fitting cases and variables that read objects at the moved entry state) replaced by one premise:
the logical runs of the body from the moved entry state lift (`LogicalBodyLifts`) from every
counted state with `Tracks`, `Backed` and present children; the checker accepts the body of `r`
from its entry state `rEntry`. -/
theorem Exec.resetSwitch_mixed_moved_lift_of_body
    {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure) (rOut : Out),
      rdecl.params.toList = [param] ∧ allObjectValues fields ∧
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧ ∀ live : FVarId → Prop,
        (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next)).read y = some value →
          (y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
            value.SupportIn (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell)) →
      ReadsIn (fun y => y.name = param.fvarId.name ∨ live y) (fun _ => False) rdecl.value →
      ReadsIn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
          sw.check.name :: sw.released.map (·.1.name)) (fun _ => False) rdecl.value →
      LogicalBodyLifts logicalPrimitives primitives ((joins.insert decl).insert rdecl) rEntry frame
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
          (.heap cell)) rdecl.value →
      (entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true ∨
        Backed rEntry frame
          (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
            (.heap cell))
          ({ stored with
            locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
              .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
              fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
              atJump.next).locals }.write param.fvarId (.heap cell))) →
      ∃ (movedResult : ExecResult (logicalModel logicalPrimitives))
        (resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)),
        ExecResult.RenamedOn (reuseRename cell atJump.next)
          (fun y => y.name = param.fvarId.name ∨ live y) logicalResult movedResult ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.jp decl next) resultC ∧
        LiftedOwned true frame movedResult.ghostOfLogical resultM ∧
        ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
          sw.token.name :: sw.check.name :: sw.released.map (·.1.name)) resultM resultC := by
  obtain ⟨atJump, stored, fields, param, rOut, -, -, hparams, hobjectFields, hcheckR, htracksR,
      hpresentC, hbackedE, hrunL, hrunC⟩ :=
    Exec.resetSwitch_mixed_moved_parts (primitives := primitives) (joins := joins)
      (logicalJoins := joins) hletsR hletsO hcheck hsearch hswitch hentry htracks hbacked
      hchildren hbelow hlogical hx hlookup hpayload hexclusive hdropped hfields hbound hnodup
      hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hother hscalarFree
      hreference hallocFresh hargs hobjects rfl hpending htarget hrEntry hrtypes hrfresh
      hrorigins
  refine ⟨atJump, stored, fields, param, rOut, hparams, hobjectFields, hcheckR,
    fun live hlive hreadsL hreadsC hbody hbackedR => ?_⟩
  obtain ⟨movedResult, hmoved, hrenamed⟩ := hrunL live hlive hreadsL
  obtain ⟨resultM, hrunM, hlifted⟩ :=
    hbody movedResult hmoved _ htracksR (hbackedR.elim hbackedE id) hpresentC
  obtain ⟨resultC, hrunCounted, hagree⟩ := hrunC resultM hreadsC hrunM
  exact ⟨movedResult, resultM, resultC, hrenamed, Exec.joinPoint hrunCounted, hlifted, hagree⟩

/-- **The run of the target of a `resetjp` reuse at count 1 lifts to a counted run.** From
`Exec.resetSwitch_mixed_moved_parts`: `r` has one parameter `param`, the fields of the
allocation are objects, and for every set `live` of
variables that are entry variables of `r` alive in its entry state `rEntry` or read, after the
allocation, values with addresses present outside `cell`, when the body of `r` reads only `param`
and `live` and none of the names of the switch, has
fitting cases, and the backers of the borrowed records of `rEntry` lie in the domain of `r`
(`entryBackers`, which gives `Backed` at the moved entry) or `Backed` holds there, the logical
run of the body renames to `movedResult`, the ghost of `movedResult` lifts
(`Tracks.lift_finalTree`) to a counted run `resultM` of the body from the moved locals, and the
counted run of the `resetjp` from `counted` agrees with `resultM` outside the names of the
switch. -/
theorem Exec.resetSwitch_mixed_moved_lift {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    {signs : Name → Option (List Bool)} {names : List Name} {vars : List FVarId}
    {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩)
    (htree : FinalTree logicalPrimitives primitives signs (fun _ => []) false names vars
      rdecl.value)
    (hsigns : ∀ function flags, signs function = some flags → signature ctx function = some flags)
    (htyped : LetsHold LetTyped rdecl.value)
    (hnoShared : LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) rdecl.value)
    (hjoinsNoShared : ∀ ⦃fvarId : FVarId⦄ ⦃decl' : FunDecl .impure⦄,
      ((joins.insert decl).insert rdecl) fvarId = some decl' →
      LetsHold (fun decl => ∀ x, decl.value ≠ .isShared x) decl'.value)
    (hnames : ∀ pair ∈ rEntry, pair.1.name ∈ names) (hnoSwitch : NoSwitch rEntry)
    (htakes : ∀ x ∈ vars, takesTokenAt rEntry x = true) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure),
      rdecl.params.toList = [param] ∧ allObjectValues fields ∧ ∀ live : FVarId → Prop,
        (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next)).read y = some value →
          (y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
            value.SupportIn (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell)) →
      ReadsIn (fun y => y.name = param.fvarId.name ∨ live y) (fun _ => False) rdecl.value →
      ReadsIn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
          sw.check.name :: sw.released.map (·.1.name)) (fun _ => False) rdecl.value →
      CasesFit (Source.ghostRC (Runtime.model logicalPrimitives)) AltValue jumps
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
          (.heap cell)) rdecl.value →
      (∀ x ∈ vars, ∃ value, (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
          .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
          (.heap cell)).read x = some value ∧ value.IsObject ∧ ∀ payload,
        value = .tagged payload → (rEntry.get? x).any (!·.definite)) →
      (entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true ∨
        Backed rEntry frame
          (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
            (.heap cell))
          ({ stored with
            locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
              .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
              fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
              atJump.next).locals }.write param.fvarId (.heap cell))) →
      ∃ (movedResult : ExecResult (logicalModel logicalPrimitives))
        (resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)),
        ExecResult.RenamedOn (reuseRename cell atJump.next)
          (fun y => y.name = param.fvarId.name ∨ live y) logicalResult movedResult ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.jp decl next) resultC ∧
        LiftedOwned true frame movedResult.ghostOfLogical resultM ∧
        ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
          sw.token.name :: sw.check.name :: sw.released.map (·.1.name)) resultM resultC := by
  obtain ⟨atJump, stored, fields, param, rOut, hparams, hobjectFields, hcheckR, h⟩ :=
    Exec.resetSwitch_mixed_moved_lift_of_body hletsR hletsO hcheck hsearch hswitch hentry htracks
      hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive hdropped hfields hbound
      hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hother
      hscalarFree hreference hallocFresh hargs hobjects hpending htarget hrEntry hrtypes hrfresh
      hrorigins
  exact ⟨atJump, stored, fields, param, hparams, hobjectFields,
    fun live hlive hreadsL hreadsC hfit hvars => h live hlive hreadsL hreadsC
      (LogicalBodyLifts.of_finalTree (objects := fun _ => []) (grows := false) htree hsigns
        (fun _ _ _ _ => ctorsAt_nil _ _) (fun h => Bool.noConfusion h) htyped hnoShared
        hjoinsNoShared hfit hcheckR hnames hnoSwitch htakes hvars)⟩

/-- **The moved lift with one read check, for every body that lifts.** For every program:
`Exec.resetSwitch_mixed_moved_lift_of_body` with its two `ReadsIn` premises replaced by one check
`codeReadsOnly liveB` of the body of the target `r`, where every local that `liveB` accepts is
outside the names of the switch and is a parameter of `r`, an entry variable of `r` alive in its
entry state `rEntry`, or unbound in `logical`: `r` has one parameter `param`, the fields of the
allocation are objects, the checker accepts the body of `r` from `rEntry`, and the conclusion of
the lift holds at the set of variables that are `param` or outside the names of the switch and
alive in `rEntry` or unbound in `logical`. -/
theorem Exec.resetSwitch_mixed_moved_lift_reads_of_body
    {primitives logicalPrimitives : Runtime.Primitives}
    {joins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hletsR : logicalPrimitives.LetRenaming) (hletsO : primitives.LetObservation)
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks logicalPrimitives.byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hbelow : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name)) logical)
    (hlogical : Exec (logicalModel logicalPrimitives) (joins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hbound : ∀ z ∈ sw.masked, (logical.read z).isSome)
    (hnodup : (decl.params.toList.map (·.fvarId.name)).Nodup)
    (hfresh : ∀ x ∈ checked.map (·.1), ∀ param ∈ decl.params.toList,
      x.name ≠ param.fvarId.name)
    (horigins : EntryOrigins ⟨decl.params.toList, checked.map (·.1), entry⟩)
    (hvalue : decl.value = .jp rdecl (.cases cases)) (hdiscr : cases.discr = sw.flag)
    (hunique : ∀ pair ∈ entry, ∀ origin size,
      pair.2.kind = .token (some sw.flag) origin size → pair.1 = sw.token)
    (hreuse : reuseSwitchOf? fuel sw.token cases.alts.toList = some rsw)
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hother : object.header.other = rsw.info.size)
    (hscalarFree : rsw.info.usize = 0 ∧ rsw.info.ssize = 0)
    (hreference : rsw.info.isScalar = false)
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hargs : ∀ y, Arg.fvar y ∈ rsw.args → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
      sw.token.name :: sw.check.name :: sw.released.map (·.1.name))
    (hobjects : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value, logical.read y = some value ∧
      value.IsObject)
    (hpending : ∀ x, PendingOrigin entry sw.token x →
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x ≠ some (.heap cell))
    (htarget : rsw.target = rdecl.fvarId)
    (hrEntry : ctx.entries.lookup rdecl.fvarId = some rEntry)
    (hrtypes : ∀ param ∈ rdecl.params.toList, (refType param.type).isSome = true)
    (hrfresh : ∀ x ∈ rsw.alloc.fvarId :: entry.map (·.1), ∀ param ∈ rdecl.params.toList,
      x.name ≠ param.fvarId.name)
    (hrorigins : EntryOrigins ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩)
    (liveB : FVarId → Bool)
    (hreadsB : codeReadsOnly liveB (fun _ => false) rdecl.value = true)
    (hliveB : ∀ y, liveB y = true → y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
        sw.token.name :: sw.check.name :: sw.released.map (·.1.name) ∧
      ((∃ p ∈ rdecl.params.toList, y.name = p.fvarId.name) ∨
        (y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
        logical.read y = none)) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure) (rOut : Out),
      rdecl.params.toList = [param] ∧ allObjectValues fields ∧
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧
      (LogicalBodyLifts logicalPrimitives primitives ((joins.insert decl).insert rdecl) rEntry
        frame
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
          sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
          rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
          (.heap cell)) rdecl.value →
      (entryBackers ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ = true ∨
        Backed rEntry frame
          (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId
            (.heap cell))
          ({ stored with
            locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
              .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
              fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
              atJump.next).locals }.write param.fvarId (.heap cell))) →
      ∃ (movedResult : ExecResult (logicalModel logicalPrimitives))
        (resultM resultC : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)),
        ExecResult.RenamedOn (reuseRename cell atJump.next)
          (fun y => y.name = param.fvarId.name ∨ y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
            sw.token.name :: sw.check.name :: sw.released.map (·.1.name) ∧
            ((y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
              logical.read y = none)) logicalResult movedResult ∧
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.jp decl next) resultC ∧
        LiftedOwned true frame movedResult.ghostOfLogical resultM ∧
        ExecResult.AgreesOn (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name ::
          sw.token.name :: sw.check.name :: sw.released.map (·.1.name)) resultM resultC) := by
  obtain ⟨atJump, stored, fields, param, rOut, hparams, hobjectFields, hcheckR, h⟩ :=
    Exec.resetSwitch_mixed_moved_lift_of_body hletsR hletsO hcheck hsearch hswitch hentry htracks
      hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive hdropped hfields hbound
      hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hother
      hscalarFree hreference hallocFresh hargs hobjects hpending htarget hrEntry hrtypes hrfresh
      hrorigins
  refine ⟨atJump, stored, fields, param, rOut, hparams, hobjectFields, hcheckR, ?_⟩
  refine h (fun y => y.name ∉ rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name) ∧
      ((y ∈ entry.map (·.1) ∧ Source.Ownership.State.alive rEntry y = true) ∨
        logical.read y = none))
    (fun y value hy hread => hy.2.elim Or.inl fun hnone => ?_)
    (ReadsIn.of_codeReadsOnly (fun y hy => ?_) (fun _ h => by cases h) hreadsB)
    (ReadsIn.of_codeReadsOnly (fun y hy => (hliveB y hy).1) (fun _ h => by cases h) hreadsB)
  · -- Outside the names of the switch, the state after the allocation reads what `logical` reads.
    have hya : y.name ≠ rsw.alloc.fvarId.name := fun he => hy.1 (by simp [he])
    have hyf : y.name ≠ sw.flag.name := fun he => hy.1 (by simp [he])
    have hyt : y.name ≠ sw.token.name := fun he => hy.1 (by simp [he])
    have hyc : y.name ≠ sw.check.name := fun he => hy.1 (by simp [he])
    rw [State.read_write_of_name_ne _ _ _ _ hya, State.read_allocateConstructor,
      State.read_write_of_name_ne _ _ _ _ hyf, State.read_write_of_name_ne _ _ _ _ hyt,
      State.read_write_of_name_ne _ _ _ _ hyc, hnone] at hread
    cases hread
  · obtain ⟨hdead, ⟨p, hp, hname⟩ | hcase⟩ := hliveB y hy
    · rw [hparams, List.mem_singleton] at hp
      subst hp
      exact .inl hname
    · exact .inr ⟨hdead, hcase⟩

end CertiLean
