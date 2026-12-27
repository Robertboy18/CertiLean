/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Reuse
public import CertiLean.Simulation.Ownership.ResetDelete
public import CertiLean.Source.Ownership.CellAlias
public import CertiLean.Source.Ownership.FactsOff
public import CertiLean.Source.Ownership.ResetReuse
public import CertiLean.Source.Ownership.TreeFacts

/-!
# The reuse arm of the `isShared` switch, lifted to the logical run

The fast arm of the `isShared` switch on `.heap cell` at the count 1 drops some fields of `cell`
and keeps the cell for a later `reuse`. The slow arm of that reuse allocates a fresh object at
the address `next` of the state. `Decrements.exclusiveArm_edges_next`: after the decrements of
the fast arm no object outside `cell` has an edge into `next`, the edge count that the slow arm
of `Exec.reuseSwitch_slow_of_logical` asks for. `ChildrenPresent` of the state after the
decrements need not hold, since the decrements may free the dropped children of `cell` while
`cell` still lists them; the objects outside `cell` keep present children.

`Tracks.reuse_slow_moved`: after the slow arm in the logical run and the stores of the fast arm
into `cell` in the counted run, `Tracks` holds at the logical state in which the allocation at
`next` moves to `cell` (`State.reuseMoved`), with no reuse cells. The stores act on the heap only
(`CellStores.withLocals`), so they run the same from a counted state with other locals;
`Tracks.reuse_slow_moved_of_args` takes them from such a state and identifies the fields of the
allocation with the values of its arguments in the logical state.

The renaming of that move keeps the addresses `PresentOutside counted cell`: present in the
counted state, other than `cell`. `State.RenamedOn.reuseMoved_present` gives the renaming at the
logical state from `ChildrenPresentExcept` and no edge into `cell` in the counted state
(`Decrements.exclusiveArm_presentExcept` after the decrements of the fast arm,
`ChildrenPresentExcept.allocateConstructor_write` after an allocation whose fields do not read
`cell`, which `Tracks.consumeArgs_not_cell` gives for the arguments that the checker consumes),
and from live locals that read values with such addresses.

`Backed.supportIn_presentOutside` gives those reads for every alive variable: with `Backed` at a
checker state and a later counted state that keeps the objects, has present children outside
`cell` and no edge into `cell`, the alive variables read such addresses when the frame and the
variables with a token, the scalars and the persistent ones do (`Descends.supportIn_presentOutside`
for the descent from an alive backer, `Backs.supportIn_presentOutside` for the frame).
`Tracks.alive_presentOutside` discharges those premises when the token of the exclusive `cell`
is in front of the frame: the other frame roots (`Holds.frame_presentOutside`) and the variables
with a token, the scalars and the persistent ones (`Tracks.base_presentOutside`) do not read
`cell`. `Tracks.reuse_slow_present` applies it at the slow arm of `reuseSwitch`: the fields of the
allocation are present and other than `cell`, the counted state after the allocation has present
children outside `cell` and no edge into `cell`, the checker state after it is `Backed`, and its
alive variables read addresses present outside `cell`. `Tracks.renamedOn_reuseMoved` gives the
renaming of the move from the checker, on every set of locals that are alive or read such
addresses. `Exec.reuseSwitch_slow_present` puts `Tracks.reuse_slow_present` behind
`Exec.reuseSwitch_slow_of_logical`: from the checker's acceptance of the reuse switch and the
logical run of its slow arm, at the token of the exclusive `cell` in front of the frame, it gives
the allocation and the jump of the slow arm together with these facts after the allocation.

`Exec.resetSwitch_mixed_slow_present` is the case of count 1 at a `resetjp` whose body is a reuse
switch: the counted run takes the fast arm of the `isShared` switch, the logical run both slow
arms. `Tracks.resetEntry_fast` gives `Tracks` at the logical entry state of the `resetjp` and the
counted heap after the decrements of the fast arm, with the token of `cell` in front of the frame;
`Decrements.exclusiveArm_presentExcept` and `Decrements.exclusiveArm_edges_next` give the counted
premises of `Exec.reuseSwitch_slow_present` there, and `Tracks.renamedOn_reuseMoved` the renaming
of the move after the allocation. `Exec.resetSwitch_mixed_moved_tracks` puts it together with
`Exec.resetSwitch_mixed_reuse_logical`: at the counted state with the heap of the counted run at
its jump, `Tracks.reuse_slow_moved_of_args` gives `Tracks` at the moved state, against the counted
state after the stores into `cell`, and the move renames the logical state after the allocation
to the moved one on the variables whose values avoid `cell`; the counted state after the stores
has present children (`ChildrenPresent.cellStores`). `Exec.resetSwitch_mixed_moved_entry`
follows the jump of the slow arm to the join point `r` declared in the body of the `resetjp`
(`Tracks.jump_entry`): the moved state reads `.heap cell` for the allocated variable, so both
states bind the parameter of `r` to `.heap cell`, and `Tracks` holds there for the entry state of
`r`. `Exec.resetSwitch_mixed_moved_run` renames the logical run of the body of `r` (`Exec.rename`)
to a run from the moved state. `RelRenamedOutside.agreesOn_reuseMoved`: outside the names of the
switch, the counted state after the stores agrees with the same state with the moved locals, the
premise of `Exec.agreesOn_dead` for the counted run of the body of `r`, and
`Exec.resetSwitch_mixed_moved_counted` moves a counted run of that body from the moved locals to
a counted run of the `resetjp` from the counted state. The composition of the three
(`Exec.resetSwitch_mixed_moved_parts`) and the lift of the logical run of the body of `r` to a
counted run of the `resetjp` (`Exec.resetSwitch_mixed_moved_lift`) follow in
`CertiLean.Simulation.Ownership.ResetReuseFinal`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- The fast arm of the `isShared` switch on `.heap cell` at count 1, from a state whose objects
have present synchronous children and lie below `next`: after every run of the decrements of the
fields `dropped` of `cell`, no object outside `cell` has an edge into `next`. The objects outside
`cell` keep present children (`Decrements.children_outside` with the reuse cell `cell`); the
children of `cell` itself may have been freed, so `ChildrenPresent` of the final state need not
hold. -/
theorem Decrements.exclusiveArm_edges_next {state final : Runtime.State}
    {roots fields kept dropped : List Runtime.Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept [] (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hchildren : ChildrenPresent state)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hsync : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped state final) :
    final.heapOwnedCountExcept [cell] final.next = 0 := by
  have hnil : state.CellsOwnedBy [] roots := fun _ h => by cases h
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hnil hlookup hexclusive hsync hfields hnotin
  obtain ⟨-, -, -, hbelowFinal, -⟩ :=
    hcovers.exclusiveArm hbelow hnil hlookup hexclusive hsync hfields hnotin hdecrements
  obtain ⟨children, hsync', hpresent⟩ := hchildren cell object hlookup
  rw [hsync] at hsync'
  obtain rfl := Option.some.inj hsync'
  have hdropped : ∀ value ∈ dropped, PresentValue state value := fun value hmem =>
    hpresent value (hfields.mem_iff.mpr (List.mem_append_left _ hmem))
  have hout := Decrements.children_outside hdecrements hbelow hmoved hcells'
    (fun address object _ => hchildren address object) hdropped
  exact CertiLean.CompCert.V318.Concrete.Runtime.heapOwnedCountExcept_next_of_present
    hbelowFinal hout

/-- `Tracks` after the slow arm of a reuse switch moves to the state of the fast arm. The logical
run allocates the constructor `info` with the fields `fields` at `next` (the next address of
`counted`) and binds the dead variable `x` to it; the counted run stores into the reuse cell
`cell` (count 1, its token in the frame) the same object up to its count (`CellStores`). When
`Holds` held before the allocation, `Tracks` holds after it with the reuse cell `cell`, no record
claims a fact about the object at `cell` (`FactsOff`), the logical state lies below `next` outside
the dead names and the fields lie below `next`: `Tracks` holds at the moved logical state, in
which the allocation sits at `cell` (`State.reuseMoved`), and the counted state after the stores
with the locals of the moved state, with no reuse cells. -/
theorem Tracks.reuse_slow_moved {byteOrder : ByteOrder} {state0 state : Ownership.State}
    {frame : List Runtime.Value} {cell : Address} {logical counted stored : Runtime.State}
    {old reused : HeapObject} {info : CtorInfo} {fields : List Runtime.Value} {x : FVarId}
    {dead : List Name}
    (h0 : Holds state0 (.heap cell :: frame) [cell] logical counted)
    (h : Tracks byteOrder state (.heap cell :: frame) [cell]
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write x (.heap counted.next)))
    (hstale : FactsOff state
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next)) cell)
    (hbelow : BelowNext dead logical) (hdead : x.name ∈ dead)
    (hlookup : counted.heap cell = some old)
    (hexclusive : old.header.references = .singleThreaded 1)
    (hstores : CellStores cell counted stored) (hreused : stored.heap cell = some reused)
    (hmatch : HeapObject.initialConstructor info fields =
      reused.withReferences (.singleThreaded 1))
    (hchildren : ∀ value ∈ fields, value.Below counted.next) :
    Tracks byteOrder state frame []
      (((logical.allocateConstructor info fields).1.write x (.heap counted.next)).reuseMoved
        cell counted.next)
      { stored with
        locals := (((logical.allocateConstructor info fields).1.write x
          (.heap counted.next)).reuseMoved cell counted.next).locals } := by
  have hnext : logical.next = counted.next := h0.rel.next.symm
  have hcell : cell < counted.next := h0.below cell old hlookup
  obtain ⟨-, hsnext, hsother⟩ := hstores.frame
  obtain ⟨-, -, -, reused', hreused', hrefs⟩ :=
    hstores.coversExcept (List.mem_singleton_self cell) h0.covers hlookup
  rw [hreused] at hreused'
  cases hreused'
  have hrelOut : RelOutside dead logical counted :=
    ⟨h0.rel.erasure.objects, fun y _ => h0.rel.read y, h0.rel.next⟩
  have halloc : Allocation dead logical
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next))
      (HeapObject.initialConstructor info fields) :=
    (Allocation.allocate dead logical _).write hdead _
  have hallocC : Allocation [x.name] counted
      ((counted.allocateConstructor info fields).1.write x (.heap counted.next))
      (HeapObject.initialConstructor info fields) :=
    (Allocation.allocate _ counted _).write (List.mem_singleton_self _) _
  have hfieldsAlloc : ∃ children,
      (HeapObject.initialConstructor info fields).payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, value.Below logical.next :=
    ⟨fields, rfl, fun value hvalue => hnext ▸ hchildren value hvalue⟩
  have hmoved := RelOutside.reuse_moved hrelOut hbelow hstores hreused halloc hfieldsAlloc
    ⟨_, hmatch⟩
  rw [hnext] at hmoved
  refine Tracks.reuse_moved (old := old) (allocated := HeapObject.initialConstructor info fields)
    (reused := reused) h hcell hallocC.next
    ((hallocC.other cell (Nat.ne_of_lt hcell)).trans hlookup)
    hexclusive hallocC.lookup hreused (by rw [hmatch]; rfl) (by rw [hmatch]; rfl)
    (by rw [hrefs, hexclusive]; rfl)
    (fun address haddress hlt => (hsother address haddress).trans
      (hallocC.other address (Nat.ne_of_lt hlt)).symm)
    ⟨⟨rfl, hmoved.objects⟩, hsnext⟩
    (fun address object hobject => by
      by_cases hac : address = cell
      · subst hac
        exact hsnext ▸ hcell
      · exact hsnext ▸ h0.below address object ((hsother address hac).symm.trans hobject))
    (fun value hvalue address haddress => by
      subst haddress
      obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp
        (h0.live address (List.mem_append_right _ (List.mem_cons_of_mem _ hvalue)))
      exact h0.below address found hfound)
    (fun address object objectFields usizeFields scalarBytes _ hobject hpayload => by
      obtain ⟨references, hlogical⟩ := h.rel.erasure.objects address object hobject
      have := Allocation.objectFields_reuseRename (cell := cell) halloc hbelow hfieldsAlloc
        hlogical (by rw [← hpayload]; rfl)
      rw [hnext] at this
      exact this)
    hstale

/-- An object whose synchronous children have kept addresses has kept addresses. -/
theorem _root_.CertiLean.Runtime.HeapObject.SupportIn.of_synchronousChildren
    {kept : Address → Prop} {object : HeapObject} {children : List Runtime.Value}
    (hchildren : object.payload.synchronousChildren? = some children)
    (h : ∀ value ∈ children, value.SupportIn kept) : object.SupportIn kept := by
  intro r₁ r₂ hr
  have hmap : ∀ values : List Runtime.Value, (∀ value ∈ values, value.SupportIn kept) →
      values.map (Value.rename r₁) = values.map (Value.rename r₂) := fun values hvalues =>
    List.map_congr_left fun value hvalue => hvalues value hvalue r₁ r₂ hr
  obtain ⟨header, payload⟩ := object
  cases payload with
  | constructor fields usizeFields scalarBytes =>
      simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
      subst hchildren
      simp only [HeapObject.rename, Payload.rename, hmap _ h]
  | closure function arity fixedArgs =>
      simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
      subst hchildren
      simp only [HeapObject.rename, Payload.rename, hmap _ h]
  | array size capacity elements =>
      simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
      subst hchildren
      simp only [HeapObject.rename, Payload.rename, hmap _ h]
  | thunk value closure =>
      simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
      subst hchildren
      have hvalue : value.map (Value.rename r₁) = value.map (Value.rename r₂) := by
        cases value with
        | none => rfl
        | some v => exact congrArg some (h v (by simp) r₁ r₂ hr)
      have hclosure : closure.map (Value.rename r₁) = closure.map (Value.rename r₂) := by
        cases closure with
        | none => rfl
        | some v => exact congrArg some (h v (by simp) r₁ r₂ hr)
      simp only [HeapObject.rename, Payload.rename, hvalue, hclosure]
  | ref value =>
      simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
      subst hchildren
      have hvalue : value.map (Value.rename r₁) = value.map (Value.rename r₂) := by
        cases value with
        | none => rfl
        | some v => exact congrArg some (h v (by simp) r₁ r₂ hr)
      simp only [HeapObject.rename, Payload.rename, hvalue]
  | scalarArray | string | mpz | external => rfl
  | promise | task | structArray | reserved => cases hchildren

/-- The kept addresses of a move of the last allocation into `cell`: present in the counted
state, other than `cell`. -/
def PresentOutside (counted : Runtime.State) (cell : Address) (address : Address) : Prop :=
  address ≠ cell ∧ (counted.heap address).isSome

/-- Every logical object at an address present in the counted state outside `cell` has its
addresses there too, when the counted state erases the logical one, every counted object but the
one at `cell` has present synchronous children, and no counted object outside `cell` has an edge
into it. -/
theorem PresentOutside.heap_support {logical counted : Runtime.State} {cell : Address}
    (herasure : counted.CountErasure logical) (hbelow : counted.HeapBelowNext)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0) :
    ∀ address object, PresentOutside counted cell address → logical.heap address = some object →
      object.SupportIn (PresentOutside counted cell) := by
  intro address object ⟨hne, hsome⟩ hlookup
  obtain ⟨counted₀, hcounted⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨references, hlogical⟩ := herasure.objects address counted₀ hcounted
  rw [hlogical] at hlookup
  cases hlookup
  obtain ⟨children, hsync, hpresent⟩ := hchildren address counted₀ hne hcounted
  refine HeapObject.SupportIn.withReferences
    (HeapObject.SupportIn.of_synchronousChildren hsync fun value hvalue => ?_) references
  cases value with
  | heap target =>
      refine Value.supportIn_heap ⟨fun htarget => ?_, hpresent _ hvalue⟩
      subst htarget
      have := heapOwnedCountExcept_pos_of_mem (cells := [target]) hbelow (by simpa using hne)
        hcounted hsync hvalue
      omega
  | tagged n => exact Value.SupportIn.tagged _ n
  | scalar s => exact fun _ _ _ => rfl

/-- `State.RenamedOn.reuseMoved` with the kept addresses present in the counted state outside
`cell`: the live locals must read values with such addresses. -/
theorem State.RenamedOn.reuseMoved_present {cell next : Address} {live : FVarId → Prop}
    {logical counted : Runtime.State} (hcell : cell < next) (hnext : logical.next = next + 1)
    (hrel : Rel logical counted) (hbelow : counted.HeapBelowNext)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hread : ∀ y value, live y → logical.read y = some value →
      value.SupportIn (PresentOutside counted cell)) :
    State.RenamedOn (reuseRename cell next) (PresentOutside counted cell) live logical
      (logical.reuseMoved cell next) :=
  State.RenamedOn.reuseMoved hcell hnext (fun h => h.1 rfl) hread
    (PresentOutside.heap_support hrel.erasure hbelow hchildren hedges)
    (fun address ⟨_, hsome⟩ => by
      obtain ⟨object, hobject⟩ := Option.isSome_iff_exists.mp hsome
      exact hrel.next ▸ hbelow address object hobject)

/-- The fast arm of the `isShared` switch on `.heap cell` at count 1, from a state whose objects
have present synchronous children: after every run of the decrements of the fields `dropped` of
`cell`, every object outside `cell` keeps present synchronous children, and none has an edge into
`cell`. -/
theorem Decrements.exclusiveArm_presentExcept {state final : Runtime.State}
    {roots fields kept dropped : List Runtime.Value} {cell : Address} {object : HeapObject}
    (hcovers : state.CoversExcept [] (.heap cell :: roots) [])
    (hbelow : state.HeapBelowNext) (hchildren : ChildrenPresent state)
    (hlookup : state.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hsync : object.payload.synchronousChildren? = some fields)
    (hfields : fields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped state final) :
    ChildrenPresentExcept final cell ∧ final.heapOwnedCountExcept [cell] cell = 0 := by
  have hnil : state.CellsOwnedBy [] roots := fun _ h => by cases h
  have hnotin : cell ∉ ([] : List Address) := by simp
  obtain ⟨hmoved, hcells'⟩ :=
    hcovers.toReuseCell hbelow hnil hlookup hexclusive hsync hfields hnotin
  obtain ⟨hcoversFinal, -, hfinal, -, -⟩ :=
    hcovers.exclusiveArm hbelow hnil hlookup hexclusive hsync hfields hnotin hdecrements
  obtain ⟨children, hsync', hpresent⟩ := hchildren cell object hlookup
  rw [hsync] at hsync'
  obtain rfl := Option.some.inj hsync'
  have hdropped : ∀ value ∈ dropped, PresentValue state value := fun value hmem =>
    hpresent value (hfields.mem_iff.mpr (List.mem_append_left _ hmem))
  have hout := Decrements.children_outside hdecrements hbelow hmoved hcells'
    (fun address object _ => hchildren address object) hdropped
  have hcount : object.header.references.count? = some 1 := by
    rw [hexclusive]
    rfl
  obtain ⟨-, hzero⟩ := (hcoversFinal.perm List.perm_middle).cell_sole_root hfinal hcount
  exact ⟨fun address object hne => hout address object (by simpa using hne), hzero⟩

/-- Allocating a constructor whose fields are tagged values or present objects other than `cell`
at `next`, and binding a local, keeps the synchronous children of every object but `cell`
present and adds no edge into `cell`. -/
theorem ChildrenPresentExcept.allocateConstructor_write {state : Runtime.State} {cell : Address}
    {fields : List Runtime.Value} (hchildren : ChildrenPresentExcept state cell)
    (hedges : state.heapOwnedCountExcept [cell] cell = 0) (hcell : cell < state.next)
    (hfields : ∀ value ∈ fields, PresentValue state value) (hfresh : .heap cell ∉ fields)
    (info : CtorInfo) (x : FVarId) (value : Runtime.Value) :
    ChildrenPresentExcept ((state.allocateConstructor info fields).1.write x value) cell ∧
      ((state.allocateConstructor info fields).1.write x value).heapOwnedCountExcept [cell]
        cell = 0 := by
  refine ⟨fun address object hne hlookup => ?_, ?_⟩
  · change (state.allocateConstructor info fields).1.heap address = some object at hlookup
    by_cases haddress : address = state.next
    · subst haddress
      rw [State.allocateConstructor_lookup] at hlookup
      cases hlookup
      exact ⟨fields, rfl, fun value hmem =>
        (hfields value hmem).mono fun _ => state.allocateConstructor_isSome info fields⟩
    · have hold : state.heap address = some object := by
        simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ haddress]
          using hlookup
      obtain ⟨children, hsynchronous, hpresent⟩ := hchildren address object hne hold
      exact ⟨children, hsynchronous, fun value hmem =>
        (hpresent value hmem).mono fun _ => state.allocateConstructor_isSome info fields⟩
  · change (state.allocateConstructor info fields).1.heapOwnedCountExcept [cell] cell = 0
    rw [State.allocateConstructor_heapOwnedCountExcept state info fields
      (by simpa using (Nat.ne_of_lt hcell).symm) cell, hedges, ownedAddressCount_eq_zero hfresh]

/-- Every variable argument that `consumeArgs` accepts has a record whose kind is a scalar, a
constant or holds a token. -/
theorem consumeArgs_mem_kind {x : FVarId} :
    ∀ {args : List (Arg .impure)} {state middle : Ownership.State},
      Ownership.consumeArgs state args = .ok middle → Arg.fvar x ∈ args →
      ∃ var, state.get? x = some var ∧
        (var.kind = .scalar ∨ var.kind = .persistent ∨ 0 < var.kind.tokens)
  | [], _, _, _, hmem => absurd hmem List.not_mem_nil
  | .fvar y :: args, state, middle, hconsume, hmem => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next first hfirst =>
          obtain ⟨var, hget, hcases⟩ := consume_eq_ok hfirst
          by_cases hxy : x = y
          · subst hxy
            refine ⟨var, hget, ?_⟩
            rcases hcases with ⟨-, htakes, -⟩ | ⟨var', htokens, -, -, -⟩
            · rcases kind_of_consume hfirst hget htakes with h | h
              · exact .inl h
              · exact .inr (.inl h)
            · exact .inr (.inr (by omega))
          · have hrest : Arg.fvar x ∈ args := by
              rcases List.mem_cons.mp hmem with h | h
              · cases h
                exact absurd rfl hxy
              · exact h
            obtain ⟨var₁, hget₁, hkind⟩ := consumeArgs_mem_kind hconsume hrest
            rcases hcases with ⟨-, -, rfl⟩ | ⟨var', -, -, -, rfl⟩
            · exact ⟨var₁, hget₁, hkind⟩
            · rw [get?_set_of_ne var' (Ne.symm hxy)] at hget₁
              exact ⟨var₁, hget₁, hkind⟩
  | .erased :: args, _, _, hconsume, hmem =>
      consumeArgs_mem_kind (args := args) hconsume
        ((List.mem_cons.mp hmem).resolve_left fun h => by cases h)
  | .type _ _ :: args, _, _, hconsume, hmem =>
      consumeArgs_mem_kind (args := args) hconsume
        ((List.mem_cons.mp hmem).resolve_left fun h => by cases h)

/-- A heap value among the values of arguments is the value of a variable argument. -/
theorem _root_.CertiLean.EvalArgs.heap_mem {primitives : Runtime.Primitives}
    {state : Runtime.State} {address : Address} :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (Runtime.model primitives) state args values → .heap address ∈ values →
      ∃ x, Arg.fvar x ∈ args ∧ state.read x = some (.heap address)
  | _, _, .nil, hmem => absurd hmem List.not_mem_nil
  | _, _, .cons harg hargs, hmem => by
      rcases List.mem_cons.mp hmem with heq | hrest
      · cases harg with
        | erased => cases heq
        | fvar hread =>
            subst heq
            exact ⟨_, List.mem_cons_self, hread⟩
      · obtain ⟨x, hx, hread⟩ := hargs.heap_mem hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, hread⟩

/-- The values of arguments that the checker consumes are not a cell of count 1 whose token is in
front of the frame: a variable that reads the cell holds no token and is neither a scalar nor a
constant (`Tracks.cell_reader`), and `consumeArgs` accepts no such variable. -/
theorem Tracks.consumeArgs_not_cell {byteOrder : ByteOrder} {primitives : Runtime.Primitives}
    {state middle : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} {cell : Address} {object : HeapObject}
    {args : List (Arg .impure)} {fields : List Runtime.Value}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hconsume : Ownership.consumeArgs state args = .ok middle)
    (hargs : EvalArgs (Runtime.model primitives) counted args fields) :
    Runtime.Value.heap cell ∉ fields := by
  intro hmem
  obtain ⟨x, hx, hread⟩ := hargs.heap_mem hmem
  obtain ⟨var, hget, hkind⟩ := consumeArgs_mem_kind hconsume hx
  obtain ⟨htokens, hscalar, hpersistent⟩ := h.cell_reader hlookup hexclusive (x, var)
    (mem_of_get? hget) ((h.rel.read x).symm.trans hread)
  rcases hkind with hk | hk | hk
  · exact hscalar hk
  · exact hpersistent hk
  · dsimp only at htokens
    omega

/-- A descendant of a root with addresses present outside `cell` has its addresses there too,
when every object but the one at `cell` has present synchronous children and no object outside
`cell` has an edge into `cell`. -/
theorem Descends.supportIn_presentOutside {counted : Runtime.State} {root value : Runtime.Value}
    {cell : Address} (h : Descends counted root value)
    (hchildren : ChildrenPresentExcept counted cell) (hbelow : counted.HeapBelowNext)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hroot : root.SupportIn (PresentOutside counted cell)) :
    value.SupportIn (PresentOutside counted cell) := by
  induction h with
  | refl => exact hroot
  | @child address value _ _ hchild ih =>
      obtain ⟨hne, hsome⟩ := ih.kept_of_heap
      obtain ⟨object, hlookup⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨children, hsync, hmem⟩ := hchild object hlookup
      obtain ⟨children', hsync', hpresent⟩ := hchildren address object hne hlookup
      rw [hsync] at hsync'
      obtain rfl := Option.some.inj hsync'
      cases value with
      | heap target =>
          refine Value.supportIn_heap ⟨fun htarget => ?_, hpresent _ hmem⟩
          subst htarget
          have := heapOwnedCountExcept_pos_of_mem (cells := [target]) hbelow
            (by simpa using hne) hlookup hsync hmem
          omega
      | tagged n => exact Value.SupportIn.tagged _ n
      | scalar s => exact fun _ _ _ => rfl

/-- A value backed by roots with addresses present outside `cell` in a later state that keeps
the objects has its addresses there too, when the object at `cell` is not persistent. -/
theorem Backs.supportIn_presentOutside {counted final : Runtime.State}
    {roots : List Runtime.Value} {value : Runtime.Value} {cell : Address}
    (h : Backs counted roots value) (hkeep : Keeps counted final)
    (hchildren : ChildrenPresentExcept final cell) (hbelow : final.HeapBelowNext)
    (hedges : final.heapOwnedCountExcept [cell] cell = 0)
    (hroots : ∀ root ∈ roots, root.SupportIn (PresentOutside final cell))
    (hcell : ∀ object, final.heap cell = some object → object.header.references ≠ .uncounted) :
    value.SupportIn (PresentOutside final cell) := by
  obtain ⟨root, hroot, hdescends⟩ := h
  refine (hdescends.keep hkeep).supportIn_presentOutside hchildren hbelow hedges ?_
  rcases hroot with hmem | hpersistent
  · exact hroots root hmem
  · cases root with
    | heap address =>
        obtain ⟨object, hlookup, huncounted⟩ := hkeep.persistent _ hpersistent address rfl
        refine Value.supportIn_heap ⟨fun haddress => ?_, by simp [hlookup]⟩
        subst haddress
        exact hcell object hlookup huncounted
    | tagged n => exact Value.SupportIn.tagged _ n
    | scalar s => exact fun _ _ _ => rfl

/-- **The alive variables read addresses present outside the cell.** With `Backed` at a
checker state, a frame and a pair of states, and a later counted state that keeps the objects,
has present children outside `cell` and no edge into `cell`: when the frame roots and the
variables that hold a token, are scalars or are persistent read values with addresses present
outside `cell` in the later state, so does every alive variable. A borrow without a token
descends from the frame, a persistent value or the value of an alive backer; tokens and flags
are backed by the frame. -/
theorem Backed.supportIn_presentOutside {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted final : Runtime.State} {cell : Address}
    (h : Backed state frame logical counted) (hkeep : Keeps counted final)
    (hchildren : ChildrenPresentExcept final cell) (hbelow : final.HeapBelowNext)
    (hedges : final.heapOwnedCountExcept [cell] cell = 0)
    (hframe : ∀ root ∈ frame, root.SupportIn (PresentOutside final cell))
    (hcell : ∀ object, final.heap cell = some object → object.header.references ≠ .uncounted)
    (hbase : ∀ y var value, state.get? y = some var →
      (0 < var.kind.tokens ∨ var.kind = .scalar ∨ var.kind = .persistent) →
      logical.read y = some value → value.SupportIn (PresentOutside final cell)) :
    ∀ fuel y, aliveWithFuel state fuel y = true → ∀ value, logical.read y = some value →
      value.SupportIn (PresentOutside final cell) := by
  have hbacks : ∀ value, Backs counted frame value →
      value.SupportIn (PresentOutside final cell) := fun value hvalue =>
    hvalue.supportIn_presentOutside hkeep hchildren hbelow hedges hframe hcell
  intro fuel
  induction fuel with
  | zero => intro y halive; simp [aliveWithFuel] at halive
  | succ fuel ih =>
      intro y halive value hread
      cases hget : state.get? y with
      | none => simp [aliveWithFuel, hget] at halive
      | some var =>
          have hkb := h (y, var) (mem_of_get? hget) value hread
          dsimp only at hkb
          cases hk : var.kind with
          | owned n =>
              simp only [aliveWithFuel, hget, hk] at halive
              exact hbase y var value hget (.inl (by simpa [hk, Kind.tokens] using halive)) hread
          | borrowed backers n =>
              rw [hk] at hkb
              by_cases hn : 0 < n
              · exact hbase y var value hget (.inl (by simpa [hk, Kind.tokens] using hn)) hread
              · simp only [aliveWithFuel, hget, hk, hn, decide_false, Bool.false_or,
                  List.all_eq_true] at halive
                rcases hkb with hvalue | ⟨backer, hmem, -, backerValue, hbackerRead, hdescends⟩
                · exact hbacks value hvalue
                · exact (hdescends.keep hkeep).supportIn_presentOutside hchildren hbelow hedges
                    (ih backer (halive backer hmem) backerValue hbackerRead)
          | scalar => exact hbase y var value hget (.inr (.inl hk)) hread
          | persistent => exact hbase y var value hget (.inr (.inr hk)) hread
          | token flag origin size =>
              rw [hk] at hkb
              exact hbacks value hkb
          | flag =>
              rw [hk] at hkb
              exact hbacks value hkb

/-- With the token of the exclusive `cell` in front of the frame, the other frame roots have
their addresses present outside `cell`: present by `live`, and other than `cell`, which the
roots own once. -/
theorem Holds.frame_presentOutside {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} (h : Holds state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∀ root ∈ frame, root.SupportIn (PresentOutside counted cell) := by
  have hperm : (tokensOf logical state ++ .heap cell :: frame).Perm
      (.heap cell :: (tokensOf logical state ++ frame)) := List.perm_middle
  obtain ⟨hroots, -, -⟩ := (h.covers.perm hperm).sole_owner hlookup hexclusive
  intro root hmem
  cases root with
  | heap address =>
      refine Value.supportIn_heap ⟨fun heq => ?_, h.live address
        (List.mem_append_right _ (List.mem_cons_of_mem _ hmem))⟩
      subst heq
      have := ownedAddressCount_pos_of_mem (List.mem_append_right (tokensOf logical state) hmem)
      omega
  | tagged n => exact Value.SupportIn.tagged _ n
  | scalar s => exact fun _ _ _ => rfl

/-- With the token of the exclusive `cell` in front of the frame, the variables with a token,
the scalars and the persistent ones read values with addresses present outside `cell`: a token
is present by `live` and a persistent value by `noCounted`, and none of them reads `cell`
(`Tracks.cell_reader`). -/
theorem Tracks.base_presentOutside {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    {cell : Address} {object : HeapObject}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∀ y var value, state.get? y = some var →
      (0 < var.kind.tokens ∨ var.kind = .scalar ∨ var.kind = .persistent) →
      logical.read y = some value → value.SupportIn (PresentOutside counted cell) := by
  intro y var value hget hkind hread
  have hmem := mem_of_get? hget
  cases value with
  | heap address =>
      refine Value.supportIn_heap ⟨fun heq => ?_, ?_⟩
      · subst heq
        obtain ⟨htokens, hscalar, hpersistent⟩ :=
          h.cell_reader hlookup hexclusive (y, var) hmem hread
        dsimp only at htokens hscalar hpersistent
        rcases hkind with hk | hk | hk
        · omega
        · exact hscalar hk
        · exact hpersistent hk
      · rcases hkind with hk | hk
        · exact h.live address (List.mem_append_left _ (mem_tokensOf hread hk hmem))
        · obtain ⟨object', hlookup', -⟩ := (h.values _ hmem _ hread).noCounted hk address rfl
          simp [hlookup']
  | tagged n => exact Value.SupportIn.tagged _ n
  | scalar s => exact fun _ _ _ => rfl

/-- **The alive variables at an exclusive cell read addresses present outside it.** With the
token of the exclusive `cell` in front of the frame (`Tracks`), `Backed` with the rest of the
frame, present children outside `cell` and no edge into `cell`, every alive variable reads a
value with addresses present outside `cell`: the premise `hread` of
`State.RenamedOn.reuseMoved_present` for the alive variables. -/
theorem Tracks.alive_presentOutside {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    {cell : Address} {object : HeapObject}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1) :
    ∀ y, state.alive y = true → ∀ value, logical.read y = some value →
      value.SupportIn (PresentOutside counted cell) := fun y halive =>
  hbacked.supportIn_presentOutside (.refl _) hchildren h.below hedges
    (h.toHolds.frame_presentOutside hlookup hexclusive)
    (fun object' hlookup' => by
      rw [hlookup] at hlookup'
      cases hlookup'
      rw [hexclusive]
      simp)
    (h.base_presentOutside hlookup hexclusive) (state.length + 1) y halive

/-- **The slow arm of a reuse at an exclusive cell, without present children of the cell.**
At a checker state that holds the token of the exclusive `cell` in front of the frame, is
`Backed` with the rest of the frame, and whose counted state has present children outside `cell`
and no edge into `cell`: when the checker accepts the allocation `decl` of a constructor from the
state without the facts about the cell and with `t` recorded as `owned 0` (the slow arm of
`reuseSwitch`), its arguments evaluate to `fields` in the counted state and hold objects, the
fields are present and other than `cell`. After the allocation at `counted.next` in both runs,
the counted state has present children outside `cell` and no edge into `cell`, the new checker
state `slow` is `Backed`, and, when `Tracks` holds there, every alive variable of `slow` reads a
value with addresses present outside `cell`. -/
theorem Tracks.reuse_slow_present {byteOrder : ByteOrder} {primitives : Runtime.Primitives}
    {ctx : Ctx} {state slow : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {cell : Address}
    {object : HeapObject} {t : FVarId} {var : Var} {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} {fields : List Runtime.Value}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hget : state.get? t = some var) (hvalue : decl.value = .ctor info args)
    (hslow : letValue ctx ((state.forgetCell t).set t { kind := .owned 0 }) decl = .ok slow)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ decl.fvarId.name)
    (hargs : EvalArgs (Runtime.model primitives) counted args.toList fields)
    (hobjects : ∀ x, Arg.fvar x ∈ args.toList →
      ∃ value, logical.read x = some value ∧ value.IsObject) :
    (∀ value ∈ fields, PresentValue counted value) ∧ Runtime.Value.heap cell ∉ fields ∧
      ChildrenPresentExcept
        ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) cell ∧
      ((counted.allocateConstructor info fields).1.write decl.fvarId
        (.heap counted.next)).heapOwnedCountExcept [cell] cell = 0 ∧
      Backed slow frame
        ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
        ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) ∧
      (Tracks byteOrder slow (.heap cell :: frame) cells
          ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
          ((counted.allocateConstructor info fields).1.write decl.fvarId
            (.heap counted.next)) →
        ∀ y, slow.alive y = true → ∀ value,
          ((logical.allocateConstructor info fields).1.write decl.fvarId
            (.heap counted.next)).read y = some value →
          value.SupportIn (PresentOutside
            ((counted.allocateConstructor info fields).1.write decl.fvarId
              (.heap counted.next)) cell)) := by
  -- The state of the slow arm before the allocation.
  have hget' : (state.forgetCell t).get? t = some (state.forgetCellVar t t var) := by
    rw [get?_forgetCell, hget]; rfl
  have hvar : ∀ value, logical.read t = some value →
      VarHolds byteOrder ((state.forgetCell t).map (·.1)) logical counted { kind := .owned 0 }
        value := by
    intro _ _
    refine ⟨fun hk => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
    · rcases hk with hk | hk <;> simp at hk
    · simp at h
    · simp at h
    · simp at h
  have htracks' : Tracks byteOrder ((state.forgetCell t).set t { kind := .owned 0 })
      (.heap cell :: frame) cells logical counted :=
    ⟨(h.forgetCell t).toHolds.set hget' (Nat.zero_le _), (h.forgetCell t).values.set hvar⟩
  have hbacked' : Backed ((state.forgetCell t).set t { kind := .owned 0 }) frame logical
      counted :=
    (hbacked.forgetCell t).set (h.forgetCell t).nodup hget' fun _ _ => trivial
  have hpresent := htracks'.alive_presentOutside hbacked' hchildren hedges hlookup hexclusive
  have halive := alive_of_letValue_args hslow (.inl ⟨info, hvalue⟩)
  -- The fields are present and other than `cell`.
  have halivePresent : AlivePresent ((state.forgetCell t).set t { kind := .owned 0 }) counted :=
    fun x hx address hread =>
      (hpresent x hx _ ((h.rel.read x).symm.trans hread)).kept_of_heap.2
  have hfields : ∀ value ∈ fields, PresentValue counted value :=
    halivePresent.evalArgs halive hargs fun x hx => by
      obtain ⟨value, hread, hobject⟩ := hobjects x hx
      exact ⟨value, (h.rel.read x).trans hread, hobject⟩
  have hnotCell : Runtime.Value.heap cell ∉ fields := fun hmem => by
    obtain ⟨x, hx, hread⟩ := hargs.heap_mem hmem
    exact (hpresent x (halive x hx) _ ((h.rel.read x).symm.trans hread)).kept_of_heap.1 rfl
  have hcell : cell < counted.next := h.below cell object hlookup
  obtain ⟨hchildren', hedges'⟩ := ChildrenPresentExcept.allocateConstructor_write hchildren
    hedges hcell hfields hnotCell info decl.fvarId (.heap counted.next)
  -- `Backed` after the allocation.
  have hfresh' : ∀ entry ∈ (state.forgetCell t).set t { kind := .owned 0 },
      entry.1.name ≠ decl.fvarId.name := fun entry hentry =>
    hfresh entry.1 (by
      rw [← keys_forgetCell state t, ← keys_set t { kind := .owned 0 } (state.forgetCell t)]
      exact List.mem_map_of_mem hentry)
  have hbackedSlow : Backed slow frame
      ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) :=
    hbacked'.letValue htracks'.nodup hslow hfresh' rfl
    ((Keeps.allocate h.below _).trans (.of_heap rfl rfl))
    (fun _ _ h => by rw [hvalue] at h; cases h) (fun _ _ _ h => by rw [hvalue] at h; cases h)
    (fun _ _ h => by rw [hvalue] at h; cases h)
  refine ⟨hfields, hnotCell, hchildren', hedges', hbackedSlow, fun htracksSlow => ?_⟩
  have hlookup' : ((counted.allocateConstructor info fields).1.write decl.fvarId
      (.heap counted.next)).heap cell = some object := by
    change (counted.allocateConstructor info fields).1.heap cell = some object
    simpa [State.allocateConstructor, State.allocate,
      Heap.insert_other _ _ _ _ (Nat.ne_of_lt hcell)] using hlookup
  exact htracksSlow.alive_presentOutside hbackedSlow hchildren' hedges' hlookup' hexclusive

/-- **The renaming of the move at an exclusive cell, from the checker.** With the token of the
exclusive `cell` in front of the frame (`Tracks`), `Backed` with the rest of the frame, present
children outside `cell` and no edge into `cell`, the last allocation at `next` above `cell`
moves to `cell` (`State.reuseMoved`) by a renaming on the addresses present outside `cell`, for
every set `live` of locals that are alive or read such addresses (unbound locals read nothing,
so they are in every such set). -/
theorem Tracks.renamedOn_reuseMoved {byteOrder : ByteOrder} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    {cell next : Address} {object : HeapObject} {live : FVarId → Prop}
    (h : Tracks byteOrder state (.heap cell :: frame) cells logical counted)
    (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedges : counted.heapOwnedCountExcept [cell] cell = 0)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hcell : cell < next) (hnext : logical.next = next + 1)
    (hlive : ∀ y value, live y → logical.read y = some value →
      state.alive y = true ∨ value.SupportIn (PresentOutside counted cell)) :
    State.RenamedOn (reuseRename cell next) (PresentOutside counted cell) live logical
      (logical.reuseMoved cell next) :=
  State.RenamedOn.reuseMoved_present hcell hnext h.rel h.below hchildren hedges
    fun y value hy hread => (hlive y value hy hread).elim
      (fun halive => h.alive_presentOutside hbacked hchildren hedges hlookup hexclusive y halive
        value hread) id

/-- The stores into a reuse cell act on the heap only: with other locals in place of the locals of
both states, they are stores into the cell. -/
theorem _root_.CertiLean.Runtime.CellStores.withLocals {cell : Address}
    {state final : Runtime.State} (hstores : CellStores cell state final)
    (locals : FVarId → Option Runtime.Value) :
    CellStores cell { state with locals } { final with locals } := by
  induction hstores with
  | nil => exact .nil _
  | setTag hfirst _ ih =>
      cases hfirst with
      | constructor hlookup hpayload => exact .setTag (.constructor hlookup hpayload) ih
  | objectSet hfirst _ ih =>
      cases hfirst with
      | constructor hlookup hpayload hindex hvalue =>
          exact .objectSet (.constructor hlookup hpayload hindex hvalue) ih

/-- `Tracks.reuse_slow_moved` with the stores into `cell` run from a state `atJump` with the heap
and the next address of `counted` (and any locals: `CellStores.withLocals`), and the fields of the
allocation the values of its arguments `args` in the counted state, where the logical state
evaluates `args` to the values `values` of the stored object (`EvalArgs.values_eq`, as `Holds`
relates the reads of both states). -/
theorem Tracks.reuse_slow_moved_of_args {byteOrder : ByteOrder}
    {primitives logicalPrimitives : Runtime.Primitives} {state0 state : Ownership.State}
    {frame : List Runtime.Value} {cell : Address} {logical counted atJump stored : Runtime.State}
    {old reused : HeapObject} {info : CtorInfo} {args : List (Arg .impure)}
    {fields values : List Runtime.Value} {x : FVarId} {dead : List Name}
    (h0 : Holds state0 (.heap cell :: frame) [cell] logical counted)
    (h : Tracks byteOrder state (.heap cell :: frame) [cell]
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write x (.heap counted.next)))
    (hstale : FactsOff state
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next)) cell)
    (hbelow : BelowNext dead logical) (hdead : x.name ∈ dead)
    (hlookup : counted.heap cell = some old)
    (hexclusive : old.header.references = .singleThreaded 1)
    (hheap : atJump.heap = counted.heap) (hnext : atJump.next = counted.next)
    (hstores : CellStores cell atJump stored) (hreused : stored.heap cell = some reused)
    (hfields : EvalArgs (Runtime.model primitives) counted args fields)
    (hvalues : EvalArgs (logicalModel logicalPrimitives) logical args values)
    (hmatch : HeapObject.initialConstructor info values =
      reused.withReferences (.singleThreaded 1))
    (hchildren : ∀ value ∈ fields, value.Below counted.next) :
    Tracks byteOrder state frame []
      (((logical.allocateConstructor info fields).1.write x (.heap counted.next)).reuseMoved
        cell counted.next)
      { stored with
        locals := (((logical.allocateConstructor info fields).1.write x
          (.heap counted.next)).reuseMoved cell counted.next).locals } := by
  have hcounted : ({ atJump with locals := counted.locals } : Runtime.State) = counted := by
    obtain ⟨_, _, _⟩ := atJump
    obtain ⟨_, _, _⟩ := counted
    simp only at hheap hnext
    subst hheap hnext
    rfl
  have hstores' : CellStores cell counted { stored with locals := counted.locals } :=
    hcounted ▸ hstores.withLocals counted.locals
  have hvalues' : EvalArgs (Runtime.model primitives) counted args values :=
    EvalArgs.of_read_eq (fun y => (h0.rel.read y).symm) (EvalArgs.ofLogical hvalues)
  obtain rfl : fields = values := EvalArgs.values_eq hfields hvalues'
  exact Tracks.reuse_slow_moved (stored := { stored with locals := counted.locals }) h0 h hstale
    hbelow hdead hlookup hexclusive hstores' hreused hmatch hchildren

/-- **The counted state after the stores agrees with the moved state outside the names `dead`.**
When the counted state `stored`, with `r` bound to `.heap cell`, is the logical state `stored'`,
with `r` bound to `.heap next`, renamed by `reuseRename cell next` outside `dead`
(`RelRenamedOutside`), and `stored'` is an `Allocation` from `before` outside `dead`, then
`stored` with the locals of `before` after an allocation and the write of a name in `dead`, moved
to `cell` (`State.reuseMoved`), agrees with `stored` outside `dead` once both bind `r` to
`.heap cell`: the two differ only in locals, and outside `dead` both read the renamed locals of
`before`. -/
theorem RelRenamedOutside.agreesOn_reuseMoved {dead : List Name} {cell next : Address}
    {before stored stored' : Runtime.State} {allocated : HeapObject} {r alloc : FVarId}
    {info : CtorInfo} {fields : List Runtime.Value} {value : Runtime.Value}
    (hrel : RelRenamedOutside (reuseRename cell next) dead (stored'.write r (.heap next))
      (stored.write r (.heap cell)))
    (halloc : Allocation dead before stored' allocated) (hdead : alloc.name ∈ dead) :
    State.AgreesOn (fun y => y.name ∉ dead)
      ({ stored with
          locals := (((before.allocateConstructor info fields).1.write alloc value).reuseMoved
            cell next).locals }.write r (.heap cell))
      (stored.write r (.heap cell)) := by
  refine ⟨rfl, rfl, fun y hy => ?_⟩
  by_cases hname : y.name = r.name
  · simp [Runtime.State.read, Runtime.State.write, hname]
  · have hlocals := hrel.locals y hy
    rw [State.read_write_of_name_ne _ _ _ _ hname, State.read_write_of_name_ne _ _ _ _ hname,
      halloc.read y hy] at hlocals
    rw [State.read_write_of_name_ne _ _ _ _ hname, State.read_write_of_name_ne _ _ _ _ hname,
      hlocals]
    have hya : y.name ≠ alloc.name := fun h => hy (h ▸ hdead)
    show (((before.allocateConstructor info fields).1.write alloc value).read y).map
      (Runtime.Value.rename (reuseRename cell next)) = _
    rw [State.read_write_of_name_ne _ _ _ _ hya, State.read_allocateConstructor]

/-- Lowering the count of a variable that holds tokens keeps no dead variable alive: every
variable alive with fuel `fuel` after the change is alive with `fuel` before. -/
theorem aliveWithFuel_of_set_lower {state : Ownership.State} {x : FVarId} {var var' : Var}
    (hget : state.get? x = some var)
    (hkind : (∃ n, var.kind = .owned (n + 1) ∧ var'.kind = .owned n) ∨
      ∃ backers n, var.kind = .borrowed backers (n + 1) ∧ var'.kind = .borrowed backers n) :
    ∀ {fuel : Nat} {y : FVarId}, aliveWithFuel (state.set x var') fuel y = true →
      aliveWithFuel state fuel y = true
  | 0, _, h => by simp [aliveWithFuel] at h
  | fuel + 1, y, h => by
      by_cases hxy : x = y
      · subst hxy
        simp only [aliveWithFuel, hget]
        rcases hkind with ⟨n, hk, -⟩ | ⟨backers, n, hk, -⟩
        · simp [hk]
        · simp [hk]
      · simp only [aliveWithFuel, get?_set_of_ne var' hxy] at h ⊢
        cases hy : state.get? y with
        | none => simp [hy] at h
        | some w =>
          simp only [hy] at h ⊢
          cases hw : w.kind with
          | borrowed backers n =>
              simp only [hw, Bool.or_eq_true, List.all_eq_true] at h ⊢
              exact h.imp id fun hall z hz => aliveWithFuel_of_set_lower hget hkind (hall z hz)
          | _ => rw [hw] at h <;> exact h

/-- `consume` keeps no dead variable alive. -/
theorem alive_of_consume {state state' : Ownership.State} {x y : FVarId}
    (h : consume state x = .ok state') (halive : state'.alive y = true) :
    state.alive y = true := by
  have hlength : state'.length = state.length := by
    simpa using congrArg List.length (keys_consume h)
  unfold Ownership.State.alive at halive ⊢
  rw [hlength] at halive
  cases hget : state.get? x with
  | none => simp [consume, lookup, hget, bind, Except.bind] at h
  | some var =>
      simp only [consume, lookup, hget, bind, Except.bind] at h
      split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact halive)
        | (cases h; exact aliveWithFuel_of_set_lower hget (.inl ⟨_, by assumption, rfl⟩) halive)
        | (cases h; exact aliveWithFuel_of_set_lower hget (.inr ⟨_, _, by assumption, rfl⟩) halive)

/-- `consumeArgs` keeps no dead variable alive. -/
theorem alive_of_consumeArgs {y : FVarId} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      consumeArgs state args = .ok state' → state'.alive y = true → state.alive y = true
  | [], _, _, h, halive => by cases h; exact halive
  | .fvar x :: args, state, state', h, halive => by
      simp only [consumeArgs, bind, Except.bind] at h
      split at h
      · cases h
      · next mid hmid => exact alive_of_consume hmid (alive_of_consumeArgs h halive)
  | .erased :: args, state, state', h, halive =>
      alive_of_consumeArgs (args := args) (state := state) (state' := state') h halive
  | .type _ _ :: args, state, state', h, halive =>
      alive_of_consumeArgs (args := args) (state := state) (state' := state') h halive

/-- **A checked jump keeps alive what the entry of its target needs alive.** For every program:
when the checker accepts `jmp target args` from `state` in check mode, every variable of `state`
in the domain of the join point `join` of `target` that is alive in the entry state of `join` is
alive in `state`. -/
theorem alive_of_checkCodeWithFuel_jump {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out} {join : Join} {x : FVarId}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (hx : x ∈ state.map (·.1)) (hdomain : join.domain.contains x = true)
    (halive : Ownership.State.alive join.entry x = true) : state.alive x = true := by
  obtain ⟨join', state', hjoin', htransfer, -, hvisible, -⟩ := checkCodeWithFuel_jump h hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  have hconsume := consumeArgs_of_transfer htransfer
  refine alive_of_consumeArgs hconsume ?_
  cases hdead : state'.alive x with
  | true => rfl
  | false =>
    exfalso
    rw [← keys_consumeArgs hconsume] at hx
    obtain ⟨⟨x', var⟩, hmem, hx'⟩ := List.mem_map.mp hx
    simp only at hx'
    subst hx'
    have hnorm : (x', { var with kind := .owned 0 }) ∈ ((Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1) := by
      refine List.mem_filter.mpr ⟨?_, hdomain⟩
      refine List.mem_map.mpr ⟨(x', var), hmem, ?_⟩
      simp [hdead]
    have hcheck := (List.all_eq_true.mp hvisible) _ hnorm
    cases hlookup : join.entry.lookup x' with
    | none => simp [hlookup] at hcheck
    | some entry =>
      simp only [hlookup, Bool.and_eq_true, Bool.or_eq_true] at hcheck
      have hagrees : (Kind.owned 0).agrees entry.kind = true :=
        hcheck.1.resolve_right fun hbox => by
          first
            | exact Bool.noConfusion hbox.1
            | exact absurd hbox.1 (by decide)
      have hkind : entry.kind = .owned 0 := by
        cases hk : entry.kind with
        | owned n =>
          rw [hk] at hagrees
          have hn : 0 = n := tokens_eq_of_agrees hagrees
          rw [← hn]
        | _ => rw [hk] at hagrees; exact Bool.noConfusion hagrees
      have hget : join.entry.get? x' = some entry := (get?_eq_lookup _ _).trans hlookup
      unfold Ownership.State.alive at halive
      simp [aliveWithFuel, hget, hkind] at halive

/-- A value present after allocating at `state.next` and writing a local, below `state.next`, is
present in every state with the heap of `state`. -/
theorem PresentValue.of_allocateConstructor {state state' : Runtime.State} {info : CtorInfo}
    {fields : List Runtime.Value} {x : FVarId} {written value : Runtime.Value}
    (h : PresentValue ((state.allocateConstructor info fields).1.write x written) value)
    (hbelow : value.Below state.next) (hheap : state'.heap = state.heap) :
    PresentValue state' value := by
  cases value with
  | tagged => trivial
  | scalar => exact h.elim
  | heap address =>
    have hne : address ≠ state.next := Nat.ne_of_lt (hbelow address rfl)
    have h' : (state.heap.insert state.next (HeapObject.initialConstructor info fields)
        address).isSome = true := h
    rw [Heap.insert_other _ _ _ _ hne] at h'
    show (state'.heap address).isSome = true
    rw [hheap]
    exact h'

/-- The stores into a reuse cell `cell` from a state whose objects other than `cell` have present
children end in a state with present children, when `cell` ends with the object of a constructor
allocation whose fields are present. -/
theorem ChildrenPresent.cellStores {state stored : Runtime.State} {cell : Address}
    {reused : HeapObject} {info : CtorInfo} {fields : List Runtime.Value}
    (hexcept : ChildrenPresentExcept state cell) (hstores : CellStores cell state stored)
    (hreused : stored.heap cell = some reused)
    (hmatch : HeapObject.initialConstructor info fields =
      reused.withReferences (.singleThreaded 1))
    (hfields : ∀ value ∈ fields, PresentValue state value) : ChildrenPresent stored := by
  obtain ⟨-, -, hother⟩ := hstores.frame
  have hheap : ∀ address, (state.heap address).isSome → (stored.heap address).isSome := by
    intro address h
    by_cases haddress : address = cell
    · simp [haddress, hreused]
    · rw [hother address haddress]
      exact h
  intro address object hlookup
  by_cases haddress : address = cell
  · rw [haddress, hreused] at hlookup
    obtain rfl := Option.some.inj hlookup
    have hsync : reused.payload.synchronousChildren? = some fields :=
      (congrArg (fun object => object.payload.synchronousChildren?) hmatch).symm
    exact ⟨fields, hsync, fun value hmem => PresentValue.mono hheap (hfields value hmem)⟩
  · rw [hother address haddress] at hlookup
    obtain ⟨children, hsync, hpresent⟩ := hexcept address object haddress hlookup
    exact ⟨children, hsync, fun value hmem => PresentValue.mono hheap (hpresent value hmem)⟩

/-- For every argument list: the values of arguments evaluated in the logical model are objects
when every free-variable argument reads an object (the erased argument is the tagged `0`). -/
theorem EvalArgs.allObjectValues_logical {logicalPrimitives : Runtime.Primitives}
    {state : Runtime.State} :
    ∀ {args : List (Arg .impure)} {values : List Value},
      EvalArgs (logicalModel logicalPrimitives) state args values →
      (∀ y, Arg.fvar y ∈ args → ∃ value, state.read y = some value ∧ value.IsObject) →
      allObjectValues values
  | _, _, .nil, _ => fun _ h => by cases h
  | _, _, .cons .erased rest, hobjects => by
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact trivial
    · exact EvalArgs.allObjectValues_logical rest
        (fun y hy => hobjects y (List.mem_cons_of_mem _ hy)) value hmem
  | _, _, .cons (.fvar (fvarId := y) h) rest, hobjects => by
    intro value hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · obtain ⟨value', hread, hobject⟩ := hobjects y (List.mem_cons_self ..)
      have heq : value = value' :=
        Option.some.inj ((h : state.read y = some value).symm.trans hread)
      exact heq ▸ hobject
    · exact EvalArgs.allObjectValues_logical rest
        (fun y hy => hobjects y (List.mem_cons_of_mem _ hy)) value hmem

end CertiLean.Source.Ownership.Invariant

namespace CertiLean

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant CertiLean.Runtime

/-- **The slow arm of a reuse switch at an exclusive cell, from the logical run.**
`Exec.reuseSwitch_slow_of_logical` with the token of the exclusive `cell` in front of the frame and
`cell` the only reuse cell, at a counted state whose children need be present only outside `cell`,
with no edge into `cell` and none into `counted.next` outside `cell` (as after the decrements of the
fast arm of the `isShared` switch: `Decrements.exclusiveArm_presentExcept`,
`Decrements.exclusiveArm_edges_next`). Both runs allocate the constructor with the same fields at
`counted.next` and bind the allocated variable to it; the arguments of the allocation evaluate to
the fields in the counted state, below `counted.next`; the checker accepts the jump to the target
from `slow`, `Tracks` holds there, the logical run continues with the jump, and every counted run of
the jump is one of the switch. Moreover `slow` is `Backed` after the allocation, the counted state
after it has present children outside `cell`, no edge into `cell` and the object of `cell`, and
every alive variable of `slow` reads a value with addresses present outside `cell`
(`Tracks.reuse_slow_present`); the allocated variable has an owned record with count 1 in `slow`
(`letValue_of_constructor`). When the origins of the tokens of `state` other than `t` do not read
`cell` in the logical state, no record of `slow` claims a fact about the object at `cell`
(`Tracks.factsOff_slow`). -/
theorem Exec.reuseSwitch_slow_present {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {ctx : Ctx}
    {state : Source.Ownership.State} {cases : Cases .impure} {out : Out} {t origin : FVarId}
    {size : Nat} {rsw : ReuseSwitch} {var : Var} {frame : List Value} {cell : Address}
    {object : HeapObject} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hcheck : reuseSwitch ctx state fuel cases = .ok out)
    (htoken : State.tokenOf? state cases.discr = some (t, origin, size))
    (hreuse : reuseSwitchOf? fuel t cases.alts.toList = some rsw)
    (htracks : Tracks byteOrder state (.heap cell :: frame) [cell] logical counted)
    (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresentExcept counted cell)
    (hedgesCell : counted.heapOwnedCountExcept [cell] cell = 0)
    (hedges : counted.heapOwnedCountExcept [cell] counted.next = 0)
    (hlookup : counted.heap cell = some object)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hget : state.get? t = some var)
    (hflag : logical.read cases.discr = some (.scalar (.uint8 1)))
    (hscalars : rsw.scalars = []) (hinfo : rsw.info.isRef = true)
    (htype : (refType rsw.alloc.type).isSome = true)
    (hfresh : ∀ x ∈ state.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hobjects : ∀ x, Arg.fvar x ∈ rsw.args → ∃ value, logical.read x = some value ∧
      value.IsObject)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (fields : List Value) (args : Array (Arg .impure)) (join : Join)
      (slow : Source.Ownership.State) (slowOut : Out),
      args.toList = [.fvar rsw.alloc.fvarId] ∧ ctx.joins.lookup rsw.target = some join ∧
      checkCodeWithFuel 1 ctx slow (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: state.map (·.1) ∧
      (∃ var, (rsw.alloc.fvarId, var) ∈ slow ∧ var.kind = .owned 1) ∧
      EvalArgs (Runtime.model primitives.withConcreteReferenceEffects) counted rsw.args fields ∧
      (∀ value ∈ fields, value.Below counted.next) ∧
      Tracks byteOrder slow (.heap cell :: frame) [cell]
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next))
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) (.jmp rsw.target args) logicalResult ∧
      (∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) (.jmp rsw.target args) result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted
          (.cases cases) result) ∧
      Backed slow frame
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next))
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) ∧
      ChildrenPresentExcept
        ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)) cell ∧
      ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap counted.next)).heapOwnedCountExcept [cell] cell = 0 ∧
      ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
        (.heap counted.next)).heap cell = some object ∧
      ((∀ x, PendingOrigin state t x → logical.read x ≠ some (.heap cell)) →
        FactsOff slow
          ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) cell) ∧
      ∀ y, slow.alive y = true → ∀ value,
        ((logical.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap counted.next)).read y = some value →
        value.SupportIn (PresentOutside
          ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap counted.next)) cell) := by
  have hcell : cell < counted.next := htracks.below cell object hlookup
  obtain ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, hslow, hcargs,
      htracks', hlnext, hback, -⟩ :=
    Exec.reuseSwitch_slow_of_logical (primitives := primitives) (joins := joins) hcheck htoken
      hreuse htracks hget hflag hscalars hinfo htype hfresh
      (fun hmem => Nat.ne_of_lt hcell (List.mem_singleton.mp hmem).symm) hedges hlogical
  obtain ⟨-, -, -, -, allocArgs, -, -, -, -, hvalue, hallocArgs, -⟩ :=
    reuseSwitchOf?_eq_some hreuse
  have hallocKind : ∃ var, (rsw.alloc.fvarId, var) ∈ slow ∧ var.kind = .owned 1 := by
    obtain ⟨middle, -, rfl⟩ := letValue_of_constructor hvalue hslow
    obtain ⟨definite, hdefinite⟩ := Option.isSome_iff_exists.mp htype
    exact ⟨_, List.mem_cons_self .., by simp [hinfo, freshVar, hdefinite]⟩
  have hcargsSwitch := hcargs
  rw [hallocArgs] at hcargs hobjects
  obtain ⟨hfieldsPresent, -, hchildren', hedges', hbacked', hpresent⟩ :=
    htracks.reuse_slow_present hbacked hchildren hedgesCell hlookup hexclusive hget hvalue hslow
      hfresh hcargs hobjects
  have hbelowFields : ∀ value ∈ fields, value.Below counted.next := by
    intro value hmem address haddress
    subst haddress
    have hsome := hfieldsPresent _ hmem
    simp only [PresentValue, Option.isSome_iff_exists] at hsome
    obtain ⟨object', hobject'⟩ := hsome
    exact htracks.below address object' hobject'
  have hlookup' : ((counted.allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
      (.heap counted.next)).heap cell = some object := by
    change (counted.allocateConstructor rsw.info fields).1.heap cell = some object
    simpa [State.allocateConstructor, State.allocate,
      Heap.insert_other _ _ _ _ (Nat.ne_of_lt hcell)] using hlookup
  exact ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, hallocKind, hcargsSwitch,
    hbelowFields,
    htracks', hlnext, hback, hbacked', hchildren', hedges', hlookup',
    fun hpending => htracks.factsOff_slow hlookup hexclusive hpending hvalue hslow hfresh
      (Nat.ne_of_lt hcell).symm fields,
    hpresent htracks'⟩

/-- **The slow arms at an exclusive cell, in the logical run.** With count 1 the counted run takes
the fast arm of the `isShared` switch `sw`, every logical run its slow arm and then the slow arm of
the reuse switch in the body `jp r := …; cases f` of the `resetjp` `decl`. At the logical entry
state of `decl` and at the counted state after the decrements of the released fields `dropped` with
the same locals `c t f` (`Tracks.resetEntry_fast`), the checker accepts the reuse switch, whose slow
arm allocates the constructor with some fields `fields` at `final.next` in both states
(`Exec.reuseSwitch_slow_present`). There `Tracks` holds with the token of `cell` in front of the
frame, `final` holds the object of `cell`, and the arguments of the allocation evaluate to `fields`,
below `final.next`. The checker accepts the jump `jmp r a` from a state `slow` with `Tracks` (the
token of `cell` in front of the frame) and `Backed` after the allocation, in which the allocated
variable has an owned record with count 1; the counted state there
has present children outside `cell`, no edge into `cell` and the object of `cell`; every alive
variable of `slow` reads a value with addresses present outside `cell`; when the origins of the
tokens of the entry state other than `t` do not read `cell` in the logical state, no record of
`slow` claims a fact about the object at `cell`; and the move of the allocation to `cell` renames
every set of locals that are alive or read such values (`Tracks.renamedOn_reuseMoved`). The premises
are those of `Tracks.resetEntry_fast` and those of `Exec.resetSwitch_shared_reuse` on the bodies,
`Backed` before the switch, and object reads of the arguments of the allocation at the logical entry
state. -/
theorem Exec.resetSwitch_mixed_slow_present {logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted final : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hcheck : checkCodeWithFuel (fuel + 3) ctx checked (.jp decl next) = .ok out)
    (hsearch : ctx.search = false) (hswitch : resetSwitchOf? (fuel + 2) decl next = some sw)
    (hentry : ctx.entries.lookup decl.fvarId = some entry)
    (htracks : Tracks byteOrder checked frame [] logical counted)
    (hbacked : Backed checked frame logical counted) (hchildren : ChildrenPresent counted)
    (hlogical : Exec (logicalModel logicalPrimitives) (logicalJoins.insert decl) logical next
      logicalResult)
    (hx : counted.read sw.origin = some (.heap cell)) (hlookup : counted.heap cell = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hexclusive : object.header.references = .singleThreaded 1)
    (hdropped : sw.released.map (fun p => objectFields[p.2]?) = dropped.map some)
    (hfields : objectFields.Perm (dropped ++ kept))
    (hdecrements : Decrements dropped counted final)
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
    (hallocFresh : ∀ x ∈ entry.map (·.1), x.name ≠ rsw.alloc.fvarId.name)
    (hobjects : ∀ x, Arg.fvar x ∈ rsw.args → ∃ value,
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read x = some value ∧ value.IsObject) :
    ∃ (rEntry : Source.Ownership.Entry) (fields : List Value)
      (args : Array (Arg .impure)) (join : Join) (slow : Source.Ownership.State) (slowOut : Out),
      ctx.entries.lookup rdecl.fvarId = some rEntry ∧
      args.toList = [.fvar rsw.alloc.fvarId] ∧
      ((rdecl.fvarId, (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join)) ::
        ctx.joins).lookup rsw.target = some join ∧
      checkCodeWithFuel 1 { ctx with joins := (rdecl.fvarId,
          ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :: ctx.joins } slow
        (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: entry.map (·.1) ∧
      (∃ var, (rsw.alloc.fvarId, var) ∈ slow ∧ var.kind = .owned 1) ∧
      Tracks byteOrder entry (.heap cell :: frame) [cell]
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1)))
        (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) ∧
      final.heap cell = some object ∧
      EvalArgs (Runtime.model logicalPrimitives.withConcreteReferenceEffects)
        (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) rsw.args fields ∧
      (∀ value ∈ fields, value.Below final.next) ∧
      Tracks byteOrder slow (.heap cell :: frame) [cell]
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)) ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        (.jmp rsw.target args) logicalResult ∧
      Backed slow frame
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next))
        (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)) ∧
      ChildrenPresentExcept
        (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)) cell ∧
      (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).heapOwnedCountExcept [cell] cell = 0 ∧
      (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).heap cell = some object ∧
      ((∀ x, PendingOrigin entry sw.token x →
          (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).read x ≠ some (.heap cell)) →
        FactsOff slow
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)) cell) ∧
      (∀ y, slow.alive y = true → ∀ value,
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap final.next)).read y = some value →
        value.SupportIn (PresentOutside
          (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)) cell)) ∧
      ∀ live : FVarId → Prop, (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)).read y = some value →
          slow.alive y = true ∨ value.SupportIn (PresentOutside
            (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
              (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
              (.heap final.next)) cell)) →
        State.RenamedOn (reuseRename cell final.next) (PresentOutside
            (((((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
              (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
              (.heap final.next)) cell) live
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next))
          ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap final.next)).reuseMoved cell final.next) := by
  obtain ⟨entry', hentry', -, hkinds, -, hreset⟩ :=
    checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  obtain ⟨entry', hentry', -, ⟨outBody, hcheckBody⟩, -⟩ := checkCodeWithFuel_jp_entry hsearch hcheck
  rw [hentry] at hentry'
  cases hentry'
  have hlogicalBody := Exec.resetSwitch_logical hswitch hlogical
  -- The checker accepts the reuse switch at the entry state, under the join point `r`.
  rw [hvalue] at hcheckBody hlogicalBody
  obtain ⟨rEntry, hrEntry, -, -, hnext⟩ := checkCodeWithFuel_jp_entry hsearch hcheckBody
  rw [resetSwitchOf?_cases] at hnext
  obtain ⟨-, hcases⟩ := hnext
  obtain ⟨var, hget, hkind⟩ := get?_flag_of_entryKinds hkinds
  rw [← hdiscr] at hget
  have hreuseCheck := checkCodeWithFuel_cases_flag hcases hget hkind
  -- The token `t` is bound in the entry state.
  obtain ⟨tokenVar, htokenGet⟩ : ∃ var, entry.get? sw.token = some var := by
    unfold ResetSwitch.entryKinds at hkinds
    simp only [Bool.and_eq_true] at hkinds
    have hkind := hkinds.1
    rw [← get?_eq_lookup] at hkind
    cases h : entry.get? sw.token with
    | none => simp [h] at hkind
    | some var => exact ⟨var, rfl⟩
  -- The counted heap after the decrements of the fast arm.
  obtain ⟨varOrigin, hgetOrigin, htokensOrigin⟩ := resetSwitch_origin_tokens hreset
  obtain ⟨others, -, hcovers, -⟩ := htracks.toHolds.coversExcept_token hgetOrigin htokensOrigin
    ((htracks.rel.read _).symm.trans hx)
  have hnil : counted.CellsOwnedBy [] others := fun _ h => by cases h
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  obtain ⟨-, -, hfinal, -, -⟩ := hcovers.exclusiveArm htracks.below hnil hlookup hexclusive hsync
    hfields (by simp) hdecrements
  obtain ⟨hchildrenFinal, hedgesCell⟩ := Decrements.exclusiveArm_presentExcept hcovers
    htracks.below hchildren hlookup hexclusive hsync hfields hdecrements
  have hedgesNext := Decrements.exclusiveArm_edges_next hcovers htracks.below hchildren hlookup
    hexclusive hsync hfields hdecrements
  -- `Tracks` and `Backed` at the entry state, at the counted heap of the fast arm.
  have htracksEntry := Tracks.resetEntry_fast (byteOrder := byteOrder) hcheck hsearch hswitch
    hentry htracks hchildren hx hlookup hpayload hexclusive hdropped hfields hdecrements hbound
    hnodup hfresh horigins
  have hbackedEntry : Backed entry frame
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1)))
      (((final.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) :=
    Backed.resetEntry hcheck hsearch hswitch hentry hbacked
      ((Keeps.retains hdecrements.retains).trans (Keeps.of_heap rfl rfl)) htracks.nodup hnodup
      hfresh
  obtain ⟨fields, args, join, slow, slowOut, hargs, hjoin, hjmp, hkeys, hallocKind, hcargs,
      hbelowFields, htracks', hlogical', -, hbacked', hchildren', hedges', hlookup', hfactsOff,
      hpresent⟩ :=
    Exec.reuseSwitch_slow_present (primitives := logicalPrimitives)
      (joins := (logicalJoins.insert decl).insert rdecl) hreuseCheck
      (by rw [hdiscr]; exact tokenOf?_of_entryKinds hkinds hunique) hreuse htracksEntry
      hbackedEntry hchildrenFinal hedgesCell hedgesNext hfinal hexclusive htokenGet
      (by rw [hdiscr]; simp [State.read_write]) hscalars hinfo htype hallocFresh hobjects
      ((Exec.joinPoint_iff _ _ _ _ _ _).1 hlogicalBody)
  have hcell : cell < final.next := htracksEntry.below cell object hfinal
  refine ⟨rEntry, fields, args, join, slow, slowOut, hrEntry, hargs, hjoin, hjmp, hkeys,
    hallocKind, htracksEntry, hfinal, hcargs, hbelowFields, htracks', hlogical', hbacked',
    hchildren', hedges', hlookup', hfactsOff, hpresent,
    fun live hlive => htracks'.renamedOn_reuseMoved hbacked' hchildren' hedges' hlookup'
      hexclusive hcell (congrArg (· + 1) htracksEntry.rel.next.symm) hlive⟩

/-- **`Tracks` at the moved state of a reuse at count 1.** `Exec.resetSwitch_mixed_reuse_logical`,
then `Exec.resetSwitch_mixed_slow_present` at the counted state with the heap and the next address
of the state `atJump` at the jump of the fast arm of the `isShared` switch and the locals of
`counted` (its `Decrements`), and `Tracks.reuse_slow_moved_of_args` with the stores of the counted
run into `cell` and the logical values of the arguments of the allocation. Besides the
continuations of both runs at the target of the reuse switch and the checker's acceptance of the
jump from the state `slow` after the allocation, `Tracks` holds between the logical state after
the allocation, moved to `cell`, and the counted state after the stores, with the frame without
the token of `cell` and no reuse cells, and the objects of the counted state after the stores have
present children: outside `cell` through the decrements (`Decrements.exclusiveArm_presentExcept`),
at `cell` the fields of the allocation, which are also the children of the object at `cell`. The
facts of `Exec.resetSwitch_mixed_slow_present` before the move come along: `Tracks` with the
token of `cell` in the frame, `Backed`, the present children outside `cell` and no edge into it
after the allocation, the object at `cell`, the bounds of the fields, the owned record with
count 1 of the allocated variable in `slow`, and the values with addresses present outside `cell`
that the alive variables of `slow` read; the fields are objects (the values of the arguments of
the allocation, `EvalArgs.allObjectValues_logical`); moreover `cell`, the children of the objects outside
`cell` and the roots of the frame lie below the next address of `atJump`, and the roots of the
frame have their addresses present outside `cell`. The premises are those
of both theorems (with the decrements of `Exec.resetSwitch_mixed_reuse_logical`) and `hpending`:
the origins of the tokens of the entry state other than `t` do not read `cell` in the logical
state (`Tracks.factsOff_slow`).
-/
theorem Exec.resetSwitch_mixed_moved_tracks {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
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
        (.scalar (.uint8 1))).read x ≠ some (.heap cell)) :
    ∃ (atJump stored stored' : Runtime.State) (allocated : HeapObject)
      (target : FunDecl .impure) (r : Param .impure) (rEntry : Source.Ownership.Entry)
      (fields : List Value) (args : Array (Arg .impure)) (join : Join)
      (slow : Source.Ownership.State) (slowOut : Out),
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      Allocation (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))) stored' allocated ∧
      ((joins.insert decl).insert rdecl) rsw.target = some target ∧
      target.params.toList = [r] ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (stored'.write r.fvarId (.heap logical.next)) target.value logicalResult ∧
      RelRenamedOutside (reuseRename cell logical.next)
        (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name :: sw.check.name ::
          sw.released.map (·.1.name))
        (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell)) ∧
      (∀ {result : ExecResult (Runtime.model primitives.withConcreteReferenceEffects)},
        Exec (Runtime.model primitives.withConcreteReferenceEffects)
          ((joins.insert decl).insert rdecl) (stored.write r.fvarId (.heap cell)) target.value
          result →
        Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert decl) counted
          next result) ∧
      ctx.entries.lookup rdecl.fvarId = some rEntry ∧
      args.toList = [.fvar rsw.alloc.fvarId] ∧
      ((rdecl.fvarId, (⟨rdecl.params.toList, entry.map (·.1), rEntry⟩ : Join)) ::
        ctx.joins).lookup rsw.target = some join ∧
      checkCodeWithFuel 1 { ctx with joins := (rdecl.fvarId,
          ⟨rdecl.params.toList, entry.map (·.1), rEntry⟩) :: ctx.joins } slow
        (.jmp rsw.target args) = .ok slowOut ∧
      slow.map (·.1) = rsw.alloc.fvarId :: entry.map (·.1) ∧
      Exec (logicalModel logicalPrimitives) ((logicalJoins.insert decl).insert rdecl)
        (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next))
        (.jmp rsw.target args) logicalResult ∧
      Tracks byteOrder slow frame []
        ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next)).reuseMoved cell atJump.next)
        { stored with
          locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
            .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
            fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
            atJump.next).locals } ∧
      (ChildrenPresent stored ∧
        (∀ object', stored.heap cell = some object' →
          object'.payload.synchronousChildren? = some fields) ∧
        Tracks byteOrder slow (.heap cell :: frame) [cell]
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next))
          (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)) ∧
        Backed slow frame
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next))
          (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)) ∧
        ChildrenPresentExcept
          (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)) cell ∧
        (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).heapOwnedCountExcept [cell]
          cell = 0 ∧
        (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).heap cell =
          some object ∧
        (∀ value ∈ fields, value.Below atJump.next) ∧
        allObjectValues fields ∧
        (∃ var, (rsw.alloc.fvarId, var) ∈ slow ∧ var.kind = .owned 1) ∧
        cell < atJump.next ∧
        (∀ address object', address ≠ cell → atJump.heap address = some object' →
          ∀ children, object'.payload.synchronousChildren? = some children →
            ∀ value ∈ children, value.Below atJump.next) ∧
        (∀ root ∈ frame, root.SupportIn (PresentOutside atJump cell) ∧
          root.Below atJump.next) ∧
        ∀ y, slow.alive y = true → ∀ value,
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write
            sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)).read y = some value →
          value.SupportIn (PresentOutside
            (((((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
            (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write
            rsw.alloc.fvarId (.heap atJump.next)) cell)) ∧
      ∀ live : FVarId → Prop, (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap atJump.next)).read y = some value →
          slow.alive y = true ∨
            value.SupportIn (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell)) →
        State.RenamedOn (reuseRename cell atJump.next)
          (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell) live
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap atJump.next))
          ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap atJump.next)).reuseMoved cell atJump.next) := by
  obtain ⟨atJump, stored, stored', allocated, target, r, hdecrements, hstores, halloc, htarget,
      hparams, hlogicalTarget, hrel, hrun, reused, values, hreused, hvalues, hmatch⟩ :=
    Exec.resetSwitch_mixed_reuse_logical (primitives := primitives) (joins := joins) hcheck
      hsearch hswitch hentry htracks hchildren hbelow hlogical hx hlookup hpayload hexclusive
      hdropped hfields hnodup hfresh horigins hvalue hdiscr hunique hreuse hother hscalarFree
      hreference hargs hobjects hjoins
  -- The arguments of the allocation read the same before the writes of the entry state.
  have hobjectsEntry : ∀ y, Arg.fvar y ∈ rsw.args → ∃ value,
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))).read y = some value ∧ value.IsObject := by
    intro y hy
    have hname := hargs y hy
    simp only [List.mem_cons, not_or] at hname
    rw [State.read_write_of_name_ne _ _ _ _ hname.2.1,
      State.read_write_of_name_ne _ _ _ _ hname.2.2.1,
      State.read_write_of_name_ne _ _ _ _ hname.2.2.2.1]
    exact hobjects y hy
  obtain ⟨rEntry, fields, args, join, slow, slowOut, hrEntry, hargs', hjoin, hjmp, hkeys,
      hallocKind, htracksEntry, hfinal, hcargs, hbelowFields, htracks', hlogical', hbackedSlow,
      hchildren', hedgesSlow, hcellSlow, hfactsOff, hpresentSlow, hrenamed⟩ :=
    Exec.resetSwitch_mixed_slow_present (final := { atJump with locals := counted.locals })
      hcheck hsearch hswitch hentry htracks hbacked hchildren hlogical hx hlookup hpayload
      hexclusive hdropped hfields hdecrements hbound hnodup hfresh horigins hvalue hdiscr hunique
      hreuse hscalars hinfo htype hallocFresh hobjectsEntry
  have hscalar : ∀ scalar : Scalar, (Value.scalar scalar).Below logical.next :=
    fun _ _ h => by cases h
  have hbelowEntry : BelowNext (rsw.alloc.fvarId.name :: sw.flag.name :: sw.token.name ::
      sw.check.name :: sw.released.map (·.1.name))
      (((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
        (.scalar (.uint8 1))) :=
    ((hbelow.write sw.check (hscalar _)).write sw.token (fun _ h => by cases h)).write sw.flag
      (hscalar _)
  have hmoved := Tracks.reuse_slow_moved_of_args
    (atJump := (atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
    htracksEntry.toHolds htracks' (hfactsOff hpending) hbelowEntry (List.mem_cons_self ..) hfinal
    hexclusive rfl rfl hstores hreused hcargs hvalues hmatch hbelowFields
  -- The objects after the stores have present children: those outside `cell` keep them through
  -- the decrements, and `cell` holds the fields of the allocation, present before it.
  obtain ⟨_, -, -, -, -, hreset⟩ := checkCodeWithFuel_resetJoin_entry hswitch hsearch hcheck
  obtain ⟨varOrigin, hgetOrigin, htokensOrigin⟩ := resetSwitch_origin_tokens hreset
  have hxl : logical.read sw.origin = some (.heap cell) := (htracks.rel.read _).symm.trans hx
  obtain ⟨others, -, hcovers, -⟩ :=
    htracks.toHolds.coversExcept_token hgetOrigin htokensOrigin hxl
  have hsync : object.payload.synchronousChildren? = some objectFields := by
    rw [hpayload]
    rfl
  obtain ⟨hexcept, -⟩ := Decrements.exclusiveArm_presentExcept hcovers htracks.below hchildren
    hlookup hexclusive hsync hfields hdecrements
  have hexcept' : ChildrenPresentExcept
      ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) cell := hexcept
  have hcellNext : cell < atJump.next := htracksEntry.below cell object hfinal
  obtain ⟨children, hsyncAlloc, hpresentAlloc⟩ := hchildren' atJump.next _
    (Nat.ne_of_lt hcellNext).symm (State.allocateConstructor_lookup
      (((({ atJump with locals := counted.locals } : Runtime.State).write sw.check
        (.scalar (.uint8 1))).write sw.token .erased).write sw.flag (.scalar (.uint8 1)))
      rsw.info fields)
  have hsyncFields : (HeapObject.initialConstructor rsw.info fields).payload.synchronousChildren? =
      some fields := rfl
  have hchildrenEq : children = fields := Option.some.inj (hsyncAlloc.symm.trans hsyncFields)
  have hfieldsPresent : ∀ value ∈ fields, PresentValue
      ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0))) value :=
    fun value hmem => PresentValue.of_allocateConstructor
      (hpresentAlloc value (by rw [hchildrenEq]; exact hmem)) (hbelowFields value hmem) rfl
  have hfv : fields = values := EvalArgs.values_eq hcargs
    (EvalArgs.of_read_eq (fun y => (htracksEntry.rel.read y).symm) (EvalArgs.ofLogical hvalues))
  -- The fields are the values of the arguments, which read objects.
  have hobjectFields : allObjectValues fields := by
    rw [hfv]
    exact EvalArgs.allObjectValues_logical hvalues hobjectsEntry
  rw [← hfv] at hmatch
  -- After the stores, the object at `cell` has the fields of the allocation as its children.
  have hcellChildren : ∀ object', stored.heap cell = some object' →
      object'.payload.synchronousChildren? = some fields := by
    intro object' h
    rw [hreused] at h
    cases h
    exact (congrArg (fun o : HeapObject => o.payload.synchronousChildren?) hmatch).symm
  have hpresentStored := ChildrenPresent.cellStores hexcept' hstores hreused hmatch
    hfieldsPresent
  -- The children of the objects outside `cell` at the jump and the roots of the frame are below
  -- its next address.
  have hchildrenBelow : ∀ address object', address ≠ cell → atJump.heap address = some object' →
      ∀ children, object'.payload.synchronousChildren? = some children →
        ∀ value ∈ children, value.Below atJump.next := by
    intro address object' hne hobject' children hsync' value hmem address' haddress
    subst haddress
    obtain ⟨children', hsync'', hpresent'⟩ := hexcept' address object' hne hobject'
    rw [hsync'] at hsync''
    cases hsync''
    have hsome := hpresent' _ hmem
    simp only [PresentValue, Option.isSome_iff_exists] at hsome
    obtain ⟨object'', hobject''⟩ := hsome
    exact htracksEntry.below address' object'' hobject''
  have hframeBelow : ∀ root ∈ frame, root.SupportIn (PresentOutside atJump cell) ∧
      root.Below atJump.next := by
    intro root hroot
    refine ⟨Holds.frame_presentOutside htracksEntry.toHolds hfinal hexclusive root hroot, ?_⟩
    intro address haddress
    subst haddress
    obtain ⟨object', hobject'⟩ := Option.isSome_iff_exists.mp
      (htracksEntry.live address (List.mem_append_right _ (List.mem_cons_of_mem _ hroot)))
    exact htracksEntry.below address object' hobject'
  exact ⟨atJump, stored, stored', allocated, target, r, rEntry, fields, args, join, slow, slowOut,
    hdecrements, hstores, halloc, htarget, hparams, hlogicalTarget, hrel, hrun, hrEntry, hargs',
    hjoin, hjmp, hkeys, hlogical', hmoved, ⟨hpresentStored, hcellChildren, htracks', hbackedSlow,
      hchildren', hedgesSlow, hcellSlow, hbelowFields, hobjectFields, hallocKind, hcellNext,
      hchildrenBelow, hframeBelow, hpresentSlow⟩,
    fun live hlive => hrenamed live hlive⟩

/-- **`Tracks` at the entry of the target of a `resetjp` reuse at count 1, after the move.** With
the premises of `Exec.resetSwitch_mixed_moved_tracks` and the target premises of
`Exec.resetSwitch_shared_target` (the jump of the slow arm goes to the join point `r` declared in
the body of the `resetjp`, whose parameters have reference types and names other than those of
the allocated variable and of the entry state, and whose entry records have their origins in the
domain of `r`): `r` has one parameter `param`, the checker accepts the body of `r` from its entry
state `rEntry`, and `Tracks` holds for `rEntry` at the moved logical state (`State.reuseMoved`
of the slow arm's allocation) and the counted state after the stores of the fast arm, with
`param` bound to `.heap cell` in both (`Tracks.jump_entry`: the moved state reads `.heap cell`
for the allocated variable). -/
theorem Exec.resetSwitch_mixed_moved_entry {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out}
    {entry rEntry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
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
      checkCodeWithFuel (fuel + 1) ctx rEntry rdecl.value = .ok rOut ∧
      Tracks byteOrder rEntry frame []
        (((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
          (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
          (.heap atJump.next)).reuseMoved cell atJump.next).write param.fvarId (.heap cell))
        ({ stored with
          locals := ((((((logical.write sw.check (.scalar (.uint8 1))).write sw.token
            .erased).write sw.flag (.scalar (.uint8 1))).allocateConstructor rsw.info
            fields).1.write rsw.alloc.fvarId (.heap atJump.next)).reuseMoved cell
            atJump.next).locals }.write param.fvarId (.heap cell)) := by
  obtain ⟨atJump, stored, _, _, target, r, rEntry', fields, args, join, slow, _, hdecrements,
      hstores, -, htarget', hparams, -, -, -, hrEntry', hargs', hjoin, hjmp, hkeys, -, hmoved,
      -, -⟩ :=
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
  exact ⟨atJump, stored, fields, r, rOut, hdecrements, hstores, hparams, hrcheck, htracksEntry⟩

/-- **The logical run of the target of a `resetjp` reuse at count 1, from the moved state.** With
the premises of `Exec.resetSwitch_mixed_moved_tracks`, the jump of the slow arm to the join point
`r` declared in the body of the `resetjp` and the renaming laws of the let primitives
(`Primitives.LetRenaming`): `r` has one parameter `param`, and for every set `live` of locals that
are alive at the slow arm or read addresses present outside `cell` after its allocation, when the
body of `r` reads only `param` and `live` and has no jump (`ReadsIn`), the logical run of the
body from the moved state with `param` bound to `.heap cell` reaches the renaming of the logical
result (`Exec.rename`, from the renaming `State.RenamedOn` of the move, extended by the binding of
`param`). -/
theorem Exec.resetSwitch_mixed_moved_run {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hlets : logicalPrimitives.LetRenaming)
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
    (htarget : rsw.target = rdecl.fvarId) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure)
      (slow : Source.Ownership.State),
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      rdecl.params.toList = [param] ∧
      ∀ live : FVarId → Prop, (∀ y value, live y →
          (((((logical.write sw.check (.scalar (.uint8 1))).write sw.token .erased).write sw.flag
            (.scalar (.uint8 1))).allocateConstructor rsw.info fields).1.write rsw.alloc.fvarId
            (.heap atJump.next)).read y = some value →
          slow.alive y = true ∨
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
            (fun y => y.name = param.fvarId.name ∨ live y) logicalResult movedResult := by
  obtain ⟨atJump, stored, _, _, target, r, _, fields, args, _, slow, _, hdecrements, hstores,
      -, htarget', hparams, -, -, -, -, hargs', -, -, -, hlogical', -, -, hrenamed⟩ :=
    Exec.resetSwitch_mixed_moved_tracks (primitives := primitives) (joins := joins) hcheck hsearch
      hswitch hentry htracks hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive
      hdropped hfields hbound hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo
      htype hother hscalarFree hreference hallocFresh hargs hobjects hjoins hpending
  have hins : ∀ env : JoinEnv, (env.insert rdecl) rdecl.fvarId = some rdecl := fun env => by
    simp [JoinEnv.insert]
  rw [htarget, hins] at htarget'
  obtain rfl := Option.some.inj htarget'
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
  refine ⟨atJump, stored, fields, r, slow, hdecrements, hstores, hparams,
    fun live hlive hreads => ?_⟩
  -- The allocated address is kept: present after the allocation and other than `cell`.
  have hcell : cell < atJump.next := by
    have hnext := Decrements.preserves_next hdecrements
    change atJump.next = counted.next at hnext
    rw [hnext]
    exact htracks.below cell object hlookup
  have hkeptNext : (Value.heap atJump.next).SupportIn
      (PresentOutside (atJump.allocateConstructor rsw.info fields).1 cell) :=
    Value.supportIn_heap ⟨Nat.ne_of_gt hcell, by rw [State.allocateConstructor_lookup]; rfl⟩
  have hst := (hrenamed live hlive).write_live r.fvarId hkeptNext
  obtain ⟨movedResult, hrun, hres⟩ :=
    Exec.rename (jumps := fun _ => False) hlets hlbody (fun _ _ h => h.elim) hreads hst
  refine ⟨movedResult, ?_, hres⟩
  simpa [Value.rename] using hrun

/-- **The counted run of a `resetjp` reuse at count 1, from the moved locals.** With the
premises of `Exec.resetSwitch_mixed_moved_tracks`, the jump of the slow arm to the join point `r`
declared in the body of the `resetjp` and let primitives that observe agreeing states
(`Primitives.LetObservation`): `r` has one parameter `param`, and when the body of `r` reads no
name of the switch and has no jump (`ReadsIn`), every counted run of the body from the state
after the stores into `cell` with the moved logical locals and `param` bound to `.heap cell`
gives a counted run of the `resetjp` from `counted`, to a result that agrees outside the names of
the switch: `RelRenamedOutside.agreesOn_reuseMoved` and `Exec.agreesOn_dead` move the run to the
state at the jump of the counted run, which reaches it (`Exec.resetSwitch_mixed_reuse_logical`).
-/
theorem Exec.resetSwitch_mixed_moved_counted {primitives logicalPrimitives : Runtime.Primitives}
    {byteOrder : ByteOrder} {joins logicalJoins : JoinEnv} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : ResetSwitch} {logical counted : Runtime.State}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    {frame kept dropped : List Value} {cell : Address} {object : HeapObject}
    {objectFields : List Value} {usizeFields : List UInt64} {scalarBytes : List UInt8}
    {ctx : Ctx} {checked : Source.Ownership.State} {out : Out} {entry : Source.Ownership.Entry}
    {rdecl : FunDecl .impure} {cases : Cases .impure} {rsw : ReuseSwitch}
    (hlets : primitives.LetObservation)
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
    (htarget : rsw.target = rdecl.fvarId) :
    ∃ (atJump stored : Runtime.State) (fields : List Value) (param : Param .impure),
      Decrements dropped counted { atJump with locals := counted.locals } ∧
      CellStores cell ((atJump.write sw.token (.heap cell)).write sw.flag (.scalar (.uint8 0)))
        stored ∧
      rdecl.params.toList = [param] ∧
      ∀ resultM : ExecResult (Runtime.model primitives.withConcreteReferenceEffects),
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
            sw.token.name :: sw.check.name :: sw.released.map (·.1.name)) resultM resultC := by
  obtain ⟨atJump, stored, stored', _, target, r, _, fields, _, _, _, _, hdecrements, hstores,
      halloc, htarget', hparams, -, hrel, hrun, -, -, -, -, -, -, -, -, -⟩ :=
    Exec.resetSwitch_mixed_moved_tracks (primitives := primitives)
      (logicalPrimitives := logicalPrimitives) (joins := joins) hcheck hsearch hswitch hentry
      htracks hbacked hchildren hbelow hlogical hx hlookup hpayload hexclusive hdropped hfields
      hbound hnodup hfresh horigins hvalue hdiscr hunique hreuse hscalars hinfo htype hother
      hscalarFree hreference hallocFresh hargs hobjects hjoins hpending
  have hins : ∀ env : JoinEnv, (env.insert rdecl) rdecl.fvarId = some rdecl := fun env => by
    simp [JoinEnv.insert]
  rw [htarget, hins] at htarget'
  obtain rfl := Option.some.inj htarget'
  refine ⟨atJump, stored, fields, r, hdecrements, hstores, hparams,
    fun resultM hreads hrunM => ?_⟩
  -- The logical run allocates at the next address of the counted state at the jump.
  have hnext : logical.next = atJump.next := by
    have h := Decrements.preserves_next hdecrements
    change atJump.next = counted.next at h
    rw [h]
    exact htracks.rel.next.symm
  have hagree := RelRenamedOutside.agreesOn_reuseMoved (fields := fields) (info := rsw.info)
    (value := .heap atJump.next) hrel halloc (List.mem_cons_self ..)
  rw [hnext] at hagree
  obtain ⟨resultC, hrunC, hres⟩ := Exec.agreesOn_dead (jumps := fun _ => False)
    hlets.withConcreteReferenceEffects
    (Primitives.withConcreteReferenceEffects_observation primitives) hrunM
    (fun _ _ hjump _ => False.elim hjump) hreads hagree
  exact ⟨resultC, hrun hrunC, hres⟩

end CertiLean
