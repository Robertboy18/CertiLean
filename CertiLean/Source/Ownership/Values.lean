/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Holds

/-!
# What the checker records about values

`Holds` (`Source/Ownership/Holds.lean`) accounts for the tokens of the checker's variables. This
module gives the rest of what the checker records about a variable (`Var` in
`Source/Ownership/Check.lean`) a meaning in the counted state, for the plain fragment (no calls,
join points, reset or reuse).

* `VarHolds byteOrder keys logical counted var value`: the record `var` of a variable with the
  value `value`, where `keys` are the variables in scope and `byteOrder` is the byte order of the
  scalar area:
  * a variable of kind `scalar` or `persistent` points to no counted object (`State.Persistent`:
    when it is a pointer, the object is present and has no count);
  * a variable bound by `oproj index origin` (`field? = some (origin, index)`) is the object field
    `index` of the cell that `origin` points to, while that cell is present (`FieldAt`);
  * a variable whose constructor `info` with fields is known (`ctor? = some info`) points to a
    cell with the layout of `info`: its tag, number of object fields, number of `USize` fields
    and size of the scalar area, while that cell is present (`CtorAt`);
  * a variable bound by `uproj` or `sproj` of the slot `slot` of `origin` (`slot? = some (origin,
    slot)`) is the scalar that the projection of the runtime model reads at that slot of the cell
    that `origin` points to, while that cell is present (`SlotAt`; `SlotAt.usizeProjection` and
    `SlotAt.scalarProjection` give the projections).
* `Values byteOrder state logical counted`: `VarHolds` for every variable of `state` that has a
  value.

The counted steps of `inc` and `dec` (with no known object count) only change counts and free
objects (`State.Retains`: `Increment.retains`, `ReferenceDecrement.retains`), which keeps
`Values` (`Values.retains`). Preservation, rule by rule, for every checker state and pair of
states: `Values.letScalar`, `Values.objectProjection` (an `oproj` of a reference type),
`Values.increment`, `Values.decrement`, `Values.cases`, `Values.constructor` (a constructor with
fields, bound at a reference type), `Values.box`, `Values.usizeProjection` (`uproj`),
`Values.scalarProjection` (`sproj`), and `Values.usizeSet` and `Values.scalarSet` (`uset` and
`sset` on any constructor cell, after which the checker forgets every slot,
`State.forgetSlots`); at `return x` the checker consumes `x` (`Values.consume`) and then keeps no
state.

Not proved here: `oproj` at a type that is not a reference (the checker gives the variable the kind
`scalar` from the type alone), a constructor with fields bound at a type that is not a reference,
known scalars (`known?`), calls, join points and jumps beyond the site (below), reset and
reuse. `Values.cases` takes as a premise that the value of the scrutinee
has the representation of the alternative that runs (`AltValue`); deriving it needs the
representation of the source type.

`Values` gives the premises on the object fields of `Holds.check_constructor`: the values of the
arguments of `let x := ctor info args` (`EvalArgs` of the runtime model) own each counted object as
often as the tokens that `consumeArgs` takes (`fields_of_consumeArgs`: an argument without a token
has kind `scalar` or `persistent`, so its value is persistent), which gives
`Holds.constructor_of_values` and `Holds.check_constructor_of_values`. `Tracks` is `Holds` with
`Values`, the companion invariant; `Tracks.check_constructor` is the rule for a constructor with
fields bound at a reference type.

`dec x` of a variable of kind `persistent`, with any flags and known object count, is
`Tracks.check_decrement_persistent`: `Values` gives that the value of `x` is persistent, so the
counted decrement keeps the state (`ReferenceDecrement.eq_of_persistent`, through
`SynchronousRelease.eq_of_uncounted`), and the checker keeps its state as well.

At the site of a jump, `transfer` (`Values.transfer`) and `normalize` (`Values.normalize`, through
`Values.map` and `VarHolds.owned`) keep `Values`; `Tracks.jumpSite` is `Holds.jumpSite` with
them.
`call` keeps `Values` (`Values.consumeArgs`); `Tracks.call` is `Holds.call` with it.

At a jump in check mode, the checker checks each variable of the site in the domain of the join
point against its record in the entry state of the witness: a record that it `agrees` with holds
as many tokens (`tokens_eq_of_agrees`), and otherwise the variable is a `box(cidx)` of kind
`scalar` (`tokens_of_entryCheck`). `Tracks.check_jump` gives `Holds` for these variables with
their records in the entry state (`withEntry`, `Holds.withEntry`): the tokens of an entry
`owned n` for a variable of kind `scalar` are copies of its value, which `Values` gives is
persistent (`tokensOf_withEntry_perm`). The tokens that `transfer` moves at a jump are, up to
persistent values, the tokens `boundTokens` of the parameters (`boundTokens_perm`,
`Holds.boundTokens`), when the entry kind of each parameter is `owned 1` or holds no tokens and
is not `owned`, and the value of each argument that `transfer` moves and that takes no token is
persistent, which `Tracks` gives (`Tracks.persistent_of_transfer`, through
`Values.persistent_of_consumeArgs`). The entry kinds that the checker accepts for the parameters
of a join point other than a `resetjp` (`paramEntryKind`) are such records (`entryParams_kind`).
`Tracks.check_jump_params` combines these with `Tracks.check_jump` and the arity of the jump, and
`Tracks.check_jump_bindParams` adds the binding of the parameters (`Holds.bindParams`): `Holds`
for the parameters with their entry kinds and the variables of the site in the domain.

Persistent values added to the frame keep `Holds` (`Holds.append_persistent`, through
`ownedAddressCount_eq_zero_of_persistent`); `Values` gives that the value of a variable of kind
`scalar` or `persistent` is persistent (`VarHolds.noCounted`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- `state'` arises from `state` by changing counts and freeing objects: the same local variables
and `next`; every object of `state'` is the object of `state` at the same address with possibly
other references; and every object of `state` without a count (`RefCount.uncounted`) is still
there, unchanged. -/
structure State.Retains (state state' : State) : Prop where
  locals : state'.locals = state.locals
  next : state'.next = state.next
  objects : ∀ address object', state'.heap address = some object' →
    ∃ object references, state.heap address = some object ∧
      object' = object.withReferences references
  uncounted : ∀ address object, state.heap address = some object →
    object.header.references = .uncounted → state'.heap address = some object

/-- Every state retains its objects. -/
theorem State.Retains.refl (state : State) : state.Retains state :=
  ⟨rfl, rfl, fun _ object' h =>
    ⟨object', object'.header.references, h, (HeapObject.withReferences_eq_self _).symm⟩,
    fun _ _ h _ => h⟩

/-- `State.Retains` is transitive. -/
theorem State.Retains.trans {state state' state'' : State} (h : state.Retains state')
    (h' : state'.Retains state'') : state.Retains state'' := by
  refine ⟨h'.locals.trans h.locals, h'.next.trans h.next, fun address object'' hlookup => ?_,
    fun address object hlookup hrefs =>
      h'.uncounted address object (h.uncounted address object hlookup hrefs) hrefs⟩
  obtain ⟨object', references', hlookup', rfl⟩ := h'.objects address object'' hlookup
  obtain ⟨object, references, hfirst, rfl⟩ := h.objects address object' hlookup'
  exact ⟨object, references', hfirst, rfl⟩

/-- Replacing the object at `address` by itself with the references `references`, where an object
without a count keeps having none, retains the objects. -/
theorem State.retains_replaceObject {state : State} {address : Address} {object : HeapObject}
    {references : RefCount} (hlookup : state.heap address = some object)
    (huncounted : object.header.references = .uncounted → references = .uncounted) :
    state.Retains (state.replaceObject address (object.withReferences references)) := by
  refine ⟨rfl, rfl, fun candidate object' hcandidate => ?_,
    fun candidate object'' hcandidate hrefs => ?_⟩
  · by_cases hc : candidate = address
    · subst hc
      simp only [State.replaceObject, Heap.insert_self] at hcandidate
      exact ⟨object, references, hlookup, (Option.some.inj hcandidate).symm⟩
    · simp only [State.replaceObject, Heap.insert_other _ _ _ _ hc] at hcandidate
      exact ⟨object', object'.header.references, hcandidate,
        (HeapObject.withReferences_eq_self _).symm⟩
  · by_cases hc : candidate = address
    · subst hc
      obtain rfl : object = object'' := Option.some.inj (hlookup.symm.trans hcandidate)
      simp only [State.replaceObject, Heap.insert_self, huncounted hrefs]
      rw [← hrefs, HeapObject.withReferences_eq_self]
    · simp only [State.replaceObject, Heap.insert_other _ _ _ _ hc]
      exact hcandidate

/-- Erasing a present object that has a count retains the objects. -/
theorem State.retains_eraseObject {state : State} {address : Address} {object : HeapObject}
    (hlookup : state.heap address = some object)
    (hcounted : object.header.references ≠ .uncounted) :
    state.Retains (state.eraseObject address) := by
  refine ⟨rfl, rfl, fun candidate object' hcandidate => ?_,
    fun candidate object' hcandidate hrefs => ?_⟩
  · by_cases hc : candidate = address
    · subst hc
      simp [State.eraseObject] at hcandidate
    · simp only [State.eraseObject, Heap.erase_other _ _ _ hc] at hcandidate
      exact ⟨object', object'.header.references, hcandidate,
        (HeapObject.withReferences_eq_self _).symm⟩
  · by_cases hc : candidate = address
    · subst hc
      obtain rfl : object = object' := Option.some.inj (hlookup.symm.trans hcandidate)
      exact absurd hrefs hcounted
    · simp only [State.eraseObject, Heap.erase_other _ _ _ hc]
      exact hcandidate

/-- A counted increment that is not persistent retains the objects. -/
theorem Increment.retains {value : Value} {count : Nat} {check : Bool} {state state' : State}
    (h : Increment value count check false state state') : state.Retains state' := by
  cases h with
  | taggedChecked => exact .refl _
  | heap hlookup =>
      exact State.retains_replaceObject hlookup fun hrefs => by simp [hrefs, RefCount.increment]

/-- One step of a synchronous release retains the objects. -/
theorem SynchronousReleaseStep.retains {worklist worklist' : List Value} {state state' : State}
    (h : SynchronousReleaseStep worklist state worklist' state') : state.Retains state' := by
  cases h with
  | tagged => exact .refl _
  | uncounted => exact .refl _
  | nonfinal hlookup hdecrement =>
      refine State.retains_replaceObject hlookup fun hrefs => ?_
      rw [hrefs] at hdecrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at hdecrement
      exact hdecrement.symm
  | final hlookup hfinal =>
      exact State.retains_eraseObject hlookup fun hrefs => by
        rw [hrefs] at hfinal
        cases hfinal

/-- A synchronous release retains the objects. -/
theorem SynchronousRelease.retains {worklist worklist' : List Value} {state state' : State}
    (h : SynchronousRelease worklist state worklist' state') : state.Retains state' := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact hstep.retains.trans ih

/-- A counted decrement that is not persistent and has no known object count retains the
objects. -/
theorem ReferenceDecrement.retains {value : Value} {count : Nat} {check : Bool}
    {state state' : State} (h : ReferenceDecrement value count check false none state state') :
    state.Retains state' := by
  cases h with
  | taggedChecked => exact .refl _
  | genericHeap _ hrelease => exact hrelease.retains

/-- Allocating a constructor cell keeps the objects below `next`. -/
theorem State.allocateConstructor_heap_of_lt (state : State) (info : CtorInfo)
    (fields : List Value) {address : Address} (h : address < state.next) :
    (state.allocateConstructor info fields).1.heap address = state.heap address := by
  simp [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ (Nat.ne_of_lt h)]

/-- A persistent value (`State.Persistent`) owns no object that has a count. -/
theorem State.Persistent.ownedAddressCount_eq_zero {counted : State}
    {value : Value} (h : counted.Persistent value) {address : Address}
    {object : HeapObject} {references : Nat} (hlookup : counted.heap address = some object)
    (hreferences : object.header.references.count? = some references) :
    value.ownedAddressCount address = 0 := by
  cases value with
  | heap candidate =>
      simp only [Value.ownedAddressCount]
      split
      · next hcandidate =>
          subst hcandidate
          obtain ⟨found, hfound, huncounted⟩ := h candidate rfl
          rw [hlookup] at hfound
          cases hfound
          rw [huncounted] at hreferences
          cases hreferences
      · rfl
  | tagged _ => rfl
  | scalar _ => rfl

/-- Persistent values (`State.Persistent`) own no object that has a count. -/
theorem ownedAddressCount_eq_zero_of_persistent {counted : State} {address : Address}
    {object : HeapObject} {references : Nat} (hlookup : counted.heap address = some object)
    (hreferences : object.header.references.count? = some references) :
    ∀ {values : List Value}, (∀ value ∈ values, counted.Persistent value) →
      ownedAddressCount address values = 0
  | [], _ => rfl
  | value :: rest, hvalues => by
      rw [ownedAddressCount_cons,
        (hvalues value List.mem_cons_self).ownedAddressCount_eq_zero hlookup hreferences,
        ownedAddressCount_eq_zero_of_persistent hlookup hreferences
          fun other hother => hvalues other (List.mem_cons_of_mem _ hother)]

/-- A synchronous release of one pointer to an object without a count
(`RefCount.uncounted`) keeps the state. -/
theorem SynchronousRelease.eq_of_uncounted {address : Address} {object : HeapObject}
    {state final : State} (hlookup : state.heap address = some object)
    (hreferences : object.header.references = .uncounted)
    (h : SynchronousRelease [.heap address] state [] final) : final = state := by
  have hnil : ∀ {state final : State}, SynchronousRelease [] state [] final → final = state := by
    intro state final h
    cases h with
    | refl => rfl
    | tail hstep _ => cases hstep
  cases h with
  | tail hstep hrest =>
      cases hstep with
      | uncounted => exact hnil hrest
      | nonfinal hfound hdecrement =>
          rw [hlookup] at hfound
          cases hfound
          rw [hreferences] at hdecrement
          simp only [RefCount.decrementNonfinal, Option.some.injEq] at hdecrement
          subst hdecrement
          rw [hnil hrest, ← hreferences, HeapObject.withReferences_eq_self]
          cases state with
          | mk locals heap next =>
              simp only [State.replaceObject, State.mk.injEq, true_and, and_true]
              funext candidate
              by_cases hsame : candidate = address
              · subst hsame
                simp only [Heap.insert, ↓reduceIte]
                exact hlookup.symm
              · simp [Heap.insert, hsame]
      | final hfound hfinal =>
          rw [hlookup] at hfound
          cases hfound
          rw [hreferences] at hfinal
          cases hfinal

/-- A counted decrement of a persistent value (`State.Persistent`) keeps the state, with every
flag and known object count. -/
theorem ReferenceDecrement.eq_of_persistent {value : Value} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {state state' : State}
    (hpersistent : state.Persistent value)
    (h : ReferenceDecrement value count check persistent objects state state') :
    state' = state := by
  cases h with
  | persistent => rfl
  | taggedChecked => rfl
  | genericHeap _ hrelease =>
      obtain ⟨object, hlookup, huncounted⟩ := hpersistent _ rfl
      exact hrelease.eq_of_uncounted hlookup huncounted
  | knownShared _ _ _ hrelease =>
      obtain ⟨object, hlookup, huncounted⟩ := hpersistent _ rfl
      exact hrelease.eq_of_uncounted hlookup huncounted
  | knownExclusive _ hfound _ hsingle =>
      obtain ⟨object, hlookup, huncounted⟩ := hpersistent _ rfl
      rw [hlookup] at hfound
      cases hfound
      rw [huncounted] at hsingle
      cases hsingle

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-! ## The meaning of a record -/

/-- `value` is the object field `index` of the cell at `address`: `address` lies below `next`,
and the object there, while present, is a constructor cell whose object field `index` is
`value`. -/
def FieldAt (counted : Runtime.State) (address : Address) (index : Nat)
    (value : Runtime.Value) : Prop :=
  address < counted.next ∧ ∀ object, counted.heap address = some object →
    ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        objectFields[index]? = some value

/-- `value` points to a cell with the layout of the constructor `info`: the address lies below
`next`, and the object there, while present, has the tag `info.cidx` and is a constructor cell
with `info.size` object fields, `info.usize` `USize` fields and `info.ssize` bytes of scalar
area, the layout that `State.allocateConstructor` gives. -/
def CtorAt (counted : Runtime.State) (info : CtorInfo) (value : Runtime.Value) : Prop :=
  ∃ address, value = .heap address ∧ address < counted.next ∧
    ∀ object, counted.heap address = some object → object.header.tag = info.cidx ∧
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes ∧
          objectFields.length = info.size ∧ usizeFields.length = info.usize ∧
            scalarBytes.length = info.ssize

/-- The scalar `value` in the slot `slot` of the constructor cell `object`, as the projections of
the runtime model read it: for `usize i`, `i` is at least the number of object fields and
`value` is the `USize` field `i` counted from the first object field (`USizeProjection`); for
`scalar i offset type`, `i` is the number of object and `USize` fields and `value` is a scalar
of the type `type` whose bytes in the byte order `byteOrder` lie at `offset` in the scalar area
(`ScalarProjection`). -/
def SlotValue (byteOrder : ByteOrder) (object : HeapObject) : Slot → Runtime.Value → Prop
  | .usize i, value => ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        objectFields.length ≤ i ∧ ∃ word, usizeFields[i - objectFields.length]? = some word ∧
          value = .scalar (.usize word)
  | .scalar i offset type, value => ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes ∧
        i = objectFields.length + usizeFields.length ∧ ∃ scalar bytes, value = .scalar scalar ∧
          scalar.MatchesType (.const type []) ∧ scalar.storedBytes? byteOrder = some bytes ∧
            offset + bytes.length ≤ scalarBytes.length ∧
              (scalarBytes.drop offset).take bytes.length = bytes

/-- `value` is the scalar in the slot `slot` of the cell at `address`: `address` lies below
`next`, and the object there, while present, holds `value` in that slot (`SlotValue`). -/
def SlotAt (byteOrder : ByteOrder) (counted : Runtime.State) (address : Address) (slot : Slot)
    (value : Runtime.Value) : Prop :=
  address < counted.next ∧ ∀ object, counted.heap address = some object →
    SlotValue byteOrder object slot value

/-- The runtime meaning of the checker's record `var` of a variable with the value `value`, where
`keys` are the variables in scope and `byteOrder` is the byte order of the scalar area: kind
`scalar` or `persistent` points to no counted object; a variable bound by `oproj index origin` is
the object field `index` of the cell that `origin` (in scope) points to; a known constructor with
fields gives the layout of the cell; a variable bound by the projection of the slot `slot` of
`origin` (in scope) is the scalar in that slot of the cell that `origin` points to. -/
structure VarHolds (byteOrder : ByteOrder) (keys : List FVarId) (logical counted : Runtime.State)
    (var : Var) (value : Runtime.Value) : Prop where
  noCounted : var.kind = .scalar ∨ var.kind = .persistent → counted.Persistent value
  field : ∀ origin index, var.field? = some (origin, index) → origin ∈ keys ∧
    ∃ address, logical.read origin = some (.heap address) ∧ FieldAt counted address index value
  ctor : ∀ info, var.ctor? = some info → info.isRef = true → CtorAt counted info value
  slot : ∀ origin slot, var.slot? = some (origin, slot) → origin ∈ keys ∧
    ∃ address, logical.read origin = some (.heap address) ∧
      SlotAt byteOrder counted address slot value

/-- `Values byteOrder state logical counted`: `VarHolds` for every variable of `state` and its
value in `logical`, with the variables of `state` in scope. -/
def Values (byteOrder : ByteOrder) (state : Ownership.State) (logical counted : Runtime.State) :
    Prop :=
  ∀ entry ∈ state, ∀ value, logical.read entry.1 = some value →
    VarHolds byteOrder (state.map (·.1)) logical counted entry.2 value

/-- The value of the scrutinee of `cases` when the alternative `alt` runs, as `refineAlt`
assumes: for a constructor with fields, a pointer to a cell of that constructor (`CtorAt`); for
a constructor without fields, no heap reference (a tagged `box(cidx)`, or a scalar such as the
`u8` of a `Bool`). -/
def AltValue (counted : Runtime.State) : Alt .impure → Runtime.Value → Prop
  | .ctorAlt info _ _, value =>
      if info.isRef then CtorAt counted info value else ∀ address, value ≠ .heap address
  | .default _, _ => True
  | .alt _ _ _ h, _ => nomatch h

/-- The slot `usize i` of a present cell holds the value that `USizeProjection` reads. -/
theorem SlotAt.usizeProjection {byteOrder : ByteOrder} {counted : Runtime.State}
    {address : Address} {i : Nat} {value : Runtime.Value}
    (h : SlotAt byteOrder counted address (.usize i) value) {object : HeapObject}
    (hlookup : counted.heap address = some object) :
    USizeProjection i (.heap address) counted counted value := by
  obtain ⟨objectFields, usizeFields, scalarBytes, hpayload, hindex, word, hword, rfl⟩ :=
    h.2 object hlookup
  exact .constructor hlookup hpayload hindex hword

/-- The slot `scalar i offset type` of a present cell holds the value that `ScalarProjection`
reads at the type `type`. -/
theorem SlotAt.scalarProjection {byteOrder : ByteOrder} {counted : Runtime.State}
    {address : Address} {i offset : Nat} {type : Name} {value : Runtime.Value}
    (h : SlotAt byteOrder counted address (.scalar i offset type) value) {object : HeapObject}
    (hlookup : counted.heap address = some object) :
    ScalarProjection byteOrder i offset (.const type []) (.heap address) counted counted value := by
  obtain ⟨objectFields, usizeFields, scalarBytes, hpayload, hindex, scalar, bytes, rfl, htype,
    hbytes, hbound, hslice⟩ := h.2 object hlookup
  exact .constructor hlookup hpayload hindex htype hbytes hbound hslice

variable {byteOrder : ByteOrder}

/-! ## Moving a record -/

/-- `get?` finds an entry of the state. -/
theorem mem_of_get? {state : Ownership.State} {x : FVarId} {var : Var}
    (h : state.get? x = some var) : (x, var) ∈ state := by
  unfold Ownership.State.get? at h
  cases hfind : state.find? (·.1 == x) with
  | none =>
      rw [hfind] at h
      cases h
  | some entry =>
      rw [hfind] at h
      have hvar : entry.2 = var := Option.some.inj h
      have hp := List.find?_some hfind
      have hx : entry.1 = x := (fvarId_beq_iff _ _).mp hp
      have hentry : entry = (x, var) := Prod.ext hx hvar
      exact hentry ▸ List.mem_of_find?_eq_some hfind

/-- `VarHolds` depends on the record only through the kind, `field?`, `ctor?` and `slot?`. -/
theorem VarHolds.congr {keys : List FVarId} {logical counted : Runtime.State} {var var' : Var}
    {value : Runtime.Value} (h : VarHolds byteOrder keys logical counted var value)
    (hkind : var'.kind = var.kind) (hfield : var'.field? = var.field?)
    (hctor : var'.ctor? = var.ctor?) (hslot : var'.slot? = var.slot?) :
    VarHolds byteOrder keys logical counted var' value :=
  ⟨fun hk => h.noCounted (hkind ▸ hk), fun origin index hf => h.field origin index (hfield ▸ hf),
    fun info hc => h.ctor info (hctor ▸ hc), fun origin slot hs => h.slot origin slot (hslot ▸ hs)⟩

/-- `VarHolds` passes to more variables in scope, a logical state with the same values for the
variables in scope, and a counted state with the same objects below the old `next` and a `next`
as large. -/
theorem VarHolds.mono {keys keys' : List FVarId} {logical logical' counted counted' : Runtime.State}
    {var : Var} {value : Runtime.Value} (h : VarHolds byteOrder keys logical counted var value)
    (hkeys : ∀ y ∈ keys, y ∈ keys') (hread : ∀ y ∈ keys, logical'.read y = logical.read y)
    (hbelow : counted.HeapBelowNext)
    (hheap : ∀ address, address < counted.next → counted'.heap address = counted.heap address)
    (hnext : counted.next ≤ counted'.next) :
    VarHolds byteOrder keys' logical' counted' var value := by
  refine ⟨fun hkind address hvalue => ?_, fun origin index hfield => ?_,
    fun info hctor hisRef => ?_, fun origin slot hslot => ?_⟩
  · obtain ⟨object, hlookup, hrefs⟩ := h.noCounted hkind address hvalue
    exact ⟨object, (hheap address (hbelow address object hlookup)).trans hlookup, hrefs⟩
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.field origin index hfield
    refine ⟨hkeys origin hkey, address, (hread origin hkey).trans horigin,
      Nat.lt_of_lt_of_le hlt hnext, fun object hlookup => ?_⟩
    rw [hheap address hlt] at hlookup
    exact hobject object hlookup
  · obtain ⟨address, hvalue, hlt, hobject⟩ := h.ctor info hctor hisRef
    refine ⟨address, hvalue, Nat.lt_of_lt_of_le hlt hnext, fun object hlookup => ?_⟩
    rw [hheap address hlt] at hlookup
    exact hobject object hlookup
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.slot origin slot hslot
    refine ⟨hkeys origin hkey, address, (hread origin hkey).trans horigin,
      Nat.lt_of_lt_of_le hlt hnext, fun object hlookup => ?_⟩
    rw [hheap address hlt] at hlookup
    exact hobject object hlookup

/-- `VarHolds` passes to a counted state that retains the objects. -/
theorem VarHolds.retains {keys : List FVarId} {logical counted counted' : Runtime.State}
    {var : Var} {value : Runtime.Value} (h : VarHolds byteOrder keys logical counted var value)
    (hretains : counted.Retains counted') : VarHolds byteOrder keys logical counted' var value := by
  refine ⟨fun hkind address hvalue => ?_, fun origin index hfield => ?_,
    fun info hctor hisRef => ?_, fun origin slot hslot => ?_⟩
  · obtain ⟨object, hlookup, hrefs⟩ := h.noCounted hkind address hvalue
    exact ⟨object, hretains.uncounted address object hlookup hrefs, hrefs⟩
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.field origin index hfield
    refine ⟨hkey, address, horigin, by rw [hretains.next]; exact hlt, fun object' hlookup' => ?_⟩
    obtain ⟨object, references, hlookup, rfl⟩ := hretains.objects address object' hlookup'
    exact hobject object hlookup
  · obtain ⟨address, hvalue, hlt, hobject⟩ := h.ctor info hctor hisRef
    refine ⟨address, hvalue, by rw [hretains.next]; exact hlt, fun object' hlookup' => ?_⟩
    obtain ⟨object, references, hlookup, rfl⟩ := hretains.objects address object' hlookup'
    exact hobject object hlookup
  · obtain ⟨hkey, address, horigin, hlt, hobject⟩ := h.slot origin slot hslot
    refine ⟨hkey, address, horigin, by rw [hretains.next]; exact hlt, fun object' hlookup' => ?_⟩
    obtain ⟨object, references, hlookup, rfl⟩ := hretains.objects address object' hlookup'
    exact hobject object hlookup

/-! ## `Values` under changes of the checker state -/

/-- The empty checker state records nothing. -/
theorem Values.nil (logical counted : Runtime.State) : Values byteOrder [] logical counted :=
  fun _ hmem => absurd hmem List.not_mem_nil

/-- `Values` passes to a counted state that retains the objects. -/
theorem Values.retains {state : Ownership.State} {logical counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) (hretains : counted.Retains counted') :
    Values byteOrder state logical counted' :=
  fun entry hmem value hread => (h entry hmem value hread).retains hretains

/-- Replacing the record of `x` by `var'`, given `VarHolds` for `var'` and the value of `x`,
keeps `Values`. -/
theorem Values.set {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var' : Var}
    (hvar : ∀ value, logical.read x = some value →
      VarHolds byteOrder (state.map (·.1)) logical counted var' value) :
    Values byteOrder (state.set x var') logical counted := by
  intro entry hmem value hread
  rw [keys_set]
  obtain ⟨old, hold, heq⟩ := List.mem_map.mp hmem
  split at heq
  · subst heq
    exact hvar value hread
  · subst heq
    exact h old hold value hread

/-- Replacing the record of `x` by one with the same kind, `field?`, `ctor?` and `slot?` keeps
`Values`. -/
theorem Values.set_same {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var var' : Var}
    (hget : state.get? x = some var) (hkind : var'.kind = var.kind)
    (hfield : var'.field? = var.field?) (hctor : var'.ctor? = var.ctor?)
    (hslot : var'.slot? = var.slot?) : Values byteOrder (state.set x var') logical counted :=
  h.set fun value hread =>
    (h (x, var) (mem_of_get? hget) value hread).congr hkind hfield hctor hslot

/-- Giving `x` a kind that holds tokens (`owned` or `borrowed`), with the same `field?`, `ctor?`
and `slot?`, keeps `Values`. -/
theorem Values.setKind {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var : Var} {kind : Kind}
    (hget : state.get? x = some var) (hkind : takesToken kind = true) :
    Values byteOrder (state.set x { var with kind }) logical counted := by
  refine h.set fun value hread => ?_
  have hold := h (x, var) (mem_of_get? hget) value hread
  refine ⟨fun hk => ?_, hold.field, hold.ctor, hold.slot⟩
  rcases (hk : kind = .scalar ∨ kind = .persistent) with rfl | rfl <;> cases hkind

/-- A new variable `x`, whose name no variable of `state` has, with a record `var` that holds of
the value written to `x`: `Values` holds after both states write the value to `x`. -/
theorem Values.push {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var : Var} {value : Runtime.Value}
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    (hbelow : counted.HeapBelowNext)
    (hvar : VarHolds byteOrder (((x, var) :: state).map (·.1)) (logical.write x value)
      (counted.write x value) var value) :
    Values byteOrder ((x, var) :: state) (logical.write x value) (counted.write x value) := by
  intro entry hmem value' hread
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have : value' = value := by
      simp [State.write, State.read] at hread
      exact hread.symm
    subst this
    exact hvar
  · have hname : entry.1.name ≠ x.name := hfresh entry hmem
    rw [State.read_write_of_name_ne _ _ _ _ hname] at hread
    refine (h entry hmem value' hread).mono (fun y hy => List.mem_cons_of_mem _ hy)
      (fun y hy => ?_) hbelow (fun _ _ => rfl) (Nat.le_refl _)
    obtain ⟨entry', hentry', rfl⟩ := List.mem_map.mp hy
    exact State.read_write_of_name_ne _ _ _ _ (hfresh entry' hentry')

/-! ## The rules -/

/-- `let x := l` (a literal) or `let x := ◾` of a type that is not a reference, accepted by the
checker, where no variable of `state` has the name of `x` and the value written is not a
pointer: `Values` holds after both states write the value to `x`. -/
theorem Values.letScalar {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure}
    (hdecl : (∃ lit, decl.value = .lit lit) ∨ decl.value = .erased)
    (htype : refType decl.type = none) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {value : Runtime.Value}
    (hvalue : ∀ address, value ≠ .heap address) :
    Values byteOrder state' (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  rw [letValue_of_lit_or_erased hdecl hcheck]
  refine h.push hfresh hbelow ⟨fun _ address hv => absurd hv (hvalue address), ?_, ?_, ?_⟩
  · intro origin index hfield
    simp [freshVar, htype] at hfield
  · intro info hctor
    simp [freshVar, htype] at hctor
  · intro origin slot hslot
    simp [freshVar, htype] at hslot

/-- The checker's `let x := y.i` at a reference type: `y` is marked as a pointer, and `x` is a
borrow of `y` without tokens, recorded as the field `i` of `y`. -/
theorem letValue_of_objectProjection_ref {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {index : Nat} {object : FVarId} {definite : Bool}
    (hdecl : decl.value = .oproj index object) (htype : refType decl.type = some definite)
    (h : letValue ctx state decl = .ok state') :
    ∃ parent, state.get? object = some parent ∧
      state' = (decl.fvarId,
        { kind := .borrowed [object] 0, definite := definite, field? := some (object, index) }) ::
          state.set object { parent with definite := true } := by
  simp only [letValue, hdecl, htype, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact ⟨_, get?_of_requireAlive ‹_›, rfl⟩)

/-- `let x := y.i` at a reference type, accepted by the checker, where no variable of `state`
has the name of `x`, `y` points to the address `address` and the counted projection reads the
value `value` from the cell there: `Values` holds after both states write `value` to `x`. -/
theorem Values.objectProjection {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure} {index : Nat} {object : FVarId}
    {definite : Bool} (hdecl : decl.value = .oproj index object)
    (htype : refType decl.type = some definite) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {address : Address}
    {value : Runtime.Value} (hread : logical.read object = some (.heap address))
    (hprojection : ObjectProjection index (.heap address) counted counted value) :
    Values byteOrder state' (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  obtain ⟨parent, hget, rfl⟩ := letValue_of_objectProjection_ref hdecl htype hcheck
  have hset := h.set_same (var' := { parent with definite := true }) hget rfl rfl rfl rfl
  have hfresh' : ∀ entry ∈ state.set object { parent with definite := true },
      entry.1.name ≠ decl.fvarId.name := by
    intro entry hmem
    have hkey : entry.1 ∈ (state.set object { parent with definite := true }).map (·.1) :=
      List.mem_map.mpr ⟨entry, hmem, rfl⟩
    rw [keys_set] at hkey
    obtain ⟨entry', hentry', hx⟩ := List.mem_map.mp hkey
    rw [← hx]
    exact hfresh entry' hentry'
  have hmem : object ∈ state.map (·.1) := List.mem_map.mpr ⟨_, mem_of_get? hget, rfl⟩
  have hname : object.name ≠ decl.fvarId.name := by
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    rw [← hx]
    exact hfresh entry hentry
  refine hset.push hfresh' hbelow ⟨fun hk => ?_, fun origin index' hfield => ?_, ?_, ?_⟩
  · rcases hk with hk | hk <;> cases hk
  · simp only [Option.some.injEq, Prod.mk.injEq] at hfield
    obtain ⟨rfl, rfl⟩ := hfield
    refine ⟨?_, address, ?_, ?_⟩
    · rw [List.map_cons, keys_set]
      exact List.mem_cons_of_mem _ hmem
    · rw [State.read_write_of_name_ne _ _ _ _ hname]
      exact hread
    · cases hprojection with
      | constructor hlookup hpayload hfield =>
          exact ⟨hbelow _ _ hlookup, fun object' hlookup' => by
            obtain rfl : _ = object' := Option.some.inj (hlookup.symm.trans hlookup')
            exact ⟨_, _, _, hpayload, hfield⟩⟩
  · intro info hctor
    cases hctor
  · intro origin slot hslot
    cases hslot

/-- `inc x n` that is not persistent, where the checker gives `x` (with record `var`) a kind
`kind` that holds tokens, given the counted increment: `Values` holds for the new checker
state. -/
theorem Values.increment {state : Ownership.State} {logical counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var : Var} {kind : Kind}
    (hget : state.get? x = some var) (hkind : takesToken kind = true) {value : Runtime.Value}
    {count : Nat} {check : Bool} (hincrement : Increment value count check false counted counted') :
    Values byteOrder (state.set x { var with kind }) logical counted' :=
  (h.retains hincrement.retains).setKind hget hkind

/-- `dec x` that is not persistent and has no known object count, where the checker gives `x`
(with record `var`) a kind `kind` that holds tokens, given the counted decrement: `Values` holds
for the new checker state. -/
theorem Values.decrement {state : Ownership.State} {logical counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId} {var : Var} {kind : Kind}
    (hget : state.get? x = some var) (hkind : takesToken kind = true) {value : Runtime.Value}
    {count : Nat} {check : Bool}
    (hdecrement : ReferenceDecrement value count check false none counted counted') :
    Values byteOrder (state.set x { var with kind }) logical counted' :=
  (h.retains hdecrement.retains).setKind hget hkind

/-- `cases x` in the alternative `alt`, where the value of `x` has the representation of `alt`
(`AltValue`): `Values` holds for the checker state `refineAlt state x alt`. -/
theorem Values.cases {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) (discr : FVarId) (alt : Alt .impure)
    (halt : ∀ value, logical.read discr = some value → AltValue counted alt value) :
    Values byteOrder (refineAlt state discr alt) logical counted := by
  cases alt with
  | ctorAlt info code hpu =>
      cases hget : state.get? discr with
      | none =>
          simp only [refineAlt, hget]
          exact h
      | some var =>
          have hvar : ∀ value, logical.read discr = some value →
              VarHolds byteOrder (state.map (·.1)) logical counted var value :=
            fun value hread => h (discr, var) (mem_of_get? hget) value hread
          simp only [refineAlt, hget]
          split
          · exact h.set_same hget rfl rfl rfl rfl
          · split
            · rename_i hisRef
              refine h.set fun value hread => ⟨(hvar value hread).noCounted,
                (hvar value hread).field, fun info' hctor _ => ?_, (hvar value hread).slot⟩
              cases hctor
              have hsel := halt value hread
              simp [AltValue, hisRef] at hsel
              exact hsel
            · rename_i hisRef
              refine h.set fun value hread => ⟨fun _ address hvalue => ?_,
                (hvar value hread).field, fun info' hctor hisRef' => ?_, (hvar value hread).slot⟩
              · have hsel := halt value hread
                simp [AltValue, hisRef] at hsel
                exact absurd hvalue (hsel address)
              · cases hctor
                exact absurd hisRef' hisRef
  | default code => exact h
  | alt _ _ _ hpu => nomatch hpu

/-- `consume` keeps the state or gives `x` a kind that holds tokens. -/
theorem consume_eq_ok_kind {state state' : Ownership.State} {x : FVarId}
    (h : consume state x = .ok state') :
    state' = state ∨ ∃ var kind, state.get? x = some var ∧ takesToken kind = true ∧
      state' = state.set x { var with kind } := by
  cases hget : state.get? x with
  | none => simp [consume, lookup, hget, bind, Except.bind] at h
  | some var =>
      simp only [consume, lookup, hget, bind, Except.bind] at h
      split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact .inl rfl)
        | (cases h; exact .inr ⟨var, _, rfl, rfl, rfl⟩)

/-- `consume` keeps `Values`. -/
theorem Values.consume {state state' : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {x : FVarId}
    (hconsume : consume state x = .ok state') :
    Values byteOrder state' logical counted := by
  rcases consume_eq_ok_kind hconsume with rfl | ⟨var, kind, hget, hkind, rfl⟩
  · exact h
  · exact h.setKind hget hkind

/-- `consumeArgs` keeps `Values`. -/
theorem Values.consumeArgs {logical counted : Runtime.State} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Values byteOrder state logical counted → Ownership.consumeArgs state args = .ok state' →
        Values byteOrder state' logical counted
  | [], _, _, h, hconsume => by
      cases hconsume
      exact h
  | .fvar x :: args, state, state', h, hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle => exact Values.consumeArgs (h.consume hmiddle) hconsume
  | .erased :: args, _, _, h, hconsume => Values.consumeArgs (args := args) h hconsume
  | .type _ _ :: args, _, _, h, hconsume => Values.consumeArgs (args := args) h hconsume

/-- Both states allocating the same constructor cell keep `Values`. -/
theorem Values.allocateConstructor {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) (hbelow : counted.HeapBelowNext) (info : CtorInfo)
    (fields : List Runtime.Value) :
    Values byteOrder state (logical.allocateConstructor info fields).1
      (counted.allocateConstructor info fields).1 := by
  intro entry hmem value hread
  rw [State.read_allocateConstructor] at hread
  refine (h entry hmem value hread).mono (fun _ hy => hy) (fun y _ => by simp) hbelow
    (fun address hlt => State.allocateConstructor_heap_of_lt _ _ _ hlt) ?_
  simp [State.allocateConstructor, State.allocate]

/-- `let x := ctor info args` of a constructor with fields at a reference type, accepted by the
checker, where no variable of `state` has the name of `x` and the cell has `info.size` object
fields `fields`: `Values` holds after both states allocate the cell and write a pointer to it to
`x`, with `x` recorded as a cell of the layout of `info`. -/
theorem Values.constructor {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} (hdecl : decl.value = .ctor info args)
    (hinfo : info.isRef = true) (htype : (refType decl.type).isSome = true)
    (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {fields : List Runtime.Value}
    (hsize : fields.length = info.size) :
    Values byteOrder state'
      ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) := by
  obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hcheck
  rw [ite_eq_left hinfo]
  have hmiddle := (h.consumeArgs hconsume).allocateConstructor hbelow info fields
  have hfresh' := fresh_consumeArgs hconsume hfresh
  have hbelow' : (counted.allocateConstructor info fields).1.HeapBelowNext :=
    fun address object hlookup => by
      by_cases haddress : address = counted.next
      · subst haddress
        simp [State.allocateConstructor, State.allocate]
      · have hold : counted.heap address = some object := by
          simpa [State.allocateConstructor, State.allocate,
            Heap.insert_other _ _ _ _ haddress] using hlookup
        exact Nat.lt_succ_of_lt (hbelow address object hold)
  refine hmiddle.push hfresh' hbelow' ⟨fun hk => ?_, fun origin index hfield => ?_,
    fun info' hctor _ => ?_, fun origin slot hslot => ?_⟩
  · obtain ⟨definite, hdef⟩ := Option.isSome_iff_exists.mp htype
    rcases hk with hk | hk <;> simp [freshVar, hdef] at hk
  · obtain ⟨definite, hdef⟩ := Option.isSome_iff_exists.mp htype
    simp [freshVar, hdef] at hfield
  · cases hctor
    refine ⟨counted.next, rfl, ?_, fun object hlookup => ?_⟩
    · simp [State.write, State.allocateConstructor, State.allocate]
    · have hcell : object = HeapObject.initialConstructor info fields := by
        have := State.allocateConstructor_lookup counted info fields
        exact Option.some.inj (hlookup.symm.trans this)
      subst hcell
      exact ⟨rfl, _, _, _, rfl, hsize, List.length_replicate .., List.length_replicate ..⟩
  · obtain ⟨definite, hdef⟩ := Option.isSome_iff_exists.mp htype
    simp [freshVar, hdef] at hslot

/-- `let x := ctor info args` of a constructor without fields (`box(cidx)`), accepted by the
checker, where no variable of `state` has the name of `x` and the value written is not a
pointer: `Values` holds after both states write the value to `x`. -/
theorem Values.box {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} (hdecl : decl.value = .ctor info args)
    (hinfo : info.isRef = false) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {value : Runtime.Value}
    (hvalue : ∀ address, value ≠ .heap address) :
    Values byteOrder state' (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hcheck
  have hnot : ¬ info.isRef = true := by simp [hinfo]
  rw [ite_eq_right hnot]
  refine (h.consumeArgs hconsume).push (fresh_consumeArgs hconsume hfresh) hbelow
    ⟨fun _ address hv => absurd hv (hvalue address), fun origin index hfield => ?_,
      fun info' hctor hisRef => ?_, fun origin slot hslot => ?_⟩
  · cases hfield
  · cases hctor
    exact absurd hisRef hnot
  · cases hslot

/-! ## Scalar slots -/

/-- A type with a name for `scalarTypeName?` is the constant of that name. -/
theorem eq_const_of_scalarTypeName? {type : Expr} {name : Name}
    (h : scalarTypeName? type = some name) : type = .const name [] := by
  unfold scalarTypeName? at h
  split at h
  · cases h
    rfl
  · cases h

/-- `discard (requireAlive state x)` accepted by the checker: `x` has a record. -/
theorem get?_of_discard_requireAlive {state : Ownership.State} {x : FVarId} {u : Unit}
    (h : discard (requireAlive state x) = .ok u) : ∃ var, state.get? x = some var := by
  cases hr : requireAlive state x with
  | error rule =>
      rw [hr] at h
      cases h
  | ok var => exact ⟨var, get?_of_requireAlive hr⟩

/-- The checker's `let x := uproj[i] y`: `y` has a record, and `x` is added with the record of its
type and the slot `usize i` of `y`. -/
theorem letValue_of_usizeProjection {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {index : Nat} {object : FVarId}
    (hdecl : decl.value = .uproj index object) (h : letValue ctx state decl = .ok state') :
    (∃ parent, state.get? object = some parent) ∧
      state' = (decl.fvarId, { freshVar decl.type with slot? := some (object, .usize index) }) ::
        state := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨get?_of_discard_requireAlive ‹_›, rfl⟩)

/-- The checker's `let x := sproj[i, offset] y`: `y` has a record, and `x` is added with the
record of its type and, when the type is a constant `type`, the slot `scalar i offset type` of
`y`. -/
theorem letValue_of_scalarProjection {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {index offset : Nat} {object : FVarId}
    (hdecl : decl.value = .sproj index offset object) (h : letValue ctx state decl = .ok state') :
    (∃ parent, state.get? object = some parent) ∧
      state' = (decl.fvarId, { freshVar decl.type with
        slot? := (scalarTypeName? decl.type).map fun type =>
          (object, .scalar index offset type) }) :: state := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨get?_of_discard_requireAlive ‹_›, rfl⟩)

/-- `let x := uproj[i] y`, accepted by the checker, where no variable of `state` has the name of
`x`, `y` points to the address `address` and the counted projection reads `value` from the cell
there: `Values` holds after both states write `value` to `x`, with `x` recorded as the slot
`usize i` of `y`. -/
theorem Values.usizeProjection {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure} {index : Nat} {object : FVarId}
    (hdecl : decl.value = .uproj index object) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {address : Address}
    {value : Runtime.Value} (hread : logical.read object = some (.heap address))
    (hprojection : USizeProjection index (.heap address) counted counted value) :
    Values byteOrder state' (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  obtain ⟨⟨parent, hget⟩, rfl⟩ := letValue_of_usizeProjection hdecl hcheck
  have hmem : object ∈ state.map (·.1) := List.mem_map.mpr ⟨_, mem_of_get? hget, rfl⟩
  have hname : object.name ≠ decl.fvarId.name := by
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    rw [← hx]
    exact hfresh entry hentry
  cases hprojection with
  | constructor hlookup hpayload hindex hfield =>
      refine h.push hfresh hbelow ⟨fun _ address' hvalue => (by cases hvalue),
        fun origin index' hfield' => ?_, fun info hctor => ?_, fun origin slot hslot => ?_⟩
      · cases htype : refType decl.type <;> simp [freshVar, htype] at hfield'
      · cases htype : refType decl.type <;> simp [freshVar, htype] at hctor
      · simp only [Option.some.injEq, Prod.mk.injEq] at hslot
        obtain ⟨rfl, rfl⟩ := hslot
        refine ⟨by rw [List.map_cons]; exact List.mem_cons_of_mem _ hmem, address, ?_,
          hbelow _ _ hlookup, fun object' hlookup' => ?_⟩
        · rw [State.read_write_of_name_ne _ _ _ _ hname]
          exact hread
        · obtain rfl : _ = object' := Option.some.inj (hlookup.symm.trans hlookup')
          exact ⟨_, _, _, hpayload, hindex, _, hfield, rfl⟩

/-- `let x := sproj[i, offset] y`, accepted by the checker, where no variable of `state` has the
name of `x`, `y` points to the address `address` and the counted projection at the type of `x`
reads `value` from the cell there: `Values` holds after both states write `value` to `x`, with
`x` recorded, when its type is a constant `type`, as the slot `scalar i offset type` of `y`. -/
theorem Values.scalarProjection {ctx : Ctx} {state state' : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hbelow : counted.HeapBelowNext) {decl : LetDecl .impure} {index offset : Nat}
    {object : FVarId} (hdecl : decl.value = .sproj index offset object)
    (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {address : Address}
    {value : Runtime.Value} (hread : logical.read object = some (.heap address))
    (hprojection :
      ScalarProjection byteOrder index offset decl.type (.heap address) counted counted value) :
    Values byteOrder state' (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  obtain ⟨⟨parent, hget⟩, rfl⟩ := letValue_of_scalarProjection hdecl hcheck
  have hmem : object ∈ state.map (·.1) := List.mem_map.mpr ⟨_, mem_of_get? hget, rfl⟩
  have hname : object.name ≠ decl.fvarId.name := by
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    rw [← hx]
    exact hfresh entry hentry
  cases hprojection with
  | constructor hlookup hpayload hindex htype hbytes hbound hslice =>
      refine h.push hfresh hbelow ⟨fun _ address' hvalue => (by cases hvalue),
        fun origin index' hfield' => ?_, fun info hctor => ?_, fun origin slot hslot => ?_⟩
      · cases htype : refType decl.type <;> simp [freshVar, htype] at hfield'
      · cases htype : refType decl.type <;> simp [freshVar, htype] at hctor
      · cases hname' : scalarTypeName? decl.type with
        | none => simp [hname'] at hslot
        | some type =>
            simp only [hname', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hslot
            obtain ⟨rfl, rfl⟩ := hslot
            have htype' := eq_const_of_scalarTypeName? hname'
            rw [htype'] at htype
            refine ⟨by rw [List.map_cons]; exact List.mem_cons_of_mem _ hmem, address, ?_,
              hbelow _ _ hlookup, fun object' hlookup' => ?_⟩
            · rw [State.read_write_of_name_ne _ _ _ _ hname]
              exact hread
            · obtain rfl : _ = object' := Option.some.inj (hlookup.symm.trans hlookup')
              exact ⟨_, _, _, hpayload, hindex, _, _, rfl, htype, hbytes, hbound, hslice⟩

/-- Replacing the constructor cell at `address` by one with the same header, the same object
fields and as many `USize` fields and scalar bytes, for a logical state with the same values of
the variables, keeps `Values` once every slot is forgotten (`State.forgetSlots`). -/
theorem Values.forgetSlots_replaceObject {state : Ownership.State}
    {logical logical' counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hread : ∀ y, logical'.read y = logical.read y) {address : Address}
    {object object' : HeapObject} (hlookup : counted.heap address = some object)
    {objectFields : List Runtime.Value} {usizeFields usizeFields' : List UInt64}
    {scalarBytes scalarBytes' : List UInt8}
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hheader : object'.header = object.header)
    (hpayload' : object'.payload = .constructor objectFields usizeFields' scalarBytes')
    (husize : usizeFields'.length = usizeFields.length)
    (hscalar : scalarBytes'.length = scalarBytes.length) :
    Values byteOrder state.forgetSlots logical' (counted.replaceObject address object') := by
  have hself : (counted.replaceObject address object').heap address = some object' :=
    Heap.insert_self _ _ _
  have hother : ∀ other, other ≠ address →
      (counted.replaceObject address object').heap other = counted.heap other :=
    fun other hne => Heap.insert_other _ _ _ _ hne
  intro entry hmem value hvalue
  obtain ⟨⟨x, var⟩, hold, rfl⟩ := List.mem_map.mp hmem
  have hkeys : (State.forgetSlots state).map (·.1) = state.map (·.1) :=
    keys_map fun _ _ => rfl
  rw [hkeys]
  have old := h (x, var) hold value ((hread x).symm.trans hvalue)
  refine ⟨fun hkind other hother' => ?_, fun origin index hfield => ?_,
    fun info hctor hisRef => ?_, fun origin slot hslot => by cases hslot⟩
  · obtain ⟨found, hfound, hrefs⟩ := old.noCounted hkind other hother'
    by_cases hne : other = address
    · subst hne
      obtain rfl : object = found := Option.some.inj (hlookup.symm.trans hfound)
      exact ⟨object', hself, by rw [hheader]; exact hrefs⟩
    · exact ⟨found, (hother other hne).trans hfound, hrefs⟩
  · obtain ⟨hkey, other, horigin, hlt, hobject⟩ := old.field origin index hfield
    refine ⟨hkey, other, (hread origin).trans horigin, hlt, fun found hfound => ?_⟩
    by_cases hne : other = address
    · subst hne
      obtain rfl : object' = found := Option.some.inj (hself.symm.trans hfound)
      obtain ⟨fields, words, bytes, hp, hindex⟩ := hobject object hlookup
      rw [hpayload] at hp
      cases hp
      exact ⟨_, _, _, hpayload', hindex⟩
    · exact hobject found ((hother other hne).symm.trans hfound)
  · obtain ⟨other, rfl, hlt, hobject⟩ := old.ctor info hctor hisRef
    refine ⟨other, rfl, hlt, fun found hfound => ?_⟩
    by_cases hne : other = address
    · subst hne
      obtain rfl : object' = found := Option.some.inj (hself.symm.trans hfound)
      obtain ⟨htag, fields, words, bytes, hp, hfields, hwords, hbytes⟩ := hobject object hlookup
      rw [hpayload] at hp
      cases hp
      exact ⟨by rw [hheader]; exact htag, _, _, _, hpayload', hfields, husize.trans hwords,
        hscalar.trans hbytes⟩
    · exact hobject found ((hother other hne).symm.trans hfound)

/-- `uset x[i] := y` on any constructor cell, for a logical state with the same values of the
variables: `Values` holds with every slot forgotten, as the checker continues
(`checkCodeWithFuel_usizeSet`). -/
theorem Values.usizeSet {state : Ownership.State}
    {logical logical' counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) (hread : ∀ y, logical'.read y = logical.read y)
    {target value : Runtime.Value} {index : Nat}
    (hset : USizeSet target index value counted counted') :
    Values byteOrder state.forgetSlots logical' counted' := by
  cases hset with
  | constructor hlookup hpayload hbase hindex =>
      have hpayload' : ∀ {object : HeapObject} {objectFields usizeFields scalarBytes} index word,
          object.payload = .constructor objectFields usizeFields scalarBytes →
            (object.withUSizeField index word).payload =
              .constructor objectFields (usizeFields.set index word) scalarBytes := by
        intro object objectFields usizeFields scalarBytes index word hpayload
        simp [HeapObject.withUSizeField, hpayload]
      exact h.forgetSlots_replaceObject hread hlookup hpayload
        (by simp [HeapObject.withUSizeField, hpayload]) (hpayload' _ _ hpayload)
        (List.length_set ..) rfl

/-- `sset x[i, offset] : type := y` on any constructor cell, for a logical state with the same
values of the variables: `Values` holds with every slot forgotten, as the checker continues
(`checkCodeWithFuel_scalarSet`). -/
theorem Values.scalarSet {state : Ownership.State}
    {logical logical' counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) (hread : ∀ y, logical'.read y = logical.read y)
    {storeOrder : ByteOrder} {target value : Runtime.Value} {index offset : Nat} {type : Expr}
    (hset : ScalarSet storeOrder target index offset value type counted counted') :
    Values byteOrder state.forgetSlots logical' counted' := by
  cases hset with
  | constructor hlookup hpayload hindex htype hbytes hbound =>
      have hpayload' : ∀ {object : HeapObject} {objectFields usizeFields scalarBytes} offset bytes,
          object.payload = .constructor objectFields usizeFields scalarBytes →
            (object.withScalarBytes offset bytes).payload =
              .constructor objectFields usizeFields (replaceRange scalarBytes offset bytes) := by
        intro object objectFields usizeFields scalarBytes offset bytes hpayload
        simp [HeapObject.withScalarBytes, hpayload]
      exact h.forgetSlots_replaceObject hread hlookup hpayload
        (by simp [HeapObject.withScalarBytes, hpayload]) (hpayload' _ _ hpayload) rfl
        (List.length_replaceRange _ _ _ hbound)

/-- The checker accepts `uset x[i] := y; next` with `fuel + 1`: it accepts `next` with `fuel`
from the state with every slot forgotten. -/
theorem checkCodeWithFuel_usizeSet {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x y : FVarId} {index : Nat} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.uset x index y next) = .ok out) :
    checkCodeWithFuel fuel ctx state.forgetSlots next = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact h

/-- The checker accepts `sset x[i, offset] : type := y; next` with `fuel + 1`: it accepts `next`
with `fuel` from the state with every slot forgotten. -/
theorem checkCodeWithFuel_scalarSet {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x y : FVarId} {index offset : Nat} {type : Expr} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.sset x index offset y type next) = .ok out) :
    checkCodeWithFuel fuel ctx state.forgetSlots next = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact h

/-- `consume state x` accepted by the checker at a variable whose kind takes no token: the kind is
`scalar` or `persistent`. -/
theorem kind_of_consume {state state' : Ownership.State} {x : FVarId} {var : Var}
    (h : consume state x = .ok state') (hget : state.get? x = some var)
    (htakes : takesToken var.kind = false) : var.kind = .scalar ∨ var.kind = .persistent := by
  simp only [consume, lookup, hget, bind, Except.bind] at h
  cases hkind : var.kind with
  | scalar => exact .inl rfl
  | persistent => exact .inr rfl
  | owned n => simp [hkind, takesToken] at htakes
  | borrowed backers n => simp [hkind, takesToken] at htakes
  | token flag origin size => simp [hkind] at h
  | flag => simp [hkind] at h

/-- The values `fields` of the arguments `args` in `logical` (`EvalArgs` of the runtime model),
when `consumeArgs` accepts `args` from a state without repeated variables for which `Values`
holds: at every object of `counted` that has a count, `fields` has as many owning occurrences as
the tokens `argTokens logical state args`, and every value of `fields` is one of those tokens, is
persistent in `counted` (`State.Persistent`), or is not a pointer. -/
theorem fields_of_consumeArgs {primitives : Primitives} {logical counted : Runtime.State} :
    ∀ {args : List (Arg .impure)} {state middle : Ownership.State} {fields : List Runtime.Value},
      Values byteOrder state logical counted → (state.map (·.1)).Nodup →
      Ownership.consumeArgs state args = .ok middle →
      EvalArgs (Runtime.model primitives) logical args fields →
      (∀ address object references, counted.heap address = some object →
        object.header.references.count? = some references →
        ownedAddressCount address fields =
          ownedAddressCount address (argTokens logical state args)) ∧
      ∀ value ∈ fields, value ∈ argTokens logical state args ∨ counted.Persistent value ∨
        ∀ address, value ≠ .heap address
  | [], _, _, _, _, _, _, .nil => ⟨fun _ _ _ _ _ => rfl, fun _ hmem => absurd hmem List.not_mem_nil⟩
  | .erased :: args, state, middle, _, h, hnodup, hconsume, .cons harg hargs => by
      cases harg
      obtain ⟨hcount, hmem⟩ := fields_of_consumeArgs (args := args) h hnodup hconsume hargs
      refine ⟨fun address object references hlookup hrefs => ?_, fun value hvalue => ?_⟩
      · exact (Nat.zero_add _).trans (hcount address object references hlookup hrefs)
      · rcases List.mem_cons.mp hvalue with rfl | hrest
        · exact .inr (.inr fun address hv => nomatch hv)
        · simpa only [argTokens] using hmem value hrest
  | .fvar x :: args, state, middle, _, h, hnodup, hconsume, .cons harg hargs => by
      obtain hread : logical.read x = some _ := harg.fvar_read
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next first hfirst =>
          have hnodup' : (first.map (·.1)).Nodup := by
            rcases consume_eq_ok_kind hfirst with rfl | ⟨var, kind, -, -, rfl⟩
            · exact hnodup
            · rw [keys_set]; exact hnodup
          obtain ⟨hcount, hmem⟩ :=
            fields_of_consumeArgs (h.consume hfirst) hnodup' hconsume hargs
          rw [argTokens_congr (takesTokenAt_consume hnodup hfirst)] at hcount hmem
          obtain ⟨var, hget, -⟩ := consume_eq_ok hfirst
          cases htakes : takesTokenAt state x
          · have hkind : takesToken var.kind = false := by
              simpa [takesTokenAt, hget] using htakes
            have hpersistent :=
              (h (x, var) (mem_of_get? hget) _ hread).noCounted (kind_of_consume hfirst hget hkind)
            refine ⟨fun address object references hlookup hrefs => ?_, fun value hvalue => ?_⟩
            · show Runtime.Value.ownedAddressCount address _ + ownedAddressCount address _ =
                ownedAddressCount address
                  ((if takesTokenAt state x then (logical.read x).toList else []) ++
                    argTokens logical state args)
              simp only [htakes, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              rw [hpersistent.ownedAddressCount_eq_zero hlookup hrefs, Nat.zero_add]
              exact hcount address object references hlookup hrefs
            · simp only [argTokens, htakes, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              rcases List.mem_cons.mp hvalue with rfl | hrest
              · exact .inr (.inl hpersistent)
              · exact hmem value hrest
          · refine ⟨fun address object references hlookup hrefs => ?_, fun value hvalue => ?_⟩
            · show Runtime.Value.ownedAddressCount address _ + ownedAddressCount address _ =
                ownedAddressCount address
                  ((if takesTokenAt state x then (logical.read x).toList else []) ++
                    argTokens logical state args)
              simp only [htakes, ↓reduceIte, hread]
              rw [hcount address object references hlookup hrefs]
              rfl
            · simp only [argTokens, htakes, ↓reduceIte, hread]
              rcases List.mem_cons.mp hvalue with rfl | hrest
              · exact .inl (List.mem_cons_self ..)
              · rcases hmem value hrest with hin | hother
                · exact .inl (List.mem_cons_of_mem _ hin)
                · exact .inr hother
  | .type _ _ :: _, _, _, _, _, _, _, .cons harg _ => nomatch harg

/-- `let x := ctor info args` of a constructor with fields, accepted by the checker (`letValue`
gives `state'`), where no variable of `state` has the name of `x`, from a state for which `Holds`
and `Values` hold: for the values `fields` of the arguments in `logical` (`EvalArgs` of the
runtime model), when the new address `counted.next` is not a reuse cell and no object of `counted`
outside `cells` has an edge into it, `Holds` holds for `state'` after both states allocate the
cell with the object fields `fields` and write it to `x`. -/
theorem Holds.constructor_of_values {primitives : Primitives} {ctx : Ctx}
    {state state' : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Holds state frame cells logical counted)
    (hvalues : Values byteOrder state logical counted) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} (hdecl : decl.value = .ctor info args)
    (hinfo : info.isRef = true) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {fields : List Runtime.Value}
    (hargs : EvalArgs (Runtime.model primitives) logical args.toList fields)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    Holds state' frame cells
      ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) := by
  obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hcheck
  obtain ⟨hcount, hmem⟩ := fields_of_consumeArgs hvalues h.nodup hconsume hargs
  have hholds := h.consumeArgs hconsume
  have hmoved := hholds.replaceFront (fields := fields)
    (fun address object references hlookup hrefs =>
      Nat.le_of_eq (hcount address object references hlookup hrefs))
    (fun address hfield => by
      rcases hmem _ hfield with htoken | hpersistent | hnot
      · exact hholds.live address (List.mem_append_right _ (List.mem_append_left _ htoken))
      · obtain ⟨object, hlookup, -⟩ := hpersistent address rfl
        simp [hlookup]
      · exact absurd rfl (hnot address))
  rw [ite_eq_left hinfo]
  have hfresh' := fresh_consumeArgs hconsume hfresh
  unfold freshVar
  cases refType decl.type with
  | none =>
      exact (hmoved.allocateConstructor (var := { kind := .owned 1 }) hfresh' rfl info hcell
        hedges).dropHead rfl
  | some _ => exact hmoved.allocateConstructor hfresh' rfl info hcell hedges

/-- `let x := ctor info args; next` of a constructor with fields, accepted by the checker with
`fuel + 1`, where no variable of `state` has the name of `x`, from a state for which `Holds` and
`Values` hold: the checker accepts `next` with `fuel` from a state `state'`, and for the values
`fields` of the arguments in `logical` (`EvalArgs` of the runtime model), when the new address
`counted.next` is not a reuse cell and no object of `counted` outside `cells` has an edge into it,
`Holds` holds for `state'` after both states allocate the cell with the object fields `fields` and
write it to `x`. -/
theorem Holds.check_constructor_of_values {primitives : Primitives} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Holds state frame cells logical counted)
    (hvalues : Values byteOrder state logical counted) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = true)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {fields : List Runtime.Value}
    (hargs : EvalArgs (Runtime.model primitives) logical args.toList fields)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame cells
        ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
        ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) := by
  obtain ⟨state', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  exact ⟨state', hnext,
    h.constructor_of_values hvalues hdecl hinfo hvalue hfresh hargs hcell hedges⟩

/-- `Holds` with `Values`: the checker state `state` accounts for the tokens of its variables
(`Holds`) and the rest of what it records about them holds (`Values`). -/
structure Tracks (byteOrder : ByteOrder) (state : Ownership.State) (frame : List Runtime.Value)
    (cells : List Address) (logical counted : Runtime.State) : Prop
    extends Holds state frame cells logical counted where
  values : Values byteOrder state logical counted

/-- `let x := ctor info args; next` of a constructor with fields bound at a reference type,
accepted by the checker with `fuel + 1`, where no variable of `state` has the name of `x` and
`info` has as many object fields as `args`, from a state that `Tracks` the states: the checker
accepts `next` with `fuel` from a state `state'`, and for the values `fields` of the arguments in
`logical` (`EvalArgs` of the runtime model), when the new address `counted.next` is not a reuse
cell and no object of `counted` outside `cells` has an edge into it, `Tracks` holds for `state'`
after both states allocate the cell with the object fields `fields` and write it to `x`. -/
theorem Tracks.check_constructor {primitives : Primitives} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Tracks byteOrder state frame cells logical counted)
    {decl : LetDecl .impure} {info : CtorInfo} {args : Array (Arg .impure)} {next : Code .impure}
    {out : Out} (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = true)
    (htype : (refType decl.type).isSome = true) (hsize : args.size = info.size)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {fields : List Runtime.Value}
    (hargs : EvalArgs (Runtime.model primitives) logical args.toList fields)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Tracks byteOrder state' frame cells
        ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
        ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) := by
  obtain ⟨state', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  have hlength : fields.length = info.size :=
    (hargs.length_eq.trans Array.length_toList).trans hsize
  exact ⟨state', hnext,
    ⟨h.toHolds.constructor_of_values h.values hdecl hinfo hvalue hfresh hargs hcell hedges,
      h.values.constructor h.below hdecl hinfo htype hvalue hfresh hlength⟩⟩

/-! ## `dec` of a persistent variable -/

/-- The checker accepts `dec x n c p o; next` with `fuel + 1`, where `x` has a kind `var` of kind
`persistent`: `n = 1` and the checker accepts `next` with `fuel` from the same state. -/
theorem checkCodeWithFuel_decrement_persistent {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {x : FVarId} {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {next : Code .impure} {out : Out} {var : Var}
    (h : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out)
    (hget : state.get? x = some var) (hkind : var.kind = .persistent) :
    count = 1 ∧ checkCodeWithFuel fuel ctx state next = .ok out := by
  obtain ⟨hcount, found, hfound, hcases⟩ := checkCodeWithFuel_decrement h
  rw [hget] at hfound
  cases hfound
  rcases hcases with ⟨var', htokens, -⟩ | hnext | ⟨origin, size, htoken, -⟩
  · rw [hkind] at htokens
    exact absurd htokens (Nat.succ_ne_zero _)
  · exact ⟨hcount, hnext⟩
  · rw [hkind] at htoken
    cases htoken

/-- `dec x n c p o; next` accepted by the checker with `fuel + 1`, where `x` has kind
`persistent`, given the counted decrement of the value of `x` with any flags and known object
count: the counted decrement keeps the counted state (`ReferenceDecrement.eq_of_persistent`, from
`Values`), and the checker accepts `next` with `fuel` from the same state, for which `Tracks`
holds, with any frame and reuse cells. -/
theorem Tracks.check_decrement_persistent {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {x : FVarId} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {next : Code .impure} {out : Out}
    {var : Var} {value : Runtime.Value}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out)
    (hget : state.get? x = some var) (hkind : var.kind = .persistent)
    (hread : logical.read x = some value)
    (hdecrement : ReferenceDecrement value count check persistent objects counted counted') :
    checkCodeWithFuel fuel ctx state next = .ok out ∧
      Tracks byteOrder state frame cells logical counted' := by
  have hpersistent : counted.Persistent value :=
    (h.values (x, var) (mem_of_get? hget) value hread).noCounted (.inr hkind)
  rw [hdecrement.eq_of_persistent hpersistent]
  exact ⟨(checkCodeWithFuel_decrement_persistent hcheck hget hkind).2, h⟩

/-! ## Persistent values in the frame -/

/-- Persistent values (`State.Persistent`) added to the frame keep `Holds`: they own no object
that has a count, and the objects they point to are present. -/
theorem Holds.append_persistent {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {extra : List Runtime.Value}
    (hextra : ∀ value ∈ extra, counted.Persistent value) :
    Holds state (extra ++ frame) cells logical counted := by
  refine ⟨h.rel, h.below, fun address object references hlookup hreferences => ?_,
    fun address hmem => ?_, h.nodup⟩
  · have hcovered := h.covers address object references hlookup hreferences
    have hzero := ownedAddressCount_eq_zero_of_persistent hlookup hreferences hextra
    simp only [ownedAddressCount_append] at hcovered ⊢
    omega
  · rcases List.mem_append.mp hmem with htokens | hrest
    · exact h.live address (List.mem_append_left _ htokens)
    · rcases List.mem_append.mp hrest with hext | hframe
      · obtain ⟨object, hlookup, -⟩ := hextra _ hext address rfl
        rw [hlookup]
        rfl
      · exact h.live address (List.mem_append_right _ hframe)

/-! ## The site of a jump -/

/-- Mapping the entries of a checker state by `f`, which keeps the variable of each entry and
turns a record that holds of a value into one that holds of it, keeps `Values`. -/
theorem Values.map {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {f : FVarId × Var → FVarId × Var}
    (hf : ∀ entry ∈ state, (f entry).1 = entry.1 ∧ ∀ value,
      VarHolds byteOrder (state.map (·.1)) logical counted entry.2 value →
        VarHolds byteOrder (state.map (·.1)) logical counted (f entry).2 value) :
    Values byteOrder (state.map f) logical counted := by
  intro entry hmem value hread
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hkey, hvar⟩ := hf old hold
  rw [keys_map fun other hother => (hf other hother).1]
  rw [hkey] at hread
  exact hvar value (h old hold value hread)

/-- A record of kind `owned n` with the same `field?`, `ctor?` and `slot?` as a record that holds
of a value holds of it. -/
theorem VarHolds.owned {keys : List FVarId} {logical counted : Runtime.State} {var : Var}
    {value : Runtime.Value} (h : VarHolds byteOrder keys logical counted var value) (n : Nat) :
    VarHolds byteOrder keys logical counted { var with kind := .owned n } value :=
  ⟨fun hk => (hk : Kind.owned n = .scalar ∨ Kind.owned n = .persistent).elim
    (fun hk => nomatch hk) (fun hk => nomatch hk), h.field, h.ctor, h.slot⟩

/-- `normalize` keeps `Values`. -/
theorem Values.normalize {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) :
    Values byteOrder (Ownership.normalize state) logical counted := by
  unfold Ownership.normalize
  refine h.map fun entry _ => ?_
  obtain ⟨x, var⟩ := entry
  dsimp only
  split
  · exact ⟨rfl, fun _ hold => hold.owned 0⟩
  · split
    · exact ⟨rfl, fun _ hold => hold.owned _⟩
    · exact ⟨rfl, fun _ hold => hold⟩

/-- `transfer` accepted by the checker keeps `Values`. -/
theorem Values.transfer {state state' : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {pairs : List (Var × Arg .impure)}
    (htransfer : Ownership.transfer state pairs = .ok state') :
    Values byteOrder state' logical counted :=
  h.consumeArgs (consumeArgs_of_transfer htransfer)

/-- The site of a jump in the checker under `Tracks`: after `transfer state pairs`, accepted by
the checker, and `normalize`, `Tracks` holds with the tokens that `transfer` takes in front of the
frame (`Holds.jumpSite`). -/
theorem Tracks.jumpSite {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {pairs : List (Var × Arg .impure)}
    (htransfer : Ownership.transfer state pairs = .ok state') :
    Tracks byteOrder (Ownership.normalize state')
      (argTokens logical state (transferArgs pairs) ++ frame) cells logical counted :=
  ⟨h.toHolds.jumpSite htransfer, (h.values.transfer htransfer).normalize⟩

/-! ## The entry kinds at a jump -/

/-- Kinds that `agrees` relates hold as many tokens. -/
theorem tokens_eq_of_agrees {site entry : Kind} (h : site.agrees entry = true) :
    site.tokens = entry.tokens := by
  cases site <;> cases entry <;> first
    | rfl
    | exact Bool.noConfusion h
    | (simp only [Kind.agrees, Bool.and_eq_true, beq_iff_eq] at h; simp [Kind.tokens, h.1])
    | (rename_i n m
       have hnm : (n == m) = true := h
       simp only [beq_iff_eq] at hnm
       simp [Kind.tokens, hnm])

/-- The check of the checker at a jump of a variable `var` of the site against its record `entry`
in the entry state (`jump`): `entry` holds as many tokens as `var`, or `var` has kind `scalar` or
`persistent`. -/
theorem tokens_of_entryCheck {var entry : Var}
    (h : ((var.kind.agrees entry.kind ||
      var.isBox && (match entry.kind with | .owned _ => true | _ => false)) &&
        var.implies entry) = true) :
    entry.kind.tokens = var.kind.tokens ∨ var.kind = .scalar ∨ var.kind = .persistent := by
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with hagree | ⟨hbox, -⟩
  · exact .inl (tokens_eq_of_agrees hagree).symm
  · refine .inr (.inl ?_)
    simp only [Var.isBox, Bool.and_eq_true] at hbox
    have hscalar := hbox.1
    revert hscalar
    cases var.kind <;> first | (intro; rfl) | (intro hscalar; exact Bool.noConfusion hscalar)

/-- The site `site` of a jump with the records of the entry state `entry`: each variable `x` of
`site` with its record in `entry`, or with its record in `site` when `entry` has none. -/
def withEntry (entry : Ownership.Entry) (site : Ownership.State) : Ownership.State :=
  site.map fun (x, var) => (x, (entry.lookup x).getD var)

/-- The tokens of `withEntry entry site`, when for each variable of `site` its record in `entry`
holds as many tokens, or the variable has kind `scalar` or `persistent` and a persistent value:
those of `site` and persistent values. -/
theorem tokensOf_withEntry_perm {logical counted : Runtime.State} {entry : Ownership.Entry} :
    ∀ {site : Ownership.State},
      (∀ x var, (x, var) ∈ site → var.kind = .scalar ∨ var.kind = .persistent →
        ∀ value, logical.read x = some value → counted.Persistent value) →
      (∀ x var, (x, var) ∈ site → ((entry.lookup x).getD var).kind.tokens = var.kind.tokens ∨
        var.kind = .scalar ∨ var.kind = .persistent) →
      ∃ extra, (∀ value ∈ extra, counted.Persistent value) ∧
        (tokensOf logical (withEntry entry site)).Perm (tokensOf logical site ++ extra)
  | [], _, _ => ⟨[], fun _ hmem => absurd hmem List.not_mem_nil, .refl _⟩
  | (x, var) :: rest, hpersistent, hagree => by
      obtain ⟨extra, hextra, hperm⟩ := tokensOf_withEntry_perm (site := rest)
        (fun y w hmem => hpersistent y w (List.mem_cons_of_mem _ hmem))
        (fun y w hmem => hagree y w (List.mem_cons_of_mem _ hmem))
      have hhead : withEntry entry ((x, var) :: rest) =
          (x, (entry.lookup x).getD var) :: withEntry entry rest := rfl
      rw [hhead, tokensOf_cons, tokensOf_cons]
      rcases hagree x var List.mem_cons_self with htokens | hkind
      · refine ⟨extra, hextra, ?_⟩
        have hvar : varTokens logical x ((entry.lookup x).getD var) = varTokens logical x var := by
          simp only [varTokens, htokens]
        rw [hvar, List.append_assoc]
        exact hperm.append_left _
      · have hzero : var.kind.tokens = 0 := by
          rcases hkind with hk | hk <;> simp [hk, Kind.tokens]
        have hnil : varTokens logical x var = [] := by
          unfold varTokens
          split <;> simp [hzero]
        refine ⟨varTokens logical x ((entry.lookup x).getD var) ++ extra,
          fun value hvalue => ?_, ?_⟩
        · rcases List.mem_append.mp hvalue with hhere | hrest
          · unfold varTokens at hhere
            split at hhere
            · next value' hread =>
                rw [List.eq_of_mem_replicate hhere]
                exact hpersistent x var List.mem_cons_self hkind value' hread
            · exact absurd hhere List.not_mem_nil
          · exact hextra value hrest
        · rw [hnil, List.nil_append]
          exact (hperm.append_left _).trans (List.perm_append_comm_assoc _ _ _)

/-- `Holds` for the site `site` of a jump gives `Holds` for `withEntry entry site`, when for each
variable of `site` its record in `entry` holds as many tokens, or the variable has kind `scalar`
or `persistent` and a persistent value. -/
theorem Holds.withEntry {site : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds site frame cells logical counted) {entry : Ownership.Entry}
    (hpersistent : ∀ x var, (x, var) ∈ site → var.kind = .scalar ∨ var.kind = .persistent →
      ∀ value, logical.read x = some value → counted.Persistent value)
    (hagree : ∀ x var, (x, var) ∈ site → ((entry.lookup x).getD var).kind.tokens =
      var.kind.tokens ∨ var.kind = .scalar ∨ var.kind = .persistent) :
    Holds (Invariant.withEntry entry site) frame cells logical counted := by
  obtain ⟨extra, hextra, hperm⟩ := tokensOf_withEntry_perm hpersistent hagree
  refine (h.append_persistent hextra).perm ?_ ?_
  · rw [← List.append_assoc]
    exact hperm.append_right _
  · unfold Invariant.withEntry
    rw [keys_map (f := fun (x, var) => (x, (entry.lookup x).getD var)) fun _ _ => rfl]
    exact h.nodup

/-- `jmp target args`, accepted by the checker with `fuel + 1` in check mode, from a state for
which `Tracks` holds: `target` is a join point `join` of the context, `transfer` with the entry
kinds `entryParams join args` of its parameters gives a state `state'`, and `Holds` holds for the
variables of `normalize state'` in the domain of `join` with their records in the entry state of
`join` (`withEntry`), with the tokens that `transfer` takes in front of the frame. -/
theorem Tracks.check_jump {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {target : FVarId}
    {args : Array (Arg .impure)} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) :
    ∃ join state', ctx.joins.lookup target = some join ∧
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      Holds (withEntry join.entry
          ((Ownership.normalize state').filter fun entry => join.domain.contains entry.1))
        (argTokens logical state (transferArgs ((entryParams join args.toList).zip args.toList)) ++
          frame) cells logical counted := by
  obtain ⟨join, state', hjoin, htransfer, hno, hvisible, -⟩ :=
    checkCodeWithFuel_jump hcheck hsearch
  have hsite := h.jumpSite htransfer
  refine ⟨join, state', hjoin, htransfer, (hsite.toHolds.filter _ hno).withEntry ?_ ?_⟩
  · intro x var hmem hkind value hread
    exact (hsite.values (x, var) (List.mem_filter.mp hmem).1 value hread).noCounted hkind
  · intro x var hmem
    have hall := List.all_eq_true.mp hvisible (x, var) hmem
    cases hlookup : join.entry.lookup x with
    | none => simp only [hlookup] at hall; exact Bool.noConfusion hall
    | some record => simp only [hlookup] at hall; exact tokens_of_entryCheck hall

/-! ## The tokens of the parameters at a jump -/

/-- `transferArgs` skips a pair whose entry record is not `owned`. -/
theorem transferArgs_cons_of_ne_owned {record : Var} {arg : Arg .impure}
    {rest : List (Var × Arg .impure)} (hnot : ∀ n, record.kind ≠ .owned n) :
    transferArgs ((record, arg) :: rest) = transferArgs rest := by
  cases hk : record.kind <;> first
    | exact absurd hk (hnot _)
    | simp only [transferArgs, hk]

/-- `consumeArgs state args` accepted by the checker on a state without duplicate variables,
under `Values`: the value of every variable argument that takes no token (`takesTokenAt`) is
persistent. -/
theorem Values.persistent_of_consumeArgs {logical counted : Runtime.State} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Values byteOrder state logical counted → (state.map (·.1)).Nodup →
      Ownership.consumeArgs state args = .ok state' →
      ∀ x value, .fvar x ∈ args → takesTokenAt state x = false →
        logical.read x = some value → counted.Persistent value
  | [], _, _, _, _, _, _, _, hmem, _, _ => absurd hmem List.not_mem_nil
  | .fvar y :: args, state, state', h, hnodup, hconsume, x, value, hmem, htakes, hread => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle =>
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨var, hget, -⟩ := consume_eq_ok hmiddle
            have hfalse : takesToken var.kind = false := by
              simpa only [takesTokenAt, hget] using htakes
            exact (h _ (mem_of_get? hget) value hread).noCounted
              (kind_of_consume hmiddle hget hfalse)
          · have hrest : Arg.fvar x ∈ args := by
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact absurd (Arg.fvar.inj heq) hxy
              · exact hrest
            have hkeys : middle.map (·.1) = state.map (·.1) := by
              obtain ⟨var, -, ⟨-, -, rfl⟩ | ⟨var', -, -, -, rfl⟩⟩ := consume_eq_ok hmiddle
              · rfl
              · exact keys_set y var' state
            exact Values.persistent_of_consumeArgs (h.consume hmiddle) (hkeys ▸ hnodup) hconsume
              x value hrest (by rw [takesTokenAt_consume hnodup hmiddle]; exact htakes) hread
  | .erased :: args, _, _, h, hnodup, hconsume, x, value, hmem, htakes, hread =>
      Values.persistent_of_consumeArgs (args := args) h hnodup hconsume x value
        ((List.mem_cons.mp hmem).resolve_left fun heq => by cases heq) htakes hread
  | .type _ _ :: args, _, _, h, hnodup, hconsume, x, value, hmem, htakes, hread =>
      Values.persistent_of_consumeArgs (args := args) h hnodup hconsume x value
        ((List.mem_cons.mp hmem).resolve_left fun heq => by cases heq) htakes hread

/-- `transfer state pairs` accepted by the checker, under `Tracks`: the value of every argument
that `transfer` moves (`transferArgs`) and that takes no token (`takesTokenAt`) is persistent.
This is the premise on the arguments of `boundTokens_perm` and `Holds.boundTokens`. -/
theorem Tracks.persistent_of_transfer {state state' : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    {pairs : List (Var × Arg .impure)} (h : Tracks byteOrder state frame cells logical counted)
    (htransfer : Ownership.transfer state pairs = .ok state') :
    ∀ x value, .fvar x ∈ transferArgs pairs → takesTokenAt state x = false →
      logical.read x = some value → counted.Persistent value :=
  Values.persistent_of_consumeArgs h.values h.nodup (consumeArgs_of_transfer htransfer)

/-- At a jump with the entry records `records` of the parameters and the arguments `args` with
the values `values` in `logical` (`EvalArgs` under `ghostRC`), where each record is `owned 1` or
holds no token and is not `owned`, and every argument that `transfer` moves (`transferArgs`)
and that takes no token (`takesTokenAt`) has a persistent value (`Tracks.persistent_of_transfer`):
the tokens `boundTokens records values` of the parameters are those that `transfer` moves
(`argTokens` of `transferArgs`) and persistent values. -/
theorem boundTokens_perm {primitives : Primitives} {logical counted : Runtime.State}
    {state : Ownership.State} :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value} {records : List Var},
      EvalArgs (ghostRC (model primitives)) logical args values →
      records.length = args.length →
      (∀ record ∈ records, record.kind = .owned 1 ∨
        record.kind.tokens = 0 ∧ ∀ n, record.kind ≠ .owned n) →
      (∀ x value, .fvar x ∈ transferArgs (records.zip args) → takesTokenAt state x = false →
        logical.read x = some value → counted.Persistent value) →
      ∃ extra, (∀ value ∈ extra, counted.Persistent value) ∧
        (boundTokens records values).Perm
          (argTokens logical state (transferArgs (records.zip args)) ++ extra)
  | _, _, [], _, _, _, _ => ⟨[], fun _ hmem => absurd hmem List.not_mem_nil, .refl _⟩
  | _, _, _ :: _, .nil, hlength, _, _ => by simp at hlength
  | _, _, record :: records, .cons .erased hargs, hlength, hrecord, hpersistent => by
      rename_i rest _
      have hrecords := fun other hother => hrecord other (List.mem_cons_of_mem record hother)
      simp only [boundTokens, List.zip_cons_cons] at hpersistent ⊢
      rcases hrecord record List.mem_cons_self with hk | ⟨hzero, hnot⟩
      · have hone : record.kind.tokens = 1 := by rw [hk]; rfl
        have hskip : transferArgs ((record, Arg.erased) :: records.zip rest) =
            transferArgs (records.zip rest) := by
          simp only [transferArgs, hk]
        rw [hskip] at hpersistent
        obtain ⟨extra, hextra, hperm⟩ :=
          boundTokens_perm hargs (Nat.succ.inj hlength) hrecords hpersistent
        rw [hone, hskip]
        refine ⟨(ghostRC (model primitives)).erased :: extra, fun other hother => ?_, ?_⟩
        · rcases List.mem_cons.mp hother with rfl | hother
          · intro address haddress
            cases haddress
          · exact hextra other hother
        · exact (hperm.cons _).trans List.perm_middle.symm
      · rw [transferArgs_cons_of_ne_owned hnot] at hpersistent
        obtain ⟨extra, hextra, hperm⟩ :=
          boundTokens_perm hargs (Nat.succ.inj hlength) hrecords hpersistent
        rw [transferArgs_cons_of_ne_owned hnot, hzero]
        exact ⟨extra, hextra, hperm⟩
  | _, value :: _, record :: records, .cons (.fvar (fvarId := x) hread) hargs, hlength, hrecord,
      hpersistent => by
      rename_i _ rest
      have hread' : logical.read x = some value := hread
      have hrecords := fun other hother => hrecord other (List.mem_cons_of_mem record hother)
      simp only [boundTokens, List.zip_cons_cons] at hpersistent ⊢
      rcases hrecord record List.mem_cons_self with hk | ⟨hzero, hnot⟩
      · have hone : record.kind.tokens = 1 := by rw [hk]; rfl
        have htake : transferArgs ((record, Arg.fvar x) :: records.zip rest) =
            .fvar x :: transferArgs (records.zip rest) := by
          simp only [transferArgs, hk]
        rw [htake] at hpersistent
        obtain ⟨extra, hextra, hperm⟩ := boundTokens_perm hargs (Nat.succ.inj hlength) hrecords
          (fun y other hy => hpersistent y other (List.mem_cons_of_mem _ hy))
        rw [hone, htake]
        by_cases htakes : takesTokenAt state x = true
        · refine ⟨extra, hextra, ?_⟩
          simp only [argTokens, htakes, ↓reduceIte, hread', Option.toList_some,
            List.replicate_one, List.cons_append, List.nil_append]
          exact hperm.cons _
        · refine ⟨value :: extra, fun other hother => ?_, ?_⟩
          · rcases List.mem_cons.mp hother with rfl | hother
            · exact hpersistent x other List.mem_cons_self (by simpa using htakes) hread'
            · exact hextra other hother
          · simp only [argTokens, htakes, Bool.false_eq_true, ↓reduceIte, List.nil_append,
              List.replicate_one, List.singleton_append]
            exact (hperm.cons _).trans List.perm_middle.symm
      · rw [transferArgs_cons_of_ne_owned hnot] at hpersistent
        obtain ⟨extra, hextra, hperm⟩ :=
          boundTokens_perm hargs (Nat.succ.inj hlength) hrecords hpersistent
        rw [transferArgs_cons_of_ne_owned hnot, hzero]
        exact ⟨extra, hextra, hperm⟩

/-- `Holds` with the tokens that `transfer` moves at a jump in front of the frame gives `Holds`
with the tokens `boundTokens records values` of the parameters in front of the frame, under the
premises of `boundTokens_perm`. -/
theorem Holds.boundTokens {primitives : Primitives} {site : Ownership.State}
    {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} {records : List Var} {args : List (Arg .impure)}
    {values : List Runtime.Value}
    (h : Holds site (argTokens logical state (transferArgs (records.zip args)) ++ frame) cells
      logical counted)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args values)
    (hlength : records.length = args.length)
    (hrecord : ∀ record ∈ records, record.kind = .owned 1 ∨
      record.kind.tokens = 0 ∧ ∀ n, record.kind ≠ .owned n)
    (hpersistent : ∀ x value, .fvar x ∈ transferArgs (records.zip args) →
      takesTokenAt state x = false → logical.read x = some value → counted.Persistent value) :
    Holds site (Invariant.boundTokens records values ++ frame) cells logical counted := by
  obtain ⟨extra, hextra, hperm⟩ := boundTokens_perm hargs hlength hrecord hpersistent
  refine (h.append_persistent hextra).perm (List.Perm.append_left _ ?_) h.nodup
  rw [← List.append_assoc]
  exact (hperm.trans List.perm_append_comm).append_right _

/-- The entry kinds that the checker accepts in check mode for the parameters of a join point
other than a `resetjp` (`paramEntryKind`, the requirement `Rule.entryKind`) satisfy the premise
of `boundTokens_perm` and `Holds.boundTokens` on the records: each record of
`entryParams join args` is `owned 1`, or holds no token and is not `owned`. -/
theorem entryParams_kind {join : Ownership.Join} {args : List (Arg .impure)}
    (hparams : join.params.all (fun param => match join.entry.lookup param.fvarId with
      | some var => paramEntryKind param var
      | none => false) = true) :
    ∀ record ∈ entryParams join args, record.kind = .owned 1 ∨
      record.kind.tokens = 0 ∧ ∀ n, record.kind ≠ .owned n := by
  intro record hrecord
  obtain ⟨⟨param, arg⟩, hmem, rfl⟩ := List.mem_map.mp hrecord
  have hparam := List.all_eq_true.mp hparams param (List.of_mem_zip hmem).1
  cases hlookup : join.entry.lookup param.fvarId with
  | none => simp [hlookup] at hparam
  | some var =>
      simp only [hlookup] at hparam
      simp only [hlookup, Option.getD_some]
      unfold paramEntryKind at hparam
      split at hparam <;> simp_all [Kind.tokens]

/-- `jmp target args` in check mode under `Tracks`, accepted by the checker with `fuel + 1`, with
the values `values` of the arguments in `logical` (`EvalArgs` under `ghostRC`), where the
parameters of the join point `target` have entry kinds that `paramEntryKind` accepts (the
requirement `Rule.entryKind` of a join point other than a `resetjp`): `Holds` holds for the
variables of the site in the domain of the join point with their records in the entry state
(`Tracks.check_jump`), with the tokens `boundTokens` of the entry kinds of the parameters and
`values` in front of the frame. -/
theorem Tracks.check_jump_params {primitives : Primitives} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    {values : List Runtime.Value} (h : Tracks byteOrder state frame cells logical counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false)
    (hentry : ∀ join, ctx.joins.lookup target = some join →
      join.params.all (fun param => match join.entry.lookup param.fvarId with
        | some var => paramEntryKind param var
        | none => false) = true)
    (hargs : EvalArgs (ghostRC (model primitives)) logical args.toList values) :
    ∃ join state', ctx.joins.lookup target = some join ∧
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      Holds (withEntry join.entry ((Ownership.normalize state').filter fun entry =>
          join.domain.contains entry.1))
        (boundTokens (entryParams join args.toList) values ++ frame) cells logical counted := by
  obtain ⟨join, state', hjoin, htransfer, hholds⟩ := h.check_jump hcheck hsearch
  obtain ⟨join', -, hjoin', -, -, -, harity⟩ := checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  have hlength : (entryParams join args.toList).length = args.toList.length := by
    simp [entryParams, harity]
  exact ⟨join, state', hjoin, htransfer, hholds.boundTokens hargs hlength
    (entryParams_kind (hentry join hjoin)) (h.persistent_of_transfer htransfer)⟩

/-- `jmp target args` in check mode under `Tracks` to the join point `join` as in
`Tracks.check_jump_params`, followed by the binding of the parameters of `join` to the values
`values` of the arguments (`bindParams` in `ghostRC (model primitives)` gives `bound`), when no
variable of `state` has the name of a parameter and the parameters have distinct names: the
counted state binds the parameters as well (in `model primitives'`), and `Holds` holds for the
parameters with their entry kinds (`paramRecords`) in front of the variables of the site in the
domain of `join` with their records in the entry state, with the frame `frame`. -/
theorem Tracks.check_jump_bindParams {primitives primitives' : Primitives} {fuel : Nat}
    {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted bound : Runtime.State} {target : FVarId} {args : Array (Arg .impure)}
    {out : Out} {values : List Runtime.Value} {join : Ownership.Join}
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
      some bound) :
    ∃ state' countedBound,
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      CertiLean.bindParams (model primitives') join.params values counted =
        some countedBound ∧
      Holds (paramRecords join.params (entryParams join args.toList) ++
          withEntry join.entry ((Ownership.normalize state').filter fun entry =>
            join.domain.contains entry.1))
        frame cells bound countedBound := by
  obtain ⟨join', state', hjoin', htransfer, hholds⟩ :=
    h.check_jump_params hcheck hsearch (fun other hother => by
      rw [hjoin] at hother
      cases hother
      exact hentry) hargs
  rw [hjoin] at hjoin'
  cases hjoin'
  obtain ⟨join'', -, hjoin'', -, -, -, harity⟩ := checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin''
  cases hjoin''
  have hlength : (entryParams join args.toList).length = join.params.length := by
    simp [entryParams, harity]
  have hkeys : state'.map (·.1) = state.map (·.1) :=
    keys_consumeArgs (consumeArgs_of_transfer htransfer)
  have hfresh' : ∀ entry ∈ withEntry join.entry ((Ownership.normalize state').filter fun entry =>
      join.domain.contains entry.1), ∀ param ∈ join.params,
      entry.1.name ≠ param.fvarId.name := by
    intro entry hmem param hparam
    obtain ⟨⟨x, var⟩, hsite, rfl⟩ := List.mem_map.mp hmem
    have hin : x ∈ state.map (·.1) := by
      rw [← hkeys, ← keys_normalize state']
      exact List.mem_map_of_mem (f := (·.1)) (List.mem_filter.mp hsite).1
    exact hfresh x hin param hparam
  obtain ⟨countedBound, hcounted, hbound⟩ :=
    Holds.bindParams (primitives' := primitives') hholds hlength hfresh' hnodup hbind
  exact ⟨state', countedBound, htransfer, hcounted, hbound⟩

/-! ## The caller's side of a call -/

/-- The caller's side of a call accepted by the checker under `Tracks` (`Holds.call`, and
`call` keeps `Values`). -/
theorem Tracks.call {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {flags : List Bool}
    {args : List (Arg .impure)} (hcall : Ownership.call state flags args = .ok state') :
    Tracks byteOrder state' (argTokens logical state (callOwnedArgs flags args) ++ frame) cells
      logical counted :=
  ⟨h.toHolds.call hcall, h.values.consumeArgs (consumeArgs_of_call hcall)⟩

end CertiLean.Source.Ownership.Invariant
