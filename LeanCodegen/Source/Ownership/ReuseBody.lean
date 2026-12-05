/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Ownership.ReuseArms
import LeanCodegen.Source.Ownership.Values

/-!
# The reuse switch in the body of a `resetjp`: reuse against allocation

After mixed arms of the `isShared` switch (`Exec.resetSwitch_mixed`) the counted run enters the
`resetjp` with its token `t` bound to the reuse cell `.heap cell` and its flag to `0`, and the
logical run with `t` bound to `◾` and the flag to `1`; the states are related outside the dead
names (`RelOutside`). The reuse switch `cases f` in the body of the `resetjp` then takes the fast
arm `(setTag t)? (oset t[i] := v)*; jmp r t` in the counted run, which stores into the cell, and
the slow arm `let a := ctor …; (sset a | uset a)*; jmp r a` in the logical run, which allocates
at `logical.next`.

* The renaming. `Runtime.reuseRename cell next` sends the logical allocation at `next` to `cell`,
  moves the addresses above `next` down by one and keeps those below. It fixes every value whose
  heap address is below `next` (`Runtime.Value.rename_reuseRename_of_below`).
* The relation after the pair. `RelRenamedOutside rename dead` is `RelRenamed rename` on the
  locals outside the names `dead`. `RelOutside.reuse_allocate`: from `RelOutside dead` and
  addresses below `logical.next` (`BelowNext`), the stores into the cell (`CellStores`) and the
  allocation of the logical run (`Allocation`), the states are related by
  `RelRenamedOutside (reuseRename cell logical.next) dead` when the stored cell is, up to its
  count, the allocated object.
* The arms. `Exec.storedFields_cellStores`: a run of the fast arm in `Runtime.model` is
  `CellStores` followed by the jump. `Exec.storedScalars_allocation`: a run of the slow arm in
  `logicalModel` is an `Allocation` followed by the jump. `Exec.reuseSwitch_reuse_allocate`
  combines them for a switch that `reuseSwitchOf?` accepts, with the relation of
  `RelOutside.reuse_allocate` at the entry of the target.
* Scalar stores in both runs, as in the slow arm when both runs take it. `SameCellStore`: the
  same store into the cell at `address` in both states, of which `uset` and `sset` are
  instances (`SameCellStore.usizeSet`, `SameCellStore.scalarSet`). `Tracks.sameCellStore`: it
  keeps `Tracks`, when no slot record of the checker state has an origin that reads
  `.heap address` (`Tracks.usizeSet`, `Tracks.scalarSet` for the two stores);
  `Values.slot_lt_next`: every slot record has an origin that reads an address below the
  counted `next`, so that `Values.slots_ne_of_next_le` gives that condition for an
  address at or above `next`, such as that of a fresh allocation. Carrying it through the
  allocation of the slow arm is not covered. The checker itself continues after `uset` and
  `sset` from the state with every slot record forgotten (`State.forgetSlots`), and
  `Tracks.sameCellStore_forgetSlots` keeps `Tracks` for that state with no condition on the
  slot records (`Holds.forgetSlots`, from `tokensOf_forgetSlots`;
  `Tracks.usizeSet_forgetSlots` for the `uset` store).
-/

namespace LeanCodegen.Runtime

/-! ### The renaming of the reuse -/

/-- The renaming of the reuse of `cell` for the allocation at `next`: `next` goes to `cell`, the
addresses above `next` go down by one and those below `next` are kept. -/
def reuseRename (cell next address : Address) : Address :=
  if address = next then cell else if next < address then address - 1 else address

/-- `reuseRename` keeps the addresses below `next`. -/
theorem reuseRename_of_lt {cell next address : Address} (h : address < next) :
    reuseRename cell next address = address := by
  have h₁ : address ≠ next := Nat.ne_of_lt h
  have h₂ : ¬ next < address := Nat.lt_asymm h
  simp only [reuseRename, h₁, h₂, ↓reduceIte]

/-- `reuseRename` sends `next` to `cell`. -/
@[simp] theorem reuseRename_self (cell next : Address) : reuseRename cell next next = cell := by
  simp [reuseRename]

/-- `reuseRename` sends `next + 1 + k` to `next + k`. -/
theorem reuseRename_add_one (cell next k : Address) :
    reuseRename cell next (next + 1 + k) = next + k := by
  have h₂ : next < next + 1 + k :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self next) (Nat.le_add_right _ k)
  have h₁ : next + 1 + k ≠ next := Nat.ne_of_gt h₂
  simp only [reuseRename, h₁, h₂, ↓reduceIte]
  rw [Nat.add_right_comm, Nat.add_sub_cancel]

/-- Every heap address in `value` is below `next`. -/
def Value.Below (next : Address) (value : Value) : Prop :=
  ∀ address, value = .heap address → address < next

/-- A renaming that fixes the heap address of a value fixes the value. -/
theorem Value.rename_eq_self {rename : Address → Address} {value : Value}
    (h : ∀ address, value = .heap address → rename address = address) :
    value.rename rename = value := by
  cases value with
  | heap address => simp [Value.rename, h address rfl]
  | _ => rfl

/-- `reuseRename cell next` fixes a value below `next`. -/
theorem Value.rename_reuseRename_of_below {cell next : Address} {value : Value}
    (h : value.Below next) : value.rename (reuseRename cell next) = value :=
  Value.rename_eq_self fun address haddress => reuseRename_of_lt (h address haddress)

/-- A renaming that fixes every value of a list fixes the list. -/
theorem Value.map_rename_eq_self {rename : Address → Address} :
    ∀ {values : List Value}, (∀ value ∈ values, value.rename rename = value) →
      values.map (Value.rename rename) = values
  | [], _ => rfl
  | value :: values, h => by
    rw [List.map_cons, h value (by simp),
      Value.map_rename_eq_self fun other hother => h other (by simp [hother])]

/-- A renaming that fixes the synchronous children of a payload fixes the payload. -/
theorem Payload.rename_eq_self {rename : Address → Address} {payload : Payload}
    {children : List Value} (hchildren : payload.synchronousChildren? = some children)
    (hfixed : ∀ value ∈ children, value.rename rename = value) :
    payload.rename rename = payload := by
  cases payload with
  | constructor objectFields usizeFields scalarBytes =>
    simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
    subst hchildren
    simp only [Payload.rename, Value.map_rename_eq_self hfixed]
  | closure function arity fixedArgs =>
    simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
    subst hchildren
    simp only [Payload.rename, Value.map_rename_eq_self hfixed]
  | array size capacity elements =>
    simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
    subst hchildren
    simp only [Payload.rename, Value.map_rename_eq_self hfixed]
  | thunk value closureValue =>
    simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
    subst hchildren
    cases value <;> cases closureValue <;> simp_all [Payload.rename]
  | ref value =>
    simp only [Payload.synchronousChildren?, Option.some.injEq] at hchildren
    subst hchildren
    simp [Payload.rename, hfixed value (by simp)]
  | promise | task | external | structArray | reserved =>
    simp [Payload.synchronousChildren?] at hchildren
  | scalarArray | string | mpz => rfl

/-- A renaming that fixes the synchronous children of an object fixes the object. -/
theorem HeapObject.rename_eq_self {rename : Address → Address} {object : HeapObject}
    {children : List Value} (hchildren : object.payload.synchronousChildren? = some children)
    (hfixed : ∀ value ∈ children, value.rename rename = value) :
    object.rename rename = object := by
  simp [HeapObject.rename, Payload.rename_eq_self hchildren hfixed]

/-- The stores into a reuse cell keep the locals, `next` and every other object. -/
theorem CellStores.frame {cell : Address} {state final : State}
    (hstores : CellStores cell state final) :
    final.locals = state.locals ∧ final.next = state.next ∧
      ∀ address, address ≠ cell → final.heap address = state.heap address := by
  induction hstores with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | setTag hfirst _ ih =>
      obtain ⟨hlocals, hnext, hother⟩ := ih
      cases hfirst with
      | constructor _ _ =>
          refine ⟨hlocals, hnext, fun address haddress => ?_⟩
          rw [hother address haddress]
          exact Heap.insert_other _ _ _ _ haddress
  | objectSet hfirst _ ih =>
      obtain ⟨hlocals, hnext, hother⟩ := ih
      cases hfirst with
      | constructor _ _ _ _ =>
          refine ⟨hlocals, hnext, fun address haddress => ?_⟩
          rw [hother address haddress]
          exact Heap.insert_other _ _ _ _ haddress

end LeanCodegen.Runtime

namespace LeanCodegen.Source.Ownership.Invariant

open Lean (FVarId Name)
open LeanCodegen.Runtime

/-! ### The relation after the reuse and the allocation -/

/-- `RelRenamed rename` outside the names `dead`: the counted locals whose names are not in
`dead` are the logical locals renamed; each counted object at `address` is, up to its count, the
renamed logical object at an address that `rename` sends to `address`; and the allocations
correspond, `rename (logical.next + k) = counted.next + k`. -/
structure RelRenamedOutside (rename : Address → Address) (dead : List Name)
    (logical counted : Runtime.State) : Prop where
  locals : ∀ y : FVarId, y.name ∉ dead →
    counted.read y = (logical.read y).map (Runtime.Value.rename rename)
  objects : ∀ address object, counted.heap address = some object →
    ∃ source references, rename source = address ∧
      (logical.heap source).map (HeapObject.rename rename) = some (object.withReferences references)
  next : ∀ k, rename (logical.next + k) = counted.next + k

/-- `RelRenamedOutside` is preserved when a variable is bound to a logical value and to its
renaming. -/
theorem RelRenamedOutside.write {rename : Address → Address} {dead : List Name}
    {logical counted : Runtime.State} (hrel : RelRenamedOutside rename dead logical counted)
    (fvarId : FVarId) (value : Runtime.Value) :
    RelRenamedOutside rename dead (logical.write fvarId value)
      (counted.write fvarId (value.rename rename)) where
  locals candidate hcandidate := by
    by_cases hname : candidate.name = fvarId.name
    · simp [Runtime.State.read, Runtime.State.write, hname]
    · simpa [Runtime.State.read, Runtime.State.write, hname] using
        hrel.locals candidate hcandidate
  objects := hrel.objects
  next := hrel.next

/-- The logical run allocates `object` at `logical.next` and changes no other object and no
local outside the names `dead`. -/
structure Allocation (dead : List Name) (logical logical' : Runtime.State)
    (object : HeapObject) : Prop where
  lookup : logical'.heap logical.next = some object
  other : ∀ address, address ≠ logical.next → logical'.heap address = logical.heap address
  next : logical'.next = logical.next + 1
  read : ∀ y : FVarId, y.name ∉ dead → logical'.read y = logical.read y

/-- An `Allocation` passes to more dead names. -/
theorem Allocation.mono {dead dead' : List Name} {logical logical' : Runtime.State}
    {object : HeapObject} (halloc : Allocation dead logical logical' object)
    (hdead : ∀ name ∈ dead, name ∈ dead') : Allocation dead' logical logical' object :=
  ⟨halloc.lookup, halloc.other, halloc.next,
    fun y hy => halloc.read y fun hmem => hy (hdead _ hmem)⟩

/-- `State.allocate` is an `Allocation`. -/
theorem Allocation.allocate (dead : List Name) (logical : Runtime.State) (object : HeapObject) :
    Allocation dead logical (logical.allocate object).1 object where
  lookup := Heap.insert_self _ _ _
  other _ haddress := Heap.insert_other _ _ _ _ haddress
  next := rfl
  read _ _ := rfl

/-- An `Allocation` passes to the write of a dead name. -/
theorem Allocation.write {dead : List Name} {logical logical' : Runtime.State}
    {object : HeapObject} (halloc : Allocation dead logical logical' object) {fvarId : FVarId}
    (hdead : fvarId.name ∈ dead) (value : Runtime.Value) :
    Allocation dead logical (logical'.write fvarId value) object where
  lookup := halloc.lookup
  other := halloc.other
  next := halloc.next
  read y hy := by
    have hne : y.name ≠ fvarId.name := fun h => hy (h ▸ hdead)
    rw [Runtime.State.read_write_of_name_ne _ _ _ _ hne]
    exact halloc.read y hy

/-- An `Allocation` passes to a replacement of the allocated object. -/
theorem Allocation.replaceObject {dead : List Name} {logical logical' : Runtime.State}
    {object : HeapObject} (halloc : Allocation dead logical logical' object)
    (object' : HeapObject) :
    Allocation dead logical (logical'.replaceObject logical.next object') object' where
  lookup := Heap.insert_self _ _ _
  other address haddress := by
    rw [← halloc.other address haddress]
    exact Heap.insert_other _ _ _ _ haddress
  next := halloc.next
  read := halloc.read

/-- Every heap address of the logical state is below `logical.next`: the objects, their
synchronous children and the locals outside the names `dead`. -/
structure BelowNext (dead : List Name) (logical : Runtime.State) : Prop where
  heap : logical.HeapBelowNext
  children : ∀ address object, logical.heap address = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, value.Below logical.next
  locals : ∀ (y : FVarId) value, y.name ∉ dead → logical.read y = some value →
    value.Below logical.next

/-- The relation after the reuse switch in the body of a `resetjp` with the fast arm in the
counted run and the slow arm in the logical run. The counted stores into `cell` give `reused`
(`CellStores`); the logical run allocates `allocated` at `logical.next` (`Allocation`), whose
synchronous children are below `logical.next`. When `allocated` is `reused` up to its count, the
states are related outside `dead` up to `reuseRename cell logical.next`. -/
theorem RelOutside.reuse_allocate {dead : List Name}
    {logical logical' counted counted' : Runtime.State} {cell : Address}
    {reused allocated : HeapObject} (hrel : RelOutside dead logical counted)
    (hbelow : BelowNext dead logical) (hstores : CellStores cell counted counted')
    (hreused : counted'.heap cell = some reused)
    (halloc : Allocation dead logical logical' allocated)
    (hfields : ∃ children, allocated.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, value.Below logical.next)
    (hmatch : ∃ references, allocated = reused.withReferences references) :
    RelRenamedOutside (reuseRename cell logical.next) dead logical' counted' := by
  obtain ⟨hlocals, hnext, hother⟩ := hstores.frame
  refine ⟨fun y hy => ?_, fun address object hlookup => ?_, fun k => ?_⟩
  · change counted'.locals y = _
    rw [hlocals, halloc.read y hy]
    change counted.read y = _
    rw [hrel.read y hy]
    cases hread : logical.read y with
    | none => rfl
    | some value =>
      simp [Value.rename_reuseRename_of_below (hbelow.locals y value hy hread)]
  · by_cases hcell : address = cell
    · subst hcell
      rw [hreused] at hlookup
      cases hlookup
      obtain ⟨children, hchildren, hfixed⟩ := hfields
      obtain ⟨references, rfl⟩ := hmatch
      refine ⟨logical.next, references, reuseRename_self _ _, ?_⟩
      rw [halloc.lookup, Option.map_some,
        HeapObject.rename_eq_self hchildren fun value hvalue =>
          Value.rename_reuseRename_of_below (hfixed value hvalue)]
    · rw [hother address hcell] at hlookup
      obtain ⟨references, hlogical⟩ := hrel.objects address object hlookup
      have hlt := hbelow.heap address _ hlogical
      obtain ⟨children, hchildren, hfixed⟩ := hbelow.children address _ hlogical
      refine ⟨address, references, reuseRename_of_lt hlt, ?_⟩
      rw [halloc.other address (Nat.ne_of_lt hlt), hlogical, Option.map_some,
        HeapObject.rename_eq_self hchildren fun value hvalue =>
          Value.rename_reuseRename_of_below (hfixed value hvalue)]
  · rw [halloc.next, hnext, ← hrel.next]
    exact reuseRename_add_one _ _ _

end LeanCodegen.Source.Ownership.Invariant

/-! ### The arms of the reuse switch -/

namespace LeanCodegen.Runtime

/-- Setting a machine-word scalar field keeps the header. -/
theorem HeapObject.withUSizeField_header (object : HeapObject) (index : Nat) (value : UInt64) :
    (object.withUSizeField index value).header = object.header := by
  unfold HeapObject.withUSizeField
  split <;> rfl

/-- Setting a machine-word scalar field keeps the synchronous children. -/
theorem HeapObject.withUSizeField_synchronousChildren? (object : HeapObject) (index : Nat)
    (value : UInt64) :
    (object.withUSizeField index value).payload.synchronousChildren? =
      object.payload.synchronousChildren? := by
  unfold HeapObject.withUSizeField
  split <;> simp_all [Payload.synchronousChildren?]

/-- Setting scalar bytes keeps the header. -/
theorem HeapObject.withScalarBytes_header (object : HeapObject) (offset : Nat)
    (bytes : List UInt8) : (object.withScalarBytes offset bytes).header = object.header := by
  unfold HeapObject.withScalarBytes
  split <;> rfl

/-- Setting scalar bytes keeps the synchronous children. -/
theorem HeapObject.withScalarBytes_synchronousChildren? (object : HeapObject) (offset : Nat)
    (bytes : List UInt8) :
    (object.withScalarBytes offset bytes).payload.synchronousChildren? =
      object.payload.synchronousChildren? := by
  unfold HeapObject.withScalarBytes
  split <;> simp_all [Payload.synchronousChildren?]

/-- The stores into a reuse cell keep an object at the cell. -/
theorem CellStores.lookup {cell : Address} {state final : State}
    (hstores : CellStores cell state final) {object : HeapObject}
    (hlookup : state.heap cell = some object) : ∃ object', final.heap cell = some object' := by
  induction hstores generalizing object with
  | nil => exact ⟨object, hlookup⟩
  | setTag hfirst _ ih =>
      cases hfirst with
      | constructor _ _ => exact ih (Heap.insert_self _ _ _)
  | objectSet hfirst _ ih =>
      cases hfirst with
      | constructor _ _ _ _ => exact ih (Heap.insert_self _ _ _)

/-- An object store keeps the locals. -/
theorem ObjectSet.locals {target value : Value} {index : Nat} {state state' : State}
    (h : ObjectSet target index value state state') : state'.locals = state.locals := by
  cases h
  rfl

/-- A tag store keeps the locals. -/
theorem SetTag.locals {target : Value} {tag : Nat} {state state' : State}
    (h : SetTag target tag state state') : state'.locals = state.locals := by
  cases h
  rfl

end LeanCodegen.Runtime

namespace LeanCodegen.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- Inversion of `storedFields`: an object store into `t` followed by more stores, or the jump
`jmp r t`. -/
theorem storedFields_succ_eq_some {t r : FVarId} {fuel : Nat} {code : Code .impure}
    {stores : List (Nat × Arg .impure)} (h : storedFields t (fuel + 1) code = some (stores, r)) :
    (∃ i v next stores', code = .oset t i v next ∧ storedFields t fuel next = some (stores', r) ∧
      stores = (i, v) :: stores') ∨
    (∃ args, code = .jmp r args ∧ args.toList = [.fvar t] ∧ stores = []) := by
  unfold storedFields at h
  split at h
  next heq => exact absurd heq (Nat.succ_ne_zero fuel)
  next fuel' t' i v next _ heq =>
    obtain rfl : fuel' = fuel := (Nat.succ.inj heq).symm
    split at h
    next ht =>
      obtain rfl := eq_of_beq ht
      obtain ⟨⟨stores', r'⟩, hrest, hpair⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      exact Or.inl ⟨i, v, next, stores', rfl, hrest, rfl⟩
    next => cases h
  next r' args _ =>
    split at h
    next hargs =>
      cases h
      exact Or.inr ⟨args, rfl, by simpa using hargs, rfl⟩
    next => cases h
  next => cases h

/-- Inversion of `storedScalars`: a scalar or machine-word store into `a` followed by more
stores, or the jump `jmp r a`. -/
theorem storedScalars_succ_eq_some {a r : FVarId} {fuel : Nat} {code : Code .impure}
    {ys : List (Option Slot × FVarId)} (h : storedScalars a (fuel + 1) code = some (ys, r)) :
    (∃ i offset y type next ys', code = .sset a i offset y type next ∧
      storedScalars a fuel next = some (ys', r) ∧
      ys = ((scalarTypeName? type).map (Slot.scalar i offset), y) :: ys') ∨
    (∃ i y next ys', code = .uset a i y next ∧ storedScalars a fuel next = some (ys', r) ∧
      ys = (some (.usize i), y) :: ys') ∨
    (∃ args, code = .jmp r args ∧ args.toList = [.fvar a] ∧ ys = []) := by
  unfold storedScalars at h
  split at h
  next heq => exact absurd heq (Nat.succ_ne_zero fuel)
  next fuel' a' i offset y type next _ heq =>
    obtain rfl : fuel' = fuel := (Nat.succ.inj heq).symm
    split at h
    next ha =>
      obtain rfl := eq_of_beq ha
      obtain ⟨⟨ys', r'⟩, hrest, hpair⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      exact Or.inl ⟨i, offset, y, type, next, ys', rfl, hrest, rfl⟩
    next => cases h
  next fuel' a' i y next _ heq =>
    obtain rfl : fuel' = fuel := (Nat.succ.inj heq).symm
    split at h
    next ha =>
      obtain rfl := eq_of_beq ha
      obtain ⟨⟨ys', r'⟩, hrest, hpair⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      exact Or.inr (Or.inl ⟨i, y, next, ys', rfl, hrest, rfl⟩)
    next => cases h
  next r' args _ =>
    split at h
    next hargs =>
      cases h
      exact Or.inr (Or.inr ⟨args, rfl, by simpa using hargs, rfl⟩)
    next => cases h
  next => cases h

/-- Inversion of `reuseSwitchOf?`: two constructor alternatives with the indices `0` and `1`;
the first is the fast arm, `storedFields` after an optional `setTag t`, and the second the slow
arm `let a := ctor info args`, followed by `storedScalars`, with the same target. -/
theorem reuseSwitchOf?_eq_some {fuel : Nat} {t : FVarId} {alts : List (Alt .impure)}
    {sw : ReuseSwitch} (h : reuseSwitchOf? fuel t alts = some sw) :
    ∃ (fastInfo slowInfo : CtorInfo) (fast next : Code .impure) (args : Array (Arg .impure)),
      alts = [.ctorAlt fastInfo fast, .ctorAlt slowInfo (.let sw.alloc next)] ∧
      fastInfo.cidx = 0 ∧ slowInfo.cidx = 1 ∧
      ((∃ tag code, fast = .setTag t tag code ∧ sw.tag? = some tag ∧
          storedFields t fuel code = some (sw.stores, sw.target)) ∨
        (sw.tag? = none ∧ storedFields t fuel fast = some (sw.stores, sw.target))) ∧
      sw.alloc.value = .ctor sw.info args ∧ sw.args = args.toList ∧
      storedScalars sw.alloc.fvarId fuel next = some (sw.scalars, sw.target) := by
  unfold reuseSwitchOf? at h
  split at h
  next fastInfo fast _ slowInfo slow _ =>
    simp only at h
    split at h
    next tag? stores target alloc next hfast =>
      split at h
      next info args _ hvalue =>
        split at h
        next scalars target' hscalars =>
          split at h
          next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨hfastCidx, hslowCidx⟩, rfl⟩ := hcond
            cases h
            refine ⟨fastInfo, slowInfo, fast, next, args, rfl, hfastCidx, hslowCidx, ?_, hvalue,
              rfl, hscalars⟩
            split at hfast
            next t' cidx code _ =>
              split at hfast
              next ht =>
                obtain rfl := eq_of_beq ht
                obtain ⟨⟨stores', target''⟩, hrest, hpair⟩ := Option.map_eq_some_iff.mp hfast
                simp only [Prod.mk.injEq] at hpair
                obtain ⟨rfl, rfl, rfl⟩ := hpair
                exact Or.inl ⟨cidx, code, rfl, rfl, hrest⟩
              next => cases hfast
            next =>
              obtain ⟨⟨stores', target''⟩, hrest, hpair⟩ := Option.map_eq_some_iff.mp hfast
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl, rfl⟩ := hpair
              exact Or.inr ⟨rfl, hrest⟩
          next => cases h
        next => cases h
      next => cases h
    next => cases h
  next => cases h

end LeanCodegen.Source.Ownership

namespace LeanCodegen

open Lean Lean.Compiler.LCNF Source.Ownership Source.Ownership.Invariant LeanCodegen.Runtime

/-- A run of the fast arm `(oset t[i] := v)*; jmp r t` of the reuse switch (`storedFields`) in
`Runtime.model`, with `t` bound to `.heap cell`, stores into `cell` (`CellStores`) and
continues with the body of `r` with its parameters bound to `.heap cell`. -/
theorem Exec.storedFields_cellStores {primitives : Runtime.Primitives} {joins : JoinEnv}
    {t r : FVarId} {cell : Address} :
    ∀ {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
      {state : Runtime.State} {result : ExecResult (Runtime.model primitives)},
      storedFields t fuel code = some (stores, r) →
      state.read t = some (.heap cell) →
      Exec (Runtime.model primitives) joins state code result →
      ∃ (stored : Runtime.State) (decl : FunDecl .impure) (atEntry : Runtime.State),
        CellStores cell state stored ∧ joins r = some decl ∧
        bindParams (Runtime.model primitives) decl.params.toList [.heap cell] stored =
          some atEntry ∧
        Exec (Runtime.model primitives) joins atEntry decl.value result
  | 0, _, _, _, _, hparse, _, _ => by simp [storedFields] at hparse
  | fuel + 1, _, _, state, _, hparse, ht, hexec => by
    rcases storedFields_succ_eq_some hparse with
      ⟨i, v, next, stores', rfl, hrest, rfl⟩ | ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨object, _, middle, hobject, _, hset, hnext⟩ :=
        (Exec.objectSet_iff _ _ _ _ _ _ _ _).mp hexec
      change state.read t = _ at hobject
      rw [ht] at hobject
      obtain rfl := Option.some.inj hobject
      change ObjectSet _ _ _ state middle at hset
      have ht' : middle.read t = some (.heap cell) := by
        change middle.locals t = _
        rw [ObjectSet.locals hset]
        exact ht
      obtain ⟨stored, decl, atEntry, hstores, hjoin, hbind, hbody⟩ :=
        Exec.storedFields_cellStores hrest ht' hnext
      exact ⟨stored, decl, atEntry, .objectSet hset hstores, hjoin, hbind, hbody⟩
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
          exact ⟨state, decl, atEntry, .nil state, hjoin, hbind, hbody⟩

/-- A run of the scalar stores `(sset a | uset a)*; jmp r a` of the slow arm of the reuse switch
(`storedScalars`) in `logicalModel`, from an `Allocation` of `object` with `a` bound to
`.heap logical.next`, is an `Allocation` of an object with the header and the synchronous
children of `object`, and continues with the body of `r` with its parameters bound to
`.heap logical.next`. -/
theorem Exec.storedScalars_allocation {primitives : Runtime.Primitives} {joins : JoinEnv}
    {a r : FVarId} {dead : List Name} {logical : Runtime.State} :
    ∀ {fuel : Nat} {code : Code .impure} {ys : List (Option Slot × FVarId)}
      {state : Runtime.State} {object : HeapObject}
      {result : ExecResult (logicalModel primitives)},
      storedScalars a fuel code = some (ys, r) →
      Allocation dead logical state object →
      state.read a = some (.heap logical.next) →
      Exec (logicalModel primitives) joins state code result →
      ∃ (stored : Runtime.State) (object' : HeapObject) (decl : FunDecl .impure)
        (atEntry : Runtime.State),
        Allocation dead logical stored object' ∧ object'.header = object.header ∧
        object'.payload.synchronousChildren? = object.payload.synchronousChildren? ∧
        joins r = some decl ∧
        bindParams (logicalModel primitives) decl.params.toList [.heap logical.next] stored =
          some atEntry ∧
        Exec (logicalModel primitives) joins atEntry decl.value result
  | 0, _, _, _, _, _, hparse, _, _, _ => by simp [storedScalars] at hparse
  | fuel + 1, _, _, state, object, _, hparse, halloc, ha, hexec => by
    rcases storedScalars_succ_eq_some hparse with
      ⟨i, offset, y, type, next, ys', rfl, hrest, rfl⟩ | ⟨i, y, next, ys', rfl, hrest, rfl⟩ |
        ⟨args, rfl, hargs, rfl⟩
    · obtain ⟨target, _, middle, htarget, _, hset, hnext⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      change state.read a = _ at htarget
      rw [ha] at htarget
      obtain rfl := Option.some.inj htarget
      change ScalarSet _ _ _ _ _ _ state middle at hset
      cases hset with
      | constructor hlookup _ _ _ _ _ =>
        rw [halloc.lookup] at hlookup
        obtain rfl := Option.some.inj hlookup
        obtain ⟨stored, object', decl, atEntry, halloc', hheader, hchildren, hjoin, hbind,
          hbody⟩ := Exec.storedScalars_allocation hrest (halloc.replaceObject _) ha hnext
        exact ⟨stored, object', decl, atEntry, halloc',
          hheader.trans (HeapObject.withScalarBytes_header _ _ _),
          hchildren.trans (HeapObject.withScalarBytes_synchronousChildren? _ _ _),
          hjoin, hbind, hbody⟩
    · obtain ⟨target, _, middle, htarget, _, hset, hnext⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp hexec
      change state.read a = _ at htarget
      rw [ha] at htarget
      obtain rfl := Option.some.inj htarget
      change USizeSet _ _ _ state middle at hset
      cases hset with
      | constructor hlookup _ _ _ =>
        rw [halloc.lookup] at hlookup
        obtain rfl := Option.some.inj hlookup
        obtain ⟨stored, object', decl, atEntry, halloc', hheader, hchildren, hjoin, hbind,
          hbody⟩ := Exec.storedScalars_allocation hrest (halloc.replaceObject _) ha hnext
        exact ⟨stored, object', decl, atEntry, halloc',
          hheader.trans (HeapObject.withUSizeField_header _ _ _),
          hchildren.trans (HeapObject.withUSizeField_synchronousChildren? _ _ _),
          hjoin, hbind, hbody⟩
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
          exact ⟨state, object, decl, atEntry, halloc, rfl, rfl, hjoin, hbind, hbody⟩

/-- An argument evaluates to the erased value or to the value of its variable. -/
theorem EvalArg.erased_or_fvar {rt : RuntimeModel} {state : rt.State} {arg : Arg .impure}
    {value : rt.Value} (h : EvalArg rt state arg value) :
    (arg = .erased ∧ value = rt.erased) ∨ ∃ y, arg = .fvar y ∧ rt.read state y = some value := by
  cases h with
  | erased => exact Or.inl ⟨rfl, rfl⟩
  | fvar hread => exact Or.inr ⟨_, rfl, hread⟩

/-- `bindParams` with one value binds one parameter. -/
theorem bindParams_eq_some_singleton {rt : RuntimeModel} {params : List (Param .impure)}
    {value : rt.Value} {state state' : rt.State}
    (h : bindParams rt params [value] state = some state') :
    ∃ param, params = [param] ∧ state' = rt.write state param.fvarId value := by
  match params, h with
  | [], h => simp [bindParams] at h
  | [param], h =>
    simp only [bindParams, Option.some.injEq] at h
    exact ⟨param, rfl, h.symm⟩
  | _ :: _ :: _, h => simp [bindParams] at h

/-- A run of the reuse switch `cases f` (`reuseSwitchOf?` on the token `t`) in `Runtime.model`
with `f` bound to `0` and `t` to `.heap cell` takes the fast arm: it stores into `cell`
(`CellStores`) and continues with the body of the target with its parameters bound to
`.heap cell`. -/
theorem Exec.reuseSwitch_fast {primitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {cell : Address}
    {state : Runtime.State} {result : ExecResult (Runtime.model primitives)}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hflag : state.read cases.discr = some (.scalar (.uint8 0)))
    (ht : state.read t = some (.heap cell))
    (hexec : Exec (Runtime.model primitives) joins state (.cases cases) result) :
    ∃ (stored : Runtime.State) (decl : FunDecl .impure) (atEntry : Runtime.State),
      CellStores cell state stored ∧ joins sw.target = some decl ∧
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
  change some _ = some _ at htag
  obtain rfl := Option.some.inj htag
  rw [halts] at hselect
  have hsel : selectAlt? 0
      [Alt.ctorAlt fastInfo fast, Alt.ctorAlt slowInfo (.let sw.alloc next)] = some fast := by
    simp [selectAlt?, findCtorBody?, hfastCidx]
  obtain rfl := Option.some.inj (hselect.symm.trans hsel)
  rcases hfast with ⟨tag, code, rfl, -, hcode⟩ | ⟨-, hfast⟩
  · obtain ⟨object, middle, hobject, hset, hnext⟩ := (Exec.setTag_iff _ _ _ _ _ _ _).mp hbody
    change state.read t = _ at hobject
    rw [ht] at hobject
    obtain rfl := Option.some.inj hobject
    change SetTag _ _ state middle at hset
    have ht' : middle.read t = some (.heap cell) := by
      change middle.locals t = _
      rw [SetTag.locals hset]
      exact ht
    obtain ⟨stored, decl, atEntry, hstores, hjoin, hbind, hbody⟩ :=
      Exec.storedFields_cellStores hcode ht' hnext
    exact ⟨stored, decl, atEntry, .setTag hset hstores, hjoin, hbind, hbody⟩
  · exact Exec.storedFields_cellStores hfast ht hbody

/-- A run of the reuse switch `cases f` (`reuseSwitchOf?`) in `logicalModel` with `f` bound to
`1` and a constructor with a runtime field takes the slow arm: it evaluates the arguments to
`values`, allocates at `state.next` an object with the header of the initial constructor
object and the synchronous children `values` (`Allocation` outside the name of the allocated
variable), and continues with the body of the target with its parameters bound to
`.heap state.next`. -/
theorem Exec.reuseSwitch_slow {primitives : Runtime.Primitives} {joins : JoinEnv} {fuel : Nat}
    {t : FVarId} {cases : Cases .impure} {sw : ReuseSwitch} {state : Runtime.State}
    {result : ExecResult (logicalModel primitives)}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hflag : state.read cases.discr = some (.scalar (.uint8 1)))
    (hreference : sw.info.isScalar = false)
    (hexec : Exec (logicalModel primitives) joins state (.cases cases) result) :
    ∃ (values : List Runtime.Value) (stored : Runtime.State) (allocated : HeapObject)
      (decl : FunDecl .impure) (atEntry : Runtime.State),
      EvalArgs (logicalModel primitives) state sw.args values ∧
      Allocation [sw.alloc.fvarId.name] state stored allocated ∧
      allocated.header = (HeapObject.initialConstructor sw.info values).header ∧
      allocated.payload.synchronousChildren? = some values ∧
      joins sw.target = some decl ∧
      bindParams (logicalModel primitives) decl.params.toList [.heap state.next] stored =
        some atEntry ∧
      Exec (logicalModel primitives) joins atEntry decl.value result := by
  obtain ⟨fastInfo, slowInfo, fast, next, args, halts, hfastCidx, hslowCidx, -, hvalue, hargs,
    hscalars⟩ := reuseSwitchOf?_eq_some hswitch
  obtain ⟨discr, tag, body, hdiscr, htag, hselect, hbody⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp hexec
  change state.read cases.discr = _ at hdiscr
  rw [hflag] at hdiscr
  obtain rfl := Option.some.inj hdiscr
  change some _ = some _ at htag
  obtain rfl := Option.some.inj htag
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
  have halloc := (Allocation.allocate [sw.alloc.fvarId.name] state
    (HeapObject.initialConstructor sw.info values)).write (List.mem_singleton_self _)
      (.heap state.next)
  have ha : (State.write (state.allocate (HeapObject.initialConstructor sw.info values)).1
      sw.alloc.fvarId (.heap state.next)).read sw.alloc.fvarId = some (.heap state.next) := by
    simp [State.read, State.write]
  obtain ⟨stored, allocated, decl, atEntry, halloc', hheader, hchildren, hjoin, hbind, hbody⟩ :=
    Exec.storedScalars_allocation hscalars halloc ha hnext
  exact ⟨values, stored, allocated, decl, atEntry, hargs ▸ hevals, halloc', hheader, hchildren,
    hjoin, hbind, hbody⟩

/-- The arguments of a constructor in the logical run evaluate to values below `logical.next`
when no argument variable has a name in `dead`. -/
theorem Source.Ownership.Invariant.BelowNext.evalArgs {primitives : Runtime.Primitives}
    {dead : List Name} {logical : Runtime.State} (hbelow : BelowNext dead logical) :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (logicalModel primitives) logical args values →
      (∀ y, Arg.fvar y ∈ args → y.name ∉ dead) → ∀ value ∈ values, value.Below logical.next
  | _, _, .nil, _, _, hvalue => absurd hvalue List.not_mem_nil
  | _, _, .cons hfirst hrest, hargs, value, hvalue => by
    rcases List.mem_cons.mp hvalue with rfl | hvalue
    · rcases EvalArg.erased_or_fvar hfirst with ⟨rfl, rfl⟩ | ⟨y, rfl, hread⟩
      · intro address haddress
        cases haddress
      · exact hbelow.locals y _ (hargs y (List.mem_cons_self ..)) hread
    · exact hbelow.evalArgs hrest (fun y hy => hargs y (List.mem_cons_of_mem _ hy)) value hvalue

/-- The relation after the reuse switch `cases f` (`reuseSwitchOf?` on the token `t`) in the body
of a `resetjp`, with the fast arm in the counted run (`f` bound to `0`, `t` to `.heap cell`) and
the slow arm in the logical run (`f` bound to `1`). From `RelOutside dead` and `BelowNext dead`
on the logical state, when the allocated variable is dead, no argument of the constructor is
dead and the constructor has a runtime field, the counted run stores into `cell`
(`CellStores`, giving `reused`) and the logical run allocates `allocated` at `logical.next`
(`Allocation`); both continue with the body of the target `r`, whose one parameter is bound to
`.heap cell` and `.heap logical.next`. When `allocated` is `reused` up to its count, these
states are related by `RelRenamedOutside (reuseRename cell logical.next) dead`. -/
theorem Exec.reuseSwitch_reuse_allocate {primitives logicalPrimitives : Runtime.Primitives}
    {joins logicalJoins : JoinEnv} {fuel : Nat} {t : FVarId} {cases : Cases .impure}
    {sw : ReuseSwitch} {dead : List Name} {cell : Address} {object : HeapObject}
    {logical counted : Runtime.State} {result : ExecResult (Runtime.model primitives)}
    {logicalResult : ExecResult (logicalModel logicalPrimitives)}
    (hswitch : reuseSwitchOf? fuel t cases.alts.toList = some sw)
    (hrel : RelOutside dead logical counted) (hbelow : BelowNext dead logical)
    (hflag : counted.read cases.discr = some (.scalar (.uint8 0)))
    (hflagLogical : logical.read cases.discr = some (.scalar (.uint8 1)))
    (ht : counted.read t = some (.heap cell)) (hcell : counted.heap cell = some object)
    (hreference : sw.info.isScalar = false) (hdead : sw.alloc.fvarId.name ∈ dead)
    (hargs : ∀ y, Arg.fvar y ∈ sw.args → y.name ∉ dead)
    (hjoins : logicalJoins sw.target = joins sw.target)
    (hexec : Exec (Runtime.model primitives) joins counted (.cases cases) result)
    (hlogical : Exec (logicalModel logicalPrimitives) logicalJoins logical (.cases cases)
      logicalResult) :
    ∃ (stored stored' : Runtime.State) (reused allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores cell counted stored ∧ stored.heap cell = some reused ∧
      Allocation dead logical stored' allocated ∧
      joins sw.target = some decl ∧ decl.params.toList = [r] ∧
      Exec (Runtime.model primitives) joins (stored.write r.fvarId (.heap cell)) decl.value
        result ∧
      Exec (logicalModel logicalPrimitives) logicalJoins
        (stored'.write r.fvarId (.heap logical.next)) decl.value logicalResult ∧
      ((∃ references, allocated = reused.withReferences references) →
        RelRenamedOutside (reuseRename cell logical.next) dead
          (stored'.write r.fvarId (.heap logical.next)) (stored.write r.fvarId (.heap cell))) := by
  obtain ⟨stored, decl, atEntry, hstores, hjoin, hbind, hbody⟩ :=
    Exec.reuseSwitch_fast hswitch hflag ht hexec
  obtain ⟨values, stored', allocated, decl', atEntry', hevals, halloc, -, hchildren, hjoin',
    hbind', hbody'⟩ := Exec.reuseSwitch_slow hswitch hflagLogical hreference hlogical
  rw [hjoins, hjoin] at hjoin'
  obtain rfl := Option.some.inj hjoin'
  obtain ⟨r, hparams, rfl⟩ := bindParams_eq_some_singleton hbind
  rw [hparams] at hbind'
  simp only [bindParams] at hbind'
  obtain rfl := Option.some.inj hbind'
  obtain ⟨reused, hreused⟩ := hstores.lookup hcell
  have halloc' := halloc.mono fun name hname => by
    rw [List.mem_singleton.mp hname]
    exact hdead
  refine ⟨stored, stored', reused, allocated, decl, r, hstores, hreused, halloc', hjoin, hparams,
    hbody, hbody', fun hmatch => ?_⟩
  have hrel' := hrel.reuse_allocate hbelow hstores hreused halloc'
    ⟨values, hchildren, hbelow.evalArgs hevals hargs⟩ hmatch
  simpa [Value.rename] using hrel'.write r.fvarId (.heap logical.next)

end LeanCodegen

/-! ## Scalar stores into a cell in both runs -/

namespace LeanCodegen.Runtime

/-- Setting a machine-word scalar field commutes with replacing the count. -/
theorem HeapObject.withUSizeField_withReferences (object : HeapObject) (references : RefCount)
    (index : Nat) (value : UInt64) :
    (object.withReferences references).withUSizeField index value =
      (object.withUSizeField index value).withReferences references := by
  obtain ⟨header, payload⟩ := object
  cases payload <;> rfl

/-- Setting scalar bytes commutes with replacing the count. -/
theorem HeapObject.withScalarBytes_withReferences (object : HeapObject) (references : RefCount)
    (offset : Nat) (bytes : List UInt8) :
    (object.withReferences references).withScalarBytes offset bytes =
      (object.withScalarBytes offset bytes).withReferences references := by
  obtain ⟨header, payload⟩ := object
  cases payload <;> rfl

end LeanCodegen.Runtime

namespace LeanCodegen.Source.Ownership.Invariant

open Lean (FVarId Name)
open LeanCodegen.Runtime

variable {byteOrder : ByteOrder}

/-- The tokens of a checker state depend only on the locals of the logical state. -/
theorem tokensOf_of_locals {logical logical' : Runtime.State}
    (hlocals : logical'.locals = logical.locals) :
    ∀ state : Ownership.State, tokensOf logical' state = tokensOf logical state
  | [] => rfl
  | (x, var) :: rest => by
    rw [tokensOf_cons, tokensOf_cons, tokensOf_of_locals hlocals rest]
    unfold varTokens State.read
    rw [hlocals]

/-- Replacing the counted object at `address` by one with the same header and the same
synchronous children, and the logical object there by the replacement with any count
`references`, keeps `Holds`. -/
theorem Holds.replaceObject {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {address : Address}
    {object replacement : HeapObject} (hlookup : counted.heap address = some object)
    (hheader : replacement.header = object.header)
    (hchildren : replacement.payload.synchronousChildren? = object.payload.synchronousChildren?)
    (references : RefCount) :
    Holds state frame cells (logical.replaceObject address (replacement.withReferences references))
      (counted.replaceObject address replacement) := by
  have htokens : tokensOf (logical.replaceObject address (replacement.withReferences references))
      state = tokensOf logical state :=
    tokensOf_of_locals (logical := logical)
      (logical' := logical.replaceObject address (replacement.withReferences references)) rfl state
  have hother : ∀ other, other ≠ address →
      (counted.replaceObject address replacement).heap other = counted.heap other :=
    fun other hne => Heap.insert_other _ _ _ _ hne
  have hcontribution : ∀ source target,
      (counted.replaceObject address replacement).heap.ownedContribution source target =
        counted.heap.ownedContribution source target := by
    intro source target
    by_cases hsource : source = address
    · subst hsource
      simp only [State.replaceObject, Heap.ownedContribution, Heap.insert_self, hlookup,
        HeapObject.synchronousOwnedCount, hchildren]
    · simp only [State.replaceObject, Heap.ownedContribution, Heap.insert_other _ _ _ _ hsource]
  have hcount : ∀ target,
      (counted.replaceObject address replacement).heapOwnedCountExcept cells target =
        counted.heapOwnedCountExcept cells target := fun target =>
    Heap.ownedCountUpToExcept_congr_outside (fun source _ => hcontribution source target)
      counted.next
  refine ⟨⟨⟨h.rel.erasure.locals, fun other found hfound => ?_⟩, h.rel.next⟩,
    fun other found hfound => ?_, fun other found count hfound hcountOf => ?_,
    fun other hmem => ?_, h.nodup⟩
  · by_cases hne : other = address
    · subst hne
      obtain rfl : replacement = found :=
        Option.some.inj ((Heap.insert_self _ _ _).symm.trans hfound)
      exact ⟨references, Heap.insert_self _ _ _⟩
    · rw [hother other hne] at hfound
      obtain ⟨references', hlogical⟩ := h.rel.erasure.objects other found hfound
      exact ⟨references', (Heap.insert_other _ _ _ _ hne).trans hlogical⟩
  · by_cases hne : other = address
    · subst hne
      exact h.below other object hlookup
    · rw [hother other hne] at hfound
      exact h.below other found hfound
  · rw [htokens, hcount]
    by_cases hne : other = address
    · subst hne
      obtain rfl : replacement = found :=
        Option.some.inj ((Heap.insert_self _ _ _).symm.trans hfound)
      exact h.covers other object count hlookup (hheader ▸ hcountOf)
    · rw [hother other hne] at hfound
      exact h.covers other found count hfound hcountOf
  · rw [htokens] at hmem
    by_cases hne : other = address
    · subst hne
      simp [State.replaceObject, Heap.insert_self]
    · rw [hother other hne]
      exact h.live other hmem

/-- Replacing the constructor cell at `address` by one with the same header, the same object
fields and as many `USize` fields and scalar bytes, for a logical state with the same values of
the variables, keeps `Values` when no slot record has an origin that reads `.heap address`. -/
theorem Values.replaceObject_of_slots {state : Ownership.State}
    {logical logical' counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hread : ∀ y, logical'.read y = logical.read y) {address : Address}
    {object object' : HeapObject} (hlookup : counted.heap address = some object)
    {objectFields : List Runtime.Value} {usizeFields usizeFields' : List UInt64}
    {scalarBytes scalarBytes' : List UInt8}
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hheader : object'.header = object.header)
    (hpayload' : object'.payload = .constructor objectFields usizeFields' scalarBytes')
    (husize : usizeFields'.length = usizeFields.length)
    (hscalar : scalarBytes'.length = scalarBytes.length)
    (hslots : ∀ entry ∈ state, ∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap address)) :
    Values byteOrder state logical' (counted.replaceObject address object') := by
  have hself : (counted.replaceObject address object').heap address = some object' :=
    Heap.insert_self _ _ _
  have hother : ∀ other, other ≠ address →
      (counted.replaceObject address object').heap other = counted.heap other :=
    fun other hne => Heap.insert_other _ _ _ _ hne
  intro entry hmem value hvalue
  have old := h entry hmem value ((hread entry.1).symm.trans hvalue)
  refine ⟨fun hkind other hother' => ?_, fun origin index hfield => ?_,
    fun info hctor hisRef => ?_, fun origin slot hslot => ?_⟩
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
  · obtain ⟨hkey, other, horigin, hlt, hobject⟩ := old.slot origin slot hslot
    have hne : other ≠ address := fun heq => hslots entry hmem origin slot hslot (heq ▸ horigin)
    exact ⟨hkey, other, (hread origin).trans horigin, hlt,
      fun found hfound => hobject found ((hother other hne).symm.trans hfound)⟩

/-- Every slot record of a checker state that `Values` relates to the states has an origin that
reads an address below the counted `next`. -/
theorem Values.slot_lt_next {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {entry : FVarId × Var} (hmem : entry ∈ state)
    {value : Runtime.Value} (hvalue : logical.read entry.1 = some value) {origin : FVarId}
    {slot : Slot} (hslot : entry.2.slot? = some (origin, slot)) :
    ∃ address, logical.read origin = some (.heap address) ∧ address < counted.next := by
  obtain ⟨-, address, horigin, hlt, -⟩ := (h entry hmem value hvalue).slot origin slot hslot
  exact ⟨address, horigin, hlt⟩

/-- No slot record of a checker state that `Values` relates to the states has an origin that reads
an address at or above the counted `next`, such as that of a fresh allocation, when every variable
with a slot record has a value in the logical state. -/
theorem Values.slots_ne_of_next_le {byteOrder : ByteOrder} {state : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (hread : ∀ entry ∈ state, entry.2.slot?.isSome → (logical.read entry.1).isSome)
    {address : Address} (hle : counted.next ≤ address) :
    ∀ entry ∈ state, ∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap address) := by
  intro entry hmem origin slot hslot horigin
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp (hread entry hmem (by rw [hslot]; rfl))
  obtain ⟨address', horigin', hlt⟩ := h.slot_lt_next hmem hvalue hslot
  rw [horigin] at horigin'
  cases horigin'
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)

/-- The same store into the constructor cell at `address` in the logical and the counted state:
the counted state replaces its object there by `replacement`, which has the same header, the
same object fields and as many machine-word fields and scalar bytes, and the logical state
replaces its object there by `replacement` with some count. `uset` (`SameCellStore.usizeSet`)
and `sset` (`SameCellStore.scalarSet`) in both states are such stores. -/
inductive SameCellStore (address : Address) (logical counted : Runtime.State) :
    Runtime.State → Runtime.State → Prop where
  /-- The store of `replacement` over `object`, with the count `references` in the logical
  state. -/
  | intro {object replacement : HeapObject} {objectFields : List Runtime.Value}
      {usizeFields usizeFields' : List UInt64} {scalarBytes scalarBytes' : List UInt8}
      (references : RefCount) (hlookup : counted.heap address = some object)
      (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
      (hheader : replacement.header = object.header)
      (hpayload' : replacement.payload = .constructor objectFields usizeFields' scalarBytes')
      (husize : usizeFields'.length = usizeFields.length)
      (hscalar : scalarBytes'.length = scalarBytes.length) :
      SameCellStore address logical counted
        (logical.replaceObject address (replacement.withReferences references))
        (counted.replaceObject address replacement)

/-- The same store of a machine-word scalar field into the cell at `address` in two related
states is a `SameCellStore`. -/
theorem SameCellStore.usizeSet {logical counted logical' counted' : Runtime.State}
    (hrel : Rel logical counted) {address index : Nat} {value : Runtime.Value}
    (hcounted : USizeSet (.heap address) index value counted counted')
    (hlogical : USizeSet (.heap address) index value logical logical') :
    SameCellStore address logical counted logical' counted' := by
  cases hcounted with
  | @constructor object _ _ word _ objectFields usizeFields scalarBytes hlookup hpayload _ _ =>
    obtain ⟨references, hlogicalLookup⟩ := hrel.erasure.objects address object hlookup
    cases hlogical with
    | constructor hlookup' hpayload' _ _ =>
      obtain rfl := Option.some.inj (hlookup'.symm.trans hlogicalLookup)
      change object.payload = _ at hpayload'
      rw [hpayload] at hpayload'
      obtain ⟨rfl, rfl, rfl⟩ := Payload.constructor.inj hpayload'
      rw [HeapObject.withUSizeField_withReferences]
      have hpayloadSet : (object.withUSizeField (index - objectFields.length) word).payload =
          .constructor objectFields (usizeFields.set (index - objectFields.length) word)
            scalarBytes := by
        simp [HeapObject.withUSizeField, hpayload]
      exact .intro references hlookup hpayload (HeapObject.withUSizeField_header _ _ _)
        hpayloadSet (List.length_set ..) rfl

/-- The same store of scalar bytes, in any byte order, into the cell at `address` in two
related states is a `SameCellStore`. -/
theorem SameCellStore.scalarSet {logical counted logical' counted' : Runtime.State}
    (hrel : Rel logical counted) {storeOrder : ByteOrder} {address index offset : Nat}
    {value : Runtime.Value} {type : Lean.Expr}
    (hcounted : ScalarSet storeOrder (.heap address) index offset value type counted counted')
    (hlogical : ScalarSet storeOrder (.heap address) index offset value type logical logical') :
    SameCellStore address logical counted logical' counted' := by
  cases hcounted with
  | @constructor object _ bytes _ _ _ _ _ objectFields usizeFields scalarBytes hlookup hpayload
      _ _ hbytes hbound =>
    obtain ⟨references, hlogicalLookup⟩ := hrel.erasure.objects address object hlookup
    cases hlogical with
    | constructor hlookup' hpayload' _ _ hbytes' _ =>
      obtain rfl := Option.some.inj (hlookup'.symm.trans hlogicalLookup)
      obtain rfl := Option.some.inj (hbytes.symm.trans hbytes')
      rw [HeapObject.withScalarBytes_withReferences]
      have hpayloadSet : (object.withScalarBytes offset bytes).payload =
          .constructor objectFields usizeFields (replaceRange scalarBytes offset bytes) := by
        simp [HeapObject.withScalarBytes, hpayload]
      exact .intro references hlookup hpayload (HeapObject.withScalarBytes_header _ _ _)
        hpayloadSet rfl (List.length_replaceRange _ _ _ hbound)

/-- The same store into the cell at `address` in the logical and the counted state
(`SameCellStore`) keeps `Tracks`, when no slot record has an origin that reads
`.heap address`. -/
theorem Tracks.sameCellStore {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted logical' counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {address : Address}
    (hstore : SameCellStore address logical counted logical' counted')
    (hslots : ∀ entry ∈ state, ∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap address)) :
    Tracks byteOrder state frame cells logical' counted' := by
  cases hstore with
  | intro references hlookup hpayload hheader hpayload' husize hscalar =>
    exact ⟨h.toHolds.replaceObject hlookup hheader
        (by simp only [hpayload, hpayload', Payload.synchronousChildren?]) references,
      h.values.replaceObject_of_slots (fun _ => State.replaceObject_read _ _ _ _) hlookup
        hpayload hheader hpayload' husize hscalar hslots⟩

/-- The same store of a machine-word scalar field into the cell at `address` in the logical
and the counted state keeps `Tracks`, when no slot record has an origin that reads
`.heap address` (`Tracks.sameCellStore`). -/
theorem Tracks.usizeSet {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted logical' counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {address index : Nat}
    {value : Runtime.Value}
    (hcounted : USizeSet (.heap address) index value counted counted')
    (hlogical : USizeSet (.heap address) index value logical logical')
    (hslots : ∀ entry ∈ state, ∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap address)) :
    Tracks byteOrder state frame cells logical' counted' :=
  h.sameCellStore (SameCellStore.usizeSet h.rel hcounted hlogical) hslots

/-- The same store of scalar bytes into the cell at `address` in the logical and the counted
state keeps `Tracks`, when no slot record has an origin that reads `.heap address`
(`Tracks.sameCellStore`). -/
theorem Tracks.scalarSet {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted logical' counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {address index offset : Nat}
    {value : Runtime.Value} {type : Lean.Expr}
    (hcounted : ScalarSet byteOrder (.heap address) index offset value type counted counted')
    (hlogical : ScalarSet byteOrder (.heap address) index offset value type logical logical')
    (hslots : ∀ entry ∈ state, ∀ origin slot, entry.2.slot? = some (origin, slot) →
      logical.read origin ≠ some (.heap address)) :
    Tracks byteOrder state frame cells logical' counted' :=
  h.sameCellStore (SameCellStore.scalarSet h.rel hcounted hlogical) hslots

/-- Forgetting the slot records (`State.forgetSlots`) keeps the tokens of a checker state. -/
theorem tokensOf_forgetSlots (logical : Runtime.State) :
    ∀ state : Ownership.State, tokensOf logical state.forgetSlots = tokensOf logical state
  | [] => rfl
  | (x, var) :: rest => by
    show tokensOf logical ((x, { var with slot? := none }) :: State.forgetSlots rest) = _
    rw [tokensOf_cons, tokensOf_cons, tokensOf_forgetSlots logical rest]
    rfl

/-- Forgetting the slot records (`State.forgetSlots`) keeps `Holds`. -/
theorem Holds.forgetSlots {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) :
    Holds state.forgetSlots frame cells logical counted := by
  have hkeys : (State.forgetSlots state).map (·.1) = state.map (·.1) :=
    keys_map fun _ _ => rfl
  refine h.mono (fun address => ?_) (fun value hvalue => ?_) (hkeys ▸ h.nodup)
  · rw [tokensOf_forgetSlots]
    exact Nat.le_refl _
  · rwa [tokensOf_forgetSlots] at hvalue

/-- The same store into the cell at `address` in the logical and the counted state
(`SameCellStore`) keeps `Tracks` for the checker state with every slot record forgotten, with
no condition on the slot records. -/
theorem Tracks.sameCellStore_forgetSlots {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted logical' counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {address : Address}
    (hstore : SameCellStore address logical counted logical' counted') :
    Tracks byteOrder state.forgetSlots frame cells logical' counted' := by
  cases hstore with
  | intro references hlookup hpayload hheader hpayload' husize hscalar =>
    exact ⟨(h.toHolds.replaceObject hlookup hheader
        (by simp only [hpayload, hpayload', Payload.synchronousChildren?]) references).forgetSlots,
      h.values.forgetSlots_replaceObject (fun _ => State.replaceObject_read _ _ _ _) hlookup
        hpayload hheader hpayload' husize hscalar⟩

/-- The same store of a machine-word scalar field into the cell at `address` in the logical
and the counted state keeps `Tracks` for the checker state with every slot record forgotten,
the state from which the checker continues after `uset` (`checkCodeWithFuel_usizeSet`;
`Tracks.sameCellStore_forgetSlots`). -/
theorem Tracks.usizeSet_forgetSlots {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted logical' counted' : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {address index : Nat}
    {value : Runtime.Value}
    (hcounted : USizeSet (.heap address) index value counted counted')
    (hlogical : USizeSet (.heap address) index value logical logical') :
    Tracks byteOrder state.forgetSlots frame cells logical' counted' :=
  h.sameCellStore_forgetSlots (SameCellStore.usizeSet h.rel hcounted hlogical)

end LeanCodegen.Source.Ownership.Invariant
