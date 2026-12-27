/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.ReuseCells
public import CertiLean.Source.Ownership.Check
public import CertiLean.Source.Ownership.Invariant

import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Expr

/-!
# Checker states and counted states

`Holds state frame cells logical counted` relates a state `state` of the ownership checker
(`Source/Ownership/Check.lean`: a kind per variable) to a logical state `logical` and a counted
state `counted`. A variable of kind `owned n` or `borrowed b n` holds `n` tokens of its value in
`logical` (`varTokens`, `tokensOf`); with the tokens `frame` held outside `state`, they are the
roots of `State.CoversExcept counted cells`, where `cells` are the reuse cells
(`Runtime/ReuseCells.lean`). `Holds.entry` and `Holds.of_entry` turn it into `Entry` and back
when `cells = []`.

Preservation, rule by rule, for every checker state, frame, list of reuse cells and pair of
states:

* `Holds.letScalar`, `Holds.objectProjection`: `let x := l` or `let x := ◾` of a type that is not
  a reference, and `let x := y.i`, accepted by `letValue`, with `x` a new name, after both states
  write the same value to `x`. `let x := y.i` also marks `y` as a pointer, which
  keeps its kind (`Holds.set`: any change of what the checker knows about a variable that does
  not add tokens).
* `Holds.increment`, `Holds.increment_same`: a non-persistent counted `inc` of the value of `x`
  by `n`, where the checker adds `n` tokens to `x` or (kind `persistent`, or a
  known `box(cidx)`) leaves the state as it is.
* `Holds.decrement`: a counted `dec` of the value of `x` that is not persistent, at every known
  object count, where the checker takes one token of `x`, when `cells = []`.
* `Holds.cases`: `refineAlt` in every alternative.
* `tokensOf_perm_of_return`, `Holds.return`: `return x` accepted by the checker (`consume`, then
  `noTokens`): the tokens of the checker state are the value of `x` when its kind takes a token
  and none otherwise, and `Holds` holds for the empty checker state with them in the frame.
* `Holds.allocateConstructor`: a constructor cell that both states allocate and write to a new
  variable `x` whose kind holds one token, where the object fields of the cell were moved out of
  the frame. `State.CoversExcept.allocateConstructor` is the step for the counts: the new cell,
  with count 1, replaces its fields among the roots. Both need that the new address is not a
  reuse cell and that no object has an edge into it; `ChildrenPresent.heapOwnedCountExcept_next`
  gives the latter from `ChildrenPresent`.

`checkCodeWithFuel_let`, `checkCodeWithFuel_return`, `checkCodeWithFuel_increment` (the kind
part of `checkCodeWithFuel_increment_kind`, which keeps the rest of the record),
`checkCodeWithFuel_decrement` and `checkCodeWithFuel_cases` invert the checker's acceptance at
each construct, and `Holds.check_letScalar`, `Holds.check_objectProjection`,
`Holds.check_increment`, `Holds.check_decrement`, `Holds.check_cases`, `Holds.check_return`,
`Holds.check_constructor` and `Holds.check_box` combine them with the rules: from an accepted
construct and `Holds` before it, the checker accepts the rest from a state for which `Holds`
holds after it.
`Holds.check_constructor` is `let x := ctor` of a constructor with fields: `consumeArgs` takes the
tokens `argTokens` of the variable arguments (`Holds.consumeArgs`), and `Holds` holds after the
allocation for object fields that point into the heap and own each counted object at most as often
as those tokens. `Holds.check_box` is `let x := ctor` of a constructor without fields (`box(cidx)`):
`x` holds no token, and the tokens `argTokens` go to the frame.

The fields premise of `Holds.check_constructor` (object fields that point into the heap and own
each counted object at most as often as `argTokens`) is discharged in `Source/Ownership/Values.lean`
from the companion invariant `Values` (`Tracks.check_constructor`). The initial `Holds` from
represented inputs (`HeapImage`), under `ImageUnshared`, is `Holds.initial` in
`Source/Ownership/Initial.lean`. `dec` of a variable of kind `persistent` is
`Tracks.check_decrement_persistent` in `Source/Ownership/Values.lean`, since it needs `Values`.

At the site of a jump, `transfer` accepted by the checker moves the tokens of the variable
arguments of the owned parameters, `argTokens logical state (transferArgs pairs)`, to the frame
(`Holds.transfer`, from `consumeArgs_of_transfer`), and `normalize` keeps `Holds`
(`Holds.normalize`); `Holds.jumpSite` is both. `checkCodeWithFuel_jump` inverts the checker's
acceptance of `jmp` in check mode (the join point, `transfer` with the entry kinds `entryParams`
of the witness, no tokens outside the domain of the join point, and the check of each variable
of the site in the domain against its record in the entry state), and `Holds.check_jump` gives
`Holds` for the variables of the site in the domain (`Holds.filter`).

Binding the parameters of a join point: a fresh variable takes its tokens from the front of the
frame (`Holds.pushFrame`), and `Holds.bindParams` binds parameters with distinct fresh names in
both states with their records in front of the state (`paramRecords`) and their tokens
(`boundTokens`) taken from the frame.

The caller's side of a call: `call` accepted by the checker consumes the arguments at the owned
positions, `callOwnedArgs` (`consumeArgs_of_call`), so `Holds.call` moves their tokens to the
frame, and `Holds.check_call` combines it with the inversion of `let x := f args`
(`letValue_of_call`, for a function without derived borrows).

Not proved here: for calls, the callee's contract (the counted state after the call, the token
of the result, and the borrowed arguments kept alive), calls with derived borrows and calls
without arguments; at a jump, the borrowed parameters (their liveness and backers), the
relation of the site state in the domain to the entry state of the join point in the witness
beyond the tokens (`implies`, and the variables of the entry state outside the site; the tokens
are `Tracks.check_jump` in `Source/Ownership/Values.lean`), the invariant of the context that
every join point other than a `resetjp` has the entry kinds `paramEntryKind` (from which
`entryParams_kind` in `Source/Ownership/Values.lean` gives the premise of `Holds.boundTokens` on
the records), the freshness of the parameters, and the join point body;
`dec` with reuse cells,
reset and reuse; and the token premises `hpending` and `hperm` of
`Entry.lift_fragmentFinal`, which need the liveness of borrowed variables through their backers.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A non-persistent counted `inc` of `count` covers `count` more copies of the value as roots:
`State.CoversExcept` holds after it with them in front of the roots. -/
theorem State.CoversExcept.increment {state state' : State} {cells : List Address}
    {roots worklist : List Value} {value : Value} {count : Nat} {check : Bool}
    (hcovers : state.CoversExcept cells roots worklist)
    (hincrement : Increment value count check false state state') :
    state'.CoversExcept cells (List.replicate count value ++ roots) worklist := by
  cases hincrement with
  | taggedChecked payload =>
      intro address object references hlookup hreferences
      have h := hcovers address object references hlookup hreferences
      rw [ownedAddressCount_append, ownedAddressCount_replicate, Value.ownedAddressCount_tagged]
      omega
  | heap hlookup =>
      rename_i object address
      intro candidate found references hfound hreferences
      have hsame : (state.replaceObject address
          (object.withReferences (object.header.references.increment count))).heapOwnedCountExcept
            cells candidate = state.heapOwnedCountExcept cells candidate :=
        Heap.ownedCountUpToExcept_congr
          (fun source => Heap.ownedContribution_insert_samePayload
            (replacement := object.withReferences (object.header.references.increment count))
            hlookup rfl source candidate)
          cells state.next
      rw [hsame, ownedAddressCount_append, ownedAddressCount_replicate_heap]
      simp only [State.replaceObject, Heap.insert] at hfound
      split at hfound
      · next h =>
          subst h
          cases hfound
          simp only [HeapObject.withReferences] at hreferences
          obtain ⟨old, hold, rfl⟩ := RefCount.count?_of_increment hreferences
          have h := hcovers _ object old hlookup hold
          simp only [↓reduceIte]
          omega
      · next h =>
          have hne : ¬address = candidate := fun h' => h h'.symm
          have h := hcovers candidate found references hfound hreferences
          simp only [hne, ↓reduceIte]
          omega

/-- A non-persistent counted `inc` keeps every object present. -/
theorem Increment.heap_isSome {value : Value} {count : Nat} {check : Bool} {state state' : State}
    (hincrement : Increment value count check false state state') {address : Address}
    (hpresent : (state.heap address).isSome) : (state'.heap address).isSome := by
  cases hincrement with
  | taggedChecked => exact hpresent
  | heap hlookup =>
      simp only [State.replaceObject, Heap.insert]
      split
      · rfl
      · exact hpresent

/-- A non-persistent counted `inc` of `.heap address` has the object at `address` present. -/
theorem Increment.heap_isSome_self {address : Address} {count : Nat} {check : Bool}
    {state state' : State} (hincrement : Increment (.heap address) count check false state state') :
    (state.heap address).isSome := by
  cases hincrement with
  | heap hlookup => simp [hlookup]

/-- A non-persistent counted `inc` keeps `next` and every object below it. -/
theorem Increment.heapBelowNext {value : Value} {count : Nat} {check : Bool}
    {state state' : State} (hincrement : Increment value count check false state state')
    (hbelow : state.HeapBelowNext) : state'.next = state.next ∧ state'.HeapBelowNext := by
  cases hincrement with
  | taggedChecked => exact ⟨rfl, hbelow⟩
  | heap hlookup =>
      rename_i object address
      refine ⟨rfl, fun candidate found hfound => ?_⟩
      simp only [State.replaceObject, Heap.insert] at hfound
      split at hfound
      · next h => subst h; exact hbelow _ object hlookup
      · exact hbelow candidate found hfound

/-- Heaps with the same edges into `target` from the addresses below `bound` have the same count
of edges into `target` from the addresses below `bound` outside `cells`. -/
theorem Heap.ownedCountUpToExcept_congr_below {heap heap' : Heap} {target : Address}
    (cells : List Address) : ∀ {bound : Nat},
    (∀ source, source < bound →
      heap'.ownedContribution source target = heap.ownedContribution source target) →
      heap'.ownedCountUpToExcept cells bound target =
        heap.ownedCountUpToExcept cells bound target
  | 0, _ => rfl
  | bound + 1, hsame => by
      simp only [Heap.ownedCountUpToExcept, hsame bound (Nat.lt_succ_self bound),
        Heap.ownedCountUpToExcept_congr_below cells
          (fun source hsource => hsame source (Nat.lt_succ_of_lt hsource))]

/-- No copy of `.heap address` in `values`: no owning occurrence of `address`. -/
theorem ownedAddressCount_eq_zero {address : Address} :
    ∀ {values : List Value}, Value.heap address ∉ values → ownedAddressCount address values = 0
  | [], _ => rfl
  | value :: values, hnot => by
      have hhead : value.ownedAddressCount address = 0 := by
        cases value with
        | heap candidate =>
            have hne : candidate ≠ address := fun h => hnot (h ▸ List.mem_cons_self)
            simp [Value.ownedAddressCount, hne]
        | tagged _ => rfl
        | scalar _ => rfl
      rw [ownedAddressCount_cons, hhead,
        ownedAddressCount_eq_zero (fun hmem => hnot (List.mem_cons_of_mem _ hmem))]

/-- The new cell of `allocate`, whose synchronous children are `fields`, has one edge to `target`
per copy of `.heap target` among `fields`. -/
theorem State.allocate_ownedContribution_next (state : State) {object : HeapObject}
    {fields : List Value} (children : object.payload.synchronousChildren? = some fields)
    (target : Address) :
    (state.allocate object).1.heap.ownedContribution state.next target =
      ownedAddressCount target fields := by
  simp [State.allocate, Heap.ownedContribution, Heap.insert_self,
    HeapObject.synchronousOwnedCount, children]

/-- `allocate` keeps the edges of every other address. -/
theorem State.allocate_ownedContribution_other (state : State) (object : HeapObject)
    {source : Address} (hsource : source ≠ state.next) (target : Address) :
    (state.allocate object).1.heap.ownedContribution source target =
      state.heap.ownedContribution source target := by
  simp [State.allocate, Heap.ownedContribution, Heap.insert_other _ _ _ _ hsource]

/-- `allocate` adds the edges of the new cell, whose synchronous children are `fields` and which
is outside `cells`, to the edges into `target`. -/
theorem State.allocate_heapOwnedCountExcept (state : State) {object : HeapObject}
    {fields : List Value} (children : object.payload.synchronousChildren? = some fields)
    {cells : List Address} (hcell : state.next ∉ cells) (target : Address) :
    (state.allocate object).1.heapOwnedCountExcept cells target =
      state.heapOwnedCountExcept cells target + ownedAddressCount target fields := by
  simp only [State.heapOwnedCountExcept]
  change (state.allocate object).1.heap.ownedCountUpToExcept cells (state.next + 1) target = _
  rw [Heap.ownedCountUpToExcept]
  simp only [hcell, ↓reduceIte]
  rw [State.allocate_ownedContribution_next state children,
    Heap.ownedCountUpToExcept_congr_below cells
      (fun source hsource => State.allocate_ownedContribution_other state object
        (Nat.ne_of_lt hsource) target)]

/-- `allocateConstructor` adds the edges of the new cell, which is outside `cells`, to the edges
into `target` (`State.allocate_heapOwnedCountExcept`). -/
theorem State.allocateConstructor_heapOwnedCountExcept (state : State)
    (info : Lean.Compiler.LCNF.CtorInfo) (fields : List Value) {cells : List Address}
    (hcell : state.next ∉ cells) (target : Address) :
    (state.allocateConstructor info fields).1.heapOwnedCountExcept cells target =
      state.heapOwnedCountExcept cells target + ownedAddressCount target fields :=
  state.allocate_heapOwnedCountExcept rfl hcell target

/-- Allocating a constructor cell whose object fields `fields` are moved owned references: the
new cell, with count 1, replaces `fields` among the roots (`front ++ fields ++ back` becomes
`.heap state.next :: (front ++ back)`). Requires that the new cell is not a reuse cell, that no
root or queued value is `.heap state.next`, and that no object outside `cells` has an edge into
`state.next`. -/
theorem State.CoversExcept.allocateConstructor {state : State} {cells : List Address}
    {front fields back worklist : List Value} {info : Lean.Compiler.LCNF.CtorInfo}
    (hcovers : state.CoversExcept cells (front ++ fields ++ back) worklist)
    (hcell : state.next ∉ cells)
    (hfresh : ownedAddressCount state.next (front ++ fields ++ back ++ worklist) = 0)
    (hedges : state.heapOwnedCountExcept cells state.next = 0) :
    (state.allocateConstructor info fields).1.CoversExcept cells
      (.heap state.next :: (front ++ back)) worklist := by
  intro address object references hlookup hreferences
  rw [State.allocateConstructor_heapOwnedCountExcept state info fields hcell]
  rw [ownedAddressCount_cons]
  simp only [ownedAddressCount_append] at hfresh hcovers ⊢
  by_cases haddress : address = state.next
  · subst haddress
    have hobject : object = HeapObject.initialConstructor info fields := by
      rw [State.allocateConstructor_lookup] at hlookup
      exact (Option.some.inj hlookup).symm
    subst hobject
    have hone : references = 1 := by
      simp only [HeapObject.initialConstructor, RefCount.count?] at hreferences
      exact (Option.some.inj hreferences).symm
    rw [Value.ownedAddressCount_heap_self]
    omega
  · have hold : state.heap address = some object := by
      simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ haddress]
        using hlookup
    have h := hcovers address object references hold hreferences
    simp only [ownedAddressCount_append] at h
    rw [Value.ownedAddressCount_heap_other _ _ (fun h' => haddress h'.symm)]
    omega

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `==` on `FVarId` is equality. -/
theorem fvarId_beq_iff (a b : FVarId) : (a == b) = true ↔ a = b := by
  change (a.name == b.name) = true ↔ a = b
  cases a
  cases b
  simp

/-! ## The tokens of a checker state -/

/-- The tokens of the variable `x` of kind `var.kind` in `logical`: as many copies of its value
as the kind holds tokens (none when `x` has no value). -/
def varTokens (logical : Runtime.State) (x : FVarId) (var : Var) : List Runtime.Value :=
  match logical.read x with
  | some value => List.replicate var.kind.tokens value
  | none => []

/-- The tokens of the checker state `state` in `logical`, variable by variable. -/
def tokensOf (logical : Runtime.State) : Ownership.State → List Runtime.Value
  | [] => []
  | (x, var) :: rest => varTokens logical x var ++ tokensOf logical rest

/-- The tokens of a checker state with head `(x, var)` are those of `x` followed by those of the rest. -/
theorem tokensOf_cons (logical : Runtime.State) (x : FVarId) (var : Var)
    (rest : Ownership.State) :
    tokensOf logical ((x, var) :: rest) = varTokens logical x var ++ tokensOf logical rest :=
  rfl

/-- `tokensOf` of a concatenation. -/
theorem tokensOf_append (logical : Runtime.State) :
    ∀ (front back : Ownership.State),
      tokensOf logical (front ++ back) = tokensOf logical front ++ tokensOf logical back
  | [], _ => rfl
  | (x, var) :: front, back => by
      rw [List.cons_append, tokensOf_cons, tokensOf_cons, tokensOf_append logical front back,
        List.append_assoc]

/-- `tokensOf` of the reversed state has the same tokens up to order. -/
theorem tokensOf_reverse_perm (logical : Runtime.State) :
    ∀ state : Ownership.State, (tokensOf logical state.reverse).Perm (tokensOf logical state)
  | [] => .refl _
  | (x, var) :: state => by
      rw [List.reverse_cons, tokensOf_append, tokensOf_cons, tokensOf_cons]
      show (tokensOf logical state.reverse ++ (varTokens logical x var ++ [])).Perm _
      rw [List.append_nil]
      exact List.perm_append_comm.trans
        (List.Perm.append_left _ (tokensOf_reverse_perm logical state))

/-- Writing a local whose name is not that of a variable of `state` keeps the tokens. -/
theorem tokensOf_write {logical : Runtime.State} {x : FVarId} {value : Runtime.Value} :
    ∀ {state : Ownership.State}, (∀ entry ∈ state, entry.1.name ≠ x.name) →
      tokensOf (logical.write x value) state = tokensOf logical state
  | [], _ => rfl
  | (y, var) :: rest, hfresh => by
      have hread : (logical.write x value).read y = logical.read y := by
        simp [State.read, State.write, hfresh (y, var) List.mem_cons_self]
      simp only [tokensOf_cons, varTokens, hread,
        tokensOf_write (fun entry hmem => hfresh entry (List.mem_cons_of_mem _ hmem))]

/-- With no tokens in any variable, a checker state has no tokens. -/
theorem tokensOf_eq_nil_of_noTokens (logical : Runtime.State) :
    ∀ {state : Ownership.State}, noTokens state = true → tokensOf logical state = []
  | [], _ => rfl
  | (x, var) :: rest, hno => by
      simp only [noTokens, List.all_cons, Bool.and_eq_true] at hno
      have hzero : var.kind.tokens = 0 := by
        obtain ⟨hhead, -⟩ := hno
        revert hhead
        cases var.kind <;> simp [Kind.tokens]
      have hrest := tokensOf_eq_nil_of_noTokens logical (state := rest) hno.2
      simp only [tokensOf_cons, varTokens, hzero, List.replicate_zero, hrest, List.append_nil]
      split <;> rfl

/-! ## `State.set` and `State.get?` -/

/-- `get? x` of a checker state with head `(y, var)` is `some var` if `y == x`, and `get? x` of the rest otherwise. -/
theorem get?_cons (x y : FVarId) (var : Var) (rest : Ownership.State) :
    Ownership.State.get? ((y, var) :: rest) x =
      if (y == x) = true then some var else rest.get? x := by
  cases hb : (y == x) <;> simp [Ownership.State.get?, hb]

/-- `set x var'` of a checker state with head `(y, var)` replaces that head by `(x, var')` if `y == x`, keeps it
otherwise, and sets `x` to `var'` in the rest in both cases. -/
theorem set_cons (x y : FVarId) (var var' : Var) (rest : Ownership.State) :
    Ownership.State.set ((y, var) :: rest) x var' =
      (if (y == x) = true then (x, var') else (y, var)) :: Ownership.State.set rest x var' := by
  cases hb : (y == x) <;> simp [Ownership.State.set, hb]

/-- `State.set` keeps the variables. -/
theorem keys_set (x : FVarId) (var' : Var) :
    ∀ state : Ownership.State, (state.set x var').map (·.1) = state.map (·.1)
  | [] => rfl
  | (y, var) :: rest => by
      rw [set_cons, List.map_cons, List.map_cons, keys_set x var' rest]
      cases hb : (y == x)
      · rfl
      · simp only [↓reduceIte]
        rw [(fvarId_beq_iff y x).mp hb]

/-- Setting a variable that is not in the state changes nothing. -/
theorem set_of_not_mem (x : FVarId) (var' : Var) :
    ∀ state : Ownership.State, x ∉ state.map (·.1) → state.set x var' = state
  | [], _ => rfl
  | (y, var) :: rest, hmem => by
      simp only [List.map_cons, List.mem_cons, not_or] at hmem
      have hb : (y == x) = false := by
        cases hb : (y == x)
        · rfl
        · exact absurd ((fvarId_beq_iff y x).mp hb).symm hmem.1
      rw [set_cons, hb, set_of_not_mem x var' rest hmem.2]
      rfl

/-- Setting a variable `x` that occurs once replaces its tokens: the other variables hold the
same tokens `others`. -/
theorem tokensOf_set (logical : Runtime.State) (x : FVarId) (var' : Var) :
    ∀ {state : Ownership.State} {var : Var}, (state.map (·.1)).Nodup → state.get? x = some var →
      ∃ others, (tokensOf logical state).Perm (varTokens logical x var ++ others) ∧
        (tokensOf logical (state.set x var')).Perm (varTokens logical x var' ++ others)
  | [], _, _, hget => by simp [Ownership.State.get?] at hget
  | (y, w) :: rest, var, hnodup, hget => by
      rw [get?_cons] at hget
      rw [List.map_cons, List.nodup_cons] at hnodup
      rw [set_cons, tokensOf_cons]
      cases hb : (y == x)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hget ⊢
        obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' hnodup.2 hget
        refine ⟨varTokens logical y w ++ others, ?_, ?_⟩
        · exact (hbefore.append_left _).trans (List.perm_append_comm_assoc _ _ _)
        · rw [tokensOf_cons]
          exact (hafter.append_left _).trans (List.perm_append_comm_assoc _ _ _)
      · have hyx : y = x := (fvarId_beq_iff y x).mp hb
        subst hyx
        simp only [hb, ↓reduceIte, Option.some.injEq] at hget ⊢
        subst hget
        rw [tokensOf_cons, set_of_not_mem y var' rest hnodup.1]
        exact ⟨tokensOf logical rest, .refl _, .refl _⟩

/-- Setting a variable `x` that occurs once to a kind with at most as many tokens owns each
address at most as often, and keeps every token among the tokens before. -/
theorem tokensOf_set_le (logical : Runtime.State) {state : Ownership.State} {x : FVarId}
    {var var' : Var} (hnodup : (state.map (·.1)).Nodup) (hget : state.get? x = some var)
    (htokens : var'.kind.tokens ≤ var.kind.tokens) :
    (∀ address, ownedAddressCount address (tokensOf logical (state.set x var')) ≤
      ownedAddressCount address (tokensOf logical state)) ∧
    ∀ value ∈ tokensOf logical (state.set x var'), value ∈ tokensOf logical state := by
  obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' hnodup hget
  have hsublist : (varTokens logical x var').Sublist (varTokens logical x var) := by
    unfold varTokens
    split
    · exact (List.replicate_sublist_replicate _).mpr htokens
    · exact List.Sublist.refl _
  refine ⟨fun address => ?_, fun value hmem => ?_⟩
  · rw [ownedAddressCount_perm hafter, ownedAddressCount_perm hbefore, ownedAddressCount_append,
      ownedAddressCount_append]
    have := ownedAddressCount_le_of_sublist hsublist address
    omega
  · exact hbefore.mem_iff.mpr ((hsublist.append_right others).subset (hafter.mem_iff.mp hmem))

/-! ## The relation -/

/-- `Holds state frame cells logical counted`: the checker state `state` describes the logical
state `logical`, related to the counted state `counted`. `Rel logical counted`; every counted
object lies below `next`; the tokens of the variables of `state` in `logical` (`tokensOf`) and the
tokens `frame` held outside `state`, with the heap edges of the objects outside the reuse cells
`cells`, stay within each count (`State.CoversExcept`); every object that one of these tokens
points to is present in the counted heap; and no variable occurs twice in `state`. -/
structure Holds (state : Ownership.State) (frame : List Runtime.Value) (cells : List Address)
    (logical counted : Runtime.State) : Prop where
  rel : Rel logical counted
  below : counted.HeapBelowNext
  covers : counted.CoversExcept cells (tokensOf logical state ++ frame) []
  live : ∀ address, Runtime.Value.heap address ∈ tokensOf logical state ++ frame →
    (counted.heap address).isSome
  nodup : (state.map (·.1)).Nodup

/-- With no reuse cells, `Holds` gives `Entry` for the tokens of the checker state and the
frame. -/
theorem Holds.entry {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Holds state frame [] logical counted) :
    Entry (tokensOf logical state ++ frame) logical counted :=
  ⟨h.rel, h.below, h.covers.covers_of_nil, h.live⟩

/-- `Entry` for the tokens of a checker state without repeated variables and a frame gives
`Holds` with no reuse cells. -/
theorem Holds.of_entry {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State}
    (hentry : Entry (tokensOf logical state ++ frame) logical counted)
    (hnodup : (state.map (·.1)).Nodup) : Holds state frame [] logical counted :=
  ⟨hentry.rel, hentry.below, hentry.covers.coversExcept [], hentry.live,
    hnodup⟩

/-- `Holds` passes to a checker state `state'` without repeated variables and a frame `frame'`
whose tokens own each address at most as often as before and are among the tokens before. -/
theorem Holds.mono {state state' : Ownership.State} {frame frame' : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted)
    (hcount : ∀ address, ownedAddressCount address (tokensOf logical state' ++ frame') ≤
      ownedAddressCount address (tokensOf logical state ++ frame))
    (hmem : ∀ value ∈ tokensOf logical state' ++ frame', value ∈ tokensOf logical state ++ frame)
    (hnodup : (state'.map (·.1)).Nodup) : Holds state' frame' cells logical counted := by
  refine ⟨h.rel, h.below, fun address object references hlookup hreferences => ?_,
    fun address hvalue => h.live address (hmem _ hvalue), hnodup⟩
  have hcovered := h.covers address object references hlookup hreferences
  have hle := hcount address
  omega

/-- `Holds` passes to a checker state `state'` without repeated variables and a frame `frame'`
with the same tokens up to order. -/
theorem Holds.perm {state state' : Ownership.State} {frame frame' : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted)
    (hperm : (tokensOf logical state' ++ frame').Perm (tokensOf logical state ++ frame))
    (hnodup : (state'.map (·.1)).Nodup) : Holds state' frame' cells logical counted :=
  h.mono (fun _ => Nat.le_of_eq (ownedAddressCount_perm hperm))
    (fun _ hvalue => hperm.mem_iff.mp hvalue) hnodup

/-! ## The rules -/

/-- A new variable `x`, whose name no variable of `state` has, with a kind that holds no token:
`Holds` holds after both states write the same value to `x`. -/
theorem Holds.push {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Holds state frame cells logical counted)
    {x : FVarId} {var : Var} (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    (htokens : var.kind.tokens = 0) (value : Runtime.Value) :
    Holds ((x, var) :: state) frame cells (logical.write x value) (counted.write x value) := by
  have htok : tokensOf (logical.write x value) ((x, var) :: state) = tokensOf logical state := by
    rw [tokensOf_cons, tokensOf_write hfresh]
    unfold varTokens
    rw [htokens]
    split <;> rfl
  refine ⟨⟨h.rel.erasure.write x value, h.rel.next⟩, h.below, ?_, ?_, ?_⟩
  · rw [htok]
    exact h.covers
  · rw [htok]
    exact h.live
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, h.nodup⟩
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    exact hfresh entry hentry (congrArg FVarId.name hx)

/-- `lookup` finds the kind of `x` in the state. -/
theorem get?_of_lookup {state : Ownership.State} {x : FVarId} {var : Var}
    (h : lookup state x = .ok var) : state.get? x = some var := by
  unfold lookup at h
  split at h
  · cases h
    assumption
  · cases h

/-- `requireAlive` finds the kind of `x` in the state. -/
theorem get?_of_requireAlive {state : Ownership.State} {x : FVarId} {var : Var}
    (h : requireAlive state x = .ok var) : state.get? x = some var := by
  simp only [requireAlive, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact get?_of_lookup ‹_›)

/-- Replacing the checker's record of a variable by one with at most as many tokens keeps
`Holds`. -/
theorem Holds.set {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Holds state frame cells logical counted) {x : FVarId}
    {var var' : Var} (hget : state.get? x = some var)
    (htokens : var'.kind.tokens ≤ var.kind.tokens) :
    Holds (state.set x var') frame cells logical counted := by
  obtain ⟨hcount, hmem⟩ := tokensOf_set_le logical h.nodup hget htokens
  refine h.mono (fun address => ?_) (fun value hvalue => ?_)
    (by rw [keys_set]; exact h.nodup)
  · rw [ownedAddressCount_append, ownedAddressCount_append]
    have := hcount address
    omega
  · rcases List.mem_append.mp hvalue with hstate | hframe
    · exact List.mem_append_left _ (hmem _ hstate)
    · exact List.mem_append_right _ hframe

/-- A fresh variable of a type that is not a reference (`refType` is `none`) holds no token. -/
theorem freshVar_tokens {type : Expr} (htype : refType type = none) :
    (freshVar type).kind.tokens = 0 := by
  simp [freshVar, htype, Kind.tokens]

/-- The checker accepts `let x := l` (a literal) or `let x := ◾` by adding `x` with
`freshVar` of its type. -/
theorem letValue_of_lit_or_erased {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} (hdecl : (∃ lit, decl.value = .lit lit) ∨ decl.value = .erased)
    (h : letValue ctx state decl = .ok state') :
    state' = (decl.fvarId, freshVar decl.type) :: state := by
  rcases hdecl with ⟨lit, hdecl⟩ | hdecl <;>
  · simp only [letValue, hdecl] at h
    cases h
    rfl

/-- The checker accepts `let x := y.i` by marking `y` as a pointer, which keeps its kind, and
adding `x` with a kind that holds no token. -/
theorem letValue_of_objectProjection {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {index : Nat} {object : FVarId}
    (hdecl : decl.value = .oproj index object) (h : letValue ctx state decl = .ok state') :
    ∃ parent var, state.get? object = some parent ∧
      state' = (decl.fvarId, var) :: state.set object { parent with definite := true } ∧
      var.kind.tokens = 0 := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact ⟨_, _, get?_of_requireAlive ‹_›, rfl, rfl⟩)
    | (cases h; exact ⟨_, _, get?_of_requireAlive ‹_›, rfl, freshVar_tokens (by assumption)⟩)

/-- `let x := l` (a literal) or `let x := ◾` of a type that is not a reference, accepted by the
checker, where no variable of `state` has the name of `x`: `Holds` holds after both states write
the same value to `x`. -/
theorem Holds.letScalar {ctx : Ctx} {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure}
    (hdecl : (∃ lit, decl.value = .lit lit) ∨ decl.value = .erased)
    (htype : refType decl.type = none) (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) (value : Runtime.Value) :
    Holds state' frame cells (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  rw [letValue_of_lit_or_erased hdecl hcheck]
  exact h.push hfresh (freshVar_tokens htype) value

/-- `let x := y.i` accepted by the checker, where no variable of `state` has the name of `x`:
`Holds` holds after both states write the same value to `x`. -/
theorem Holds.objectProjection {ctx : Ctx} {state state' : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure} {index : Nat}
    {object : FVarId} (hdecl : decl.value = .oproj index object)
    (hcheck : letValue ctx state decl = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) (value : Runtime.Value) :
    Holds state' frame cells (logical.write decl.fvarId value)
      (counted.write decl.fvarId value) := by
  obtain ⟨parent, var, hget, rfl, htokens⟩ := letValue_of_objectProjection hdecl hcheck
  refine (h.set hget (var' := { parent with definite := true }) (Nat.le_refl _)).push
    (fun entry hmem => ?_) htokens value
  have hkey : entry.1 ∈ (state.set object { parent with definite := true }).map (·.1) :=
    List.mem_map.mpr ⟨entry, hmem, rfl⟩
  rw [keys_set] at hkey
  obtain ⟨entry', hentry', hx⟩ := List.mem_map.mp hkey
  rw [← hx]
  exact hfresh entry' hentry'

/-- `inc x n` that is not persistent, given the counted increment of the value of `x` by `n`:
`Holds` passes to a checker state `state'` without repeated variables and a frame `frame'` whose
tokens own each address at most as often as `n` copies of the value of `x` and the tokens before,
and are among them. -/
theorem Holds.increment_of_le {state state' : Ownership.State} {frame frame' : List Runtime.Value}
    {cells : List Address} {logical counted counted' : Runtime.State}
    (h : Holds state frame cells logical counted) {value : Runtime.Value} {count : Nat}
    {check : Bool} (hincrement : Increment value count check false counted counted')
    (hcount : ∀ address, ownedAddressCount address (tokensOf logical state' ++ frame') ≤
      ownedAddressCount address (List.replicate count value ++ (tokensOf logical state ++ frame)))
    (hmem : ∀ value' ∈ tokensOf logical state' ++ frame',
      value' ∈ List.replicate count value ++ (tokensOf logical state ++ frame))
    (hnodup : (state'.map (·.1)).Nodup) : Holds state' frame' cells logical counted' := by
  obtain ⟨hnext, hbelow⟩ := hincrement.heapBelowNext h.below
  have hcovers := h.covers.increment hincrement
  refine ⟨⟨hincrement.countErasure.trans h.rel.erasure, hnext.trans h.rel.next⟩, hbelow,
    fun address object references hlookup hreferences => ?_, fun address hvalue => ?_, hnodup⟩
  · have hcovered := hcovers address object references hlookup hreferences
    have hle := hcount address
    omega
  · rcases List.mem_append.mp (hmem _ hvalue) with hcopy | hbefore
    · cases List.eq_of_mem_replicate hcopy
      exact hincrement.heap_isSome hincrement.heap_isSome_self
    · exact hincrement.heap_isSome (h.live address hbefore)

/-- `inc x n` that is not persistent, where the checker gives `x` (with kind `var` before) the
kind `var'` with `n` more tokens (`owned m` to `owned (m + n)`, `borrowed b m` to
`borrowed b (m + n)`), given the counted increment of the value of `x` by `n`: `Holds` holds for
the new checker state. -/
theorem Holds.increment {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted counted' : Runtime.State}
    (h : Holds state frame cells logical counted) {x : FVarId} {var var' : Var}
    {value : Runtime.Value} {count : Nat} {check : Bool} (hget : state.get? x = some var)
    (htokens : var'.kind.tokens = var.kind.tokens + count) (hread : logical.read x = some value)
    (hincrement : Increment value count check false counted counted') :
    Holds (state.set x var') frame cells logical counted' := by
  obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' h.nodup hget
  have hvar : varTokens logical x var' =
      List.replicate var.kind.tokens value ++ List.replicate count value := by
    simp only [varTokens, hread, htokens, List.replicate_append_replicate]
  have hvar0 : varTokens logical x var = List.replicate var.kind.tokens value := by
    simp only [varTokens, hread]
  have hperm : (tokensOf logical (state.set x var') ++ frame).Perm
      (List.replicate count value ++ (tokensOf logical state ++ frame)) := by
    refine (hafter.append_right frame).trans ?_
    refine List.Perm.trans ?_ ((hbefore.append_right frame).append_left _).symm
    rw [hvar, hvar0]
    simp only [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  exact h.increment_of_le hincrement (fun _ => Nat.le_of_eq (ownedAddressCount_perm hperm))
    (fun _ hvalue => hperm.mem_iff.mp hvalue) (by rw [keys_set]; exact h.nodup)

/-- `inc x n` that is not persistent and leaves the checker state as it is (the rule for a
variable of kind `persistent` or known to be `box(cidx)`), given the counted increment of the
value of `x` by `n`: `Holds` holds for the same checker state. -/
theorem Holds.increment_same {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted counted' : Runtime.State}
    (h : Holds state frame cells logical counted) {value : Runtime.Value} {count : Nat}
    {check : Bool} (hincrement : Increment value count check false counted counted') :
    Holds state frame cells logical counted' :=
  h.increment_of_le hincrement
    (fun _ => by simp only [ownedAddressCount_append]; omega)
    (fun _ hvalue => List.mem_append_right _ hvalue) h.nodup

/-- `dec x` that is not persistent, at every known object count, where the checker gives `x`
(with kind `var` before) the kind `var'` with one token less, given the counted decrement of the
value of `x`: with no reuse cells, `Holds` holds for the new checker state. -/
theorem Holds.decrement {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} (h : Holds state frame [] logical counted)
    {x : FVarId} {var var' : Var} {value : Runtime.Value} {count : Nat} {check : Bool}
    {knownObjects : Option Nat}
    (hget : state.get? x = some var) (htokens : var'.kind.tokens + 1 = var.kind.tokens)
    (hread : logical.read x = some value)
    (hdecrement : ReferenceDecrement value count check false knownObjects counted counted') :
    Holds (state.set x var') frame [] logical counted' := by
  obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' h.nodup hget
  have hvar0 : varTokens logical x var =
      value :: List.replicate var'.kind.tokens value := by
    simp only [varTokens, hread, ← htokens, List.replicate_succ]
  have hvar : varTokens logical x var' = List.replicate var'.kind.tokens value := by
    simp only [varTokens, hread]
  have hperm : (tokensOf logical state ++ frame).Perm
      (value :: (tokensOf logical (state.set x var') ++ frame)) := by
    refine (hbefore.append_right frame).trans ?_
    refine List.Perm.trans ?_ (((hafter.append_right frame).cons value)).symm
    rw [hvar, hvar0]
    exact List.Perm.refl _
  exact Holds.of_entry ((h.entry.perm hperm).decrement hdecrement)
    (by rw [keys_set]; exact h.nodup)

/-- Whether `consume` takes a token from a variable of kind `kind`: at `owned` and `borrowed`. It
keeps the state at `scalar` and `persistent`, and fails at `token` and `flag`. -/
def takesToken : Kind → Bool
  | .owned _ | .borrowed _ _ => true
  | _ => false

/-- The checker's `consume state x`: `x` has a kind `var` in `state`, and either the kind holds no
token and the state is unchanged, or `x` gets a kind with one token less. -/
theorem consume_eq_ok {state state' : Ownership.State} {x : FVarId}
    (h : consume state x = .ok state') :
    ∃ var, state.get? x = some var ∧
      ((var.kind.tokens = 0 ∧ takesToken var.kind = false ∧ state' = state) ∨
        ∃ var', var'.kind.tokens + 1 = var.kind.tokens ∧ takesToken var.kind = true ∧
          takesToken var'.kind = true ∧ state' = state.set x var') := by
  cases hget : state.get? x with
  | none => simp [consume, lookup, hget, bind, Except.bind] at h
  | some var =>
      refine ⟨var, rfl, ?_⟩
      simp only [consume, lookup, hget, bind, Except.bind] at h
      split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact .inl ⟨by simp [Kind.tokens, *], by simp [takesToken, *], rfl⟩)
        | (cases h; exact .inr ⟨_, by simp [Kind.tokens, *], by simp [takesToken, *],
            by simp [takesToken], rfl⟩)

/-- `return x` accepted by the checker (`consume state x` gives `state'` with `noTokens`), for a
state without repeated variables in which `x` has the record `var`: the tokens of `state` are, up
to order, the value of `x` when its kind takes a token (`takesToken`), and none otherwise. -/
theorem tokensOf_perm_of_return (logical : Runtime.State) {state state' : Ownership.State}
    {x : FVarId} (hnodup : (state.map (·.1)).Nodup) (hconsume : consume state x = .ok state')
    (hno : noTokens state' = true) {var : Var} (hget : state.get? x = some var) :
    (tokensOf logical state).Perm
      (if takesToken var.kind then (logical.read x).toList else []) := by
  have hnil := tokensOf_eq_nil_of_noTokens logical hno
  obtain ⟨var₀, hget₀, ⟨-, htakes, rfl⟩ | ⟨var', htokens, htakes, -, rfl⟩⟩ :=
    consume_eq_ok hconsume
  · rw [hget] at hget₀
    cases hget₀
    rw [htakes, hnil]
    exact List.Perm.refl _
  · rw [hget] at hget₀
    cases hget₀
    obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' hnodup hget
    rw [hnil] at hafter
    obtain ⟨hvar', rfl⟩ := List.append_eq_nil_iff.mp hafter.symm.eq_nil
    rw [List.append_nil] at hbefore
    refine hbefore.trans ?_
    simp only [htakes, ↓reduceIte]
    unfold varTokens at hvar' ⊢
    split
    · next value hread =>
        rw [hread] at hvar'
        simp only [List.replicate_eq_nil_iff] at hvar'
        rw [← htokens, hvar', hread]
        exact List.Perm.refl _
    · next hread =>
        rw [hread]
        exact List.Perm.refl _

/-- `return x` accepted by the checker (`consume state x` gives `state'` with `noTokens`): the
tokens of `state` are, up to order, a sublist `added` of the value of `x`, and `Holds` holds for
the empty checker state with `added` in front of the frame. -/
theorem Holds.return {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {x : FVarId}
    (hconsume : consume state x = .ok state') (hno : noTokens state' = true) :
    ∃ added, added.Sublist (logical.read x).toList ∧
      Holds [] (added ++ frame) cells logical counted := by
  obtain ⟨var, hget, -⟩ := consume_eq_ok hconsume
  have hperm := tokensOf_perm_of_return logical h.nodup hconsume hno hget
  refine ⟨_, ?_, h.perm ((hperm.append_right frame).symm) List.nodup_nil⟩
  split
  · exact List.Sublist.refl _
  · exact List.nil_sublist _

/-- `refineAlt` keeps the variables. -/
theorem keys_refineAlt (state : Ownership.State) (discr : FVarId) (alt : Alt .impure) :
    (refineAlt state discr alt).map (·.1) = state.map (·.1) := by
  unfold refineAlt
  split
  · split
    · split
      · exact keys_set _ _ _
      · split <;> exact keys_set _ _ _
    · rfl
  · rfl
  · contradiction

/-- `refineAlt` owns each address at most as often and keeps every token among the tokens
before: it changes no kind, or makes a kind `scalar`. -/
theorem tokensOf_refineAlt_le (logical : Runtime.State) {state : Ownership.State}
    (hnodup : (state.map (·.1)).Nodup) (discr : FVarId) (alt : Alt .impure) :
    (∀ address, ownedAddressCount address (tokensOf logical (refineAlt state discr alt)) ≤
      ownedAddressCount address (tokensOf logical state)) ∧
    ∀ value ∈ tokensOf logical (refineAlt state discr alt), value ∈ tokensOf logical state := by
  unfold refineAlt
  split
  · split
    · next var hget =>
        split
        · exact tokensOf_set_le logical hnodup hget (Nat.le_refl _)
        · split
          · exact tokensOf_set_le logical hnodup hget (Nat.le_refl _)
          · exact tokensOf_set_le logical hnodup hget (Nat.zero_le _)
    · exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · contradiction

/-- `cases x`: `Holds` holds in every alternative `alt` for the checker state
`refineAlt state x alt`. -/
theorem Holds.cases {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) (discr : FVarId) (alt : Alt .impure) :
    Holds (refineAlt state discr alt) frame cells logical counted := by
  obtain ⟨hcount, hmem⟩ := tokensOf_refineAlt_le logical h.nodup discr alt
  refine h.mono (fun address => ?_) (fun value hvalue => ?_)
    (by rw [keys_refineAlt]; exact h.nodup)
  · rw [ownedAddressCount_append, ownedAddressCount_append]
    have := hcount address
    omega
  · rcases List.mem_append.mp hvalue with hstate | hframe
    · exact List.mem_append_left _ (hmem _ hstate)
    · exact List.mem_append_right _ hframe

/-! ## Constructor allocation -/

/-- Both states allocating the same constructor cell keep `Rel`. -/
theorem Rel.allocateConstructor {logical counted : Runtime.State} (h : Rel logical counted)
    (info : CtorInfo) (fields : List Runtime.Value) :
    Rel (logical.allocateConstructor info fields).1 (counted.allocateConstructor info fields).1 :=
  ⟨⟨h.erasure.locals, fun address object hlookup => by
      by_cases haddress : address = counted.next
      · subst haddress
        rw [State.allocateConstructor_lookup] at hlookup
        cases hlookup
        refine ⟨(HeapObject.initialConstructor info fields).header.references, ?_⟩
        rw [HeapObject.withReferences_eq_self, h.next, State.allocateConstructor_lookup]
      · have hold : counted.heap address = some object := by
          simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ haddress]
            using hlookup
        obtain ⟨references, hghost⟩ := h.erasure.objects address object hold
        refine ⟨references, ?_⟩
        rw [h.next] at haddress
        simpa [State.allocateConstructor, State.allocate,
          Heap.insert_other _ _ _ _ haddress] using hghost⟩,
    by simp [State.allocateConstructor, State.allocate, h.next]⟩

/-- `allocateConstructor` changes no local: the tokens of a checker state stay. -/
theorem tokensOf_allocateConstructor (logical : Runtime.State) (info : CtorInfo)
    (fields : List Runtime.Value) :
    ∀ state : Ownership.State,
      tokensOf (logical.allocateConstructor info fields).1 state = tokensOf logical state
  | [] => rfl
  | (x, var) :: rest => by
      simp only [tokensOf_cons, varTokens, State.read_allocateConstructor,
        tokensOf_allocateConstructor logical info fields rest]

/-- A constructor cell allocated by both states and written to a new variable `x`, whose name no
variable of `state` has and whose kind holds one token, where the object fields `fields` of the
cell are moved out of the frame: `Holds` holds with the token of `x` in place of `fields`.
Requires that the new address `counted.next` is not a reuse cell and that no object of `counted`
outside `cells` has an edge into it. -/
theorem Holds.allocateConstructor {state : Ownership.State} {fields frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state (fields ++ frame) cells logical counted) {x : FVarId} {var : Var}
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name) (htokens : var.kind.tokens = 1)
    (info : CtorInfo) (hcell : counted.next ∉ cells)
    (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    Holds ((x, var) :: state) frame cells
      ((logical.allocateConstructor info fields).1.write x (.heap counted.next))
      ((counted.allocateConstructor info fields).1.write x (.heap counted.next)) := by
  have htok : tokensOf ((logical.allocateConstructor info fields).1.write x (.heap counted.next))
      ((x, var) :: state) = .heap counted.next :: tokensOf logical state := by
    rw [tokensOf_cons, tokensOf_write hfresh, tokensOf_allocateConstructor]
    simp [varTokens, State.read, State.write, htokens]
  have hnot : Runtime.Value.heap counted.next ∉ tokensOf logical state ++ (fields ++ frame) :=
    fun hmem => by
      obtain ⟨object, hobject⟩ := Option.isSome_iff_exists.mp (h.live _ hmem)
      exact Nat.lt_irrefl _ (h.below _ object hobject)
  have hpresent : ∀ address, (counted.heap address).isSome →
      ((counted.allocateConstructor info fields).1.heap address).isSome := by
    intro address hsome
    by_cases haddress : address = counted.next
    · subst haddress
      rw [State.allocateConstructor_lookup]
      rfl
    · simpa [State.allocateConstructor, State.allocate, Heap.insert_other _ _ _ _ haddress]
        using hsome
  refine ⟨⟨(h.rel.allocateConstructor info fields).erasure.write x _,
      (h.rel.allocateConstructor info fields).next⟩,
    counted.allocate_heapBelowNext _ h.below, ?_, ?_, ?_⟩
  · rw [htok, List.cons_append]
    have hcovers : counted.CoversExcept cells (tokensOf logical state ++ fields ++ frame) [] := by
      rw [List.append_assoc]
      exact h.covers
    have hzero : ownedAddressCount counted.next
        (tokensOf logical state ++ fields ++ frame ++ []) = 0 := by
      rw [List.append_nil, List.append_assoc]
      exact ownedAddressCount_eq_zero hnot
    exact State.CoversExcept.allocateConstructor hcovers hcell hzero hedges
  · rw [htok]
    intro address hmem
    rcases List.mem_cons.mp hmem with hsame | hrest
    · cases hsame
      show ((counted.allocateConstructor info fields).1.heap counted.next).isSome = true
      rw [State.allocateConstructor_lookup]
      rfl
    · apply hpresent
      apply h.live
      rcases List.mem_append.mp hrest with hstate | hframe
      · exact List.mem_append_left _ hstate
      · exact List.mem_append_right _ (List.mem_append_right _ hframe)
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, h.nodup⟩
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    exact hfresh entry hentry (congrArg FVarId.name hx)


/-- With every child present and every object below `next`, no object has an edge into the
address `next` that the next allocation takes. -/
theorem ChildrenPresent.heapOwnedCountExcept_next {counted : Runtime.State}
    (hchildren : ChildrenPresent counted) (hbelow : counted.HeapBelowNext)
    (cells : List Address) : counted.heapOwnedCountExcept cells counted.next = 0 := by
  have hzero : ∀ source, counted.heap.ownedContribution source counted.next = 0 := by
    intro source
    unfold Heap.ownedContribution
    split
    · rfl
    · next object hobject =>
        obtain ⟨children, hsync, hpresent⟩ := hchildren source object hobject
        simp only [HeapObject.synchronousOwnedCount, hsync]
        apply ownedAddressCount_eq_zero
        intro hmem
        obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (hpresent _ hmem)
        exact Nat.lt_irrefl _ (hbelow _ found hfound)
  have hbound : ∀ bound, counted.heap.ownedCountUpToExcept cells bound counted.next = 0 := by
    intro bound
    induction bound with
    | zero => rfl
    | succ bound ih =>
        simp only [Heap.ownedCountUpToExcept, ih, hzero]
        split <;> rfl
  exact hbound counted.next

/-! ## The checker's acceptance at each construct -/

/-- The checker accepts `let decl; next` with `fuel + 1` when `letValue` accepts `decl` with the
state `state'` and the checker accepts `next` from `state'` with `fuel`. -/
theorem checkCodeWithFuel_let {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {decl : LetDecl .impure} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out) :
    ∃ state', letValue ctx state decl = .ok state' ∧
      checkCodeWithFuel fuel ctx state' next = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · exact ⟨_, ‹_›, h⟩

/-- `requireReference` finds the kind of `x` in the state. -/
theorem get?_of_requireReference {state : Ownership.State} {x : FVarId} {var : Var}
    (h : requireReference state x = .ok var) : state.get? x = some var := by
  simp only [requireReference, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact get?_of_requireAlive ‹_›)

/-- `requireCounted` finds the kind of `x` in the state. -/
theorem get?_of_requireCounted {state : Ownership.State} {x : FVarId} {var : Var}
    (h : requireCounted state x = .ok var) : state.get? x = some var := by
  simp only [requireCounted] at h
  split at h
  · split at h
    · cases h
      assumption
    · exact get?_of_requireReference h
  · exact get?_of_requireReference h

/-- The checker accepts `return x` when `consume state x` gives a state with `noTokens`. -/
theorem checkCodeWithFuel_return {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.return x) = .ok out) :
    ∃ state', consume state x = .ok state' ∧ noTokens state' = true := by
  simp only [checkCodeWithFuel, bind, Except.bind, discard, Functor.mapConst, require] at h
  repeat' split at h
  all_goals try (cases h; done)
  rename_i _ _ _ _ state' hconsume _ _ hrequire
  refine ⟨state', hconsume, ?_⟩
  by_cases hno : noTokens state' = true
  · exact hno
  · simp [hno] at hrequire

/-- The checker accepts `inc x n c p; next` with `fuel + 1` when `x` has a record `var`, and it
accepts `next` with `fuel` either after giving `x` the record `{ var with kind }` for a kind
`kind`, not `flag`, that holds references and has `n` more tokens, or from the same state. The new
record keeps the facts of `var` other than its kind, and a new borrowed kind keeps the backers of
the old one. -/
theorem checkCodeWithFuel_increment_kind {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.inc x count check persistent next) = .ok out) :
    ∃ var, state.get? x = some var ∧
      ((∃ kind : Kind, (kind == .flag) = false ∧ takesToken kind = true ∧
          kind.tokens = var.kind.tokens + count ∧
          (∀ backers tokens, kind = .borrowed backers tokens →
            ∃ tokens', var.kind = .borrowed backers tokens') ∧
          checkCodeWithFuel fuel ctx (state.set x { var with kind }) next = .ok out) ∨
        checkCodeWithFuel fuel ctx state next = .ok out) := by
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i var hreference
    refine ⟨var, get?_of_requireCounted hreference, ?_⟩
    split at h
    · cases h
    · split at h
      · refine .inl ⟨_, rfl, rfl, ?_, fun _ _ hk => ?_, h⟩
        · simp [Kind.tokens, *]
        · cases hk
      · refine .inl ⟨_, rfl, rfl, ?_, fun _ _ hk => ?_, h⟩
        · simp [Kind.tokens, *]
        · cases hk
          exact ⟨_, ‹_›⟩
      · exact .inr h

/-- The checker accepts `inc x n c p; next` with `fuel + 1` when `x` has a kind `var`, and the
checker accepts `next` with `fuel` either after giving `x` a kind `var'`, not `flag`, that holds
references and has `n` more tokens, or from the same state. -/
theorem checkCodeWithFuel_increment {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.inc x count check persistent next) = .ok out) :
    ∃ var, state.get? x = some var ∧
      ((∃ var', (var'.kind == .flag) = false ∧ takesToken var'.kind = true ∧
          var'.kind.tokens = var.kind.tokens + count ∧
          checkCodeWithFuel fuel ctx (state.set x var') next = .ok out) ∨
        checkCodeWithFuel fuel ctx state next = .ok out) := by
  obtain ⟨var, hget, ⟨kind, hflag, htakes, htokens, -, hnext⟩ | hnext⟩ :=
    checkCodeWithFuel_increment_kind h
  · exact ⟨var, hget, .inl ⟨{ var with kind }, hflag, htakes, htokens, hnext⟩⟩
  · exact ⟨var, hget, .inr hnext⟩

/-- The checker accepts `dec x n c p o; next` with `fuel + 1` when `n = 1`, `x` has a kind `var`,
and the checker accepts `next` with `fuel` after giving `x` a kind `var'` with one token less,
from the same state, or (when `x` is a reset token) after giving `x` the kind `owned 0`. -/
theorem checkCodeWithFuel_decrement {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {next : Code .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out) :
    count = 1 ∧ ∃ var, state.get? x = some var ∧
      ((∃ var', var'.kind.tokens + 1 = var.kind.tokens ∧
          checkCodeWithFuel fuel ctx (state.set x var') next = .ok out) ∨
        checkCodeWithFuel fuel ctx state next = .ok out ∨
        ∃ origin size, var.kind = .token none origin size ∧
          checkCodeWithFuel fuel ctx (state.set x { var with kind := .owned 0 }) next =
            .ok out) := by
  simp only [checkCodeWithFuel, bind, Except.bind, require] at h
  split at h
  · cases h
  · rename_i hcount
    split at hcount
    · rename_i hone
      refine ⟨by simpa using hone, ?_⟩
      split at h
      · cases h
      · rename_i var hlookup
        split at h
        · exact ⟨var, get?_of_lookup hlookup, .inr (.inr ⟨_, _, ‹_›, h⟩)⟩
        · cases h
        · split at h
          · cases h
          · rename_i var' hreference
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · exact ⟨var', get?_of_requireCounted hreference, .inr (.inl h)⟩
                · split at h
                  · cases h
                  · rename_i hconsume
                    obtain ⟨var0, hget0, ⟨-, -, rfl⟩ | ⟨var1, htokens, -, -, rfl⟩⟩ :=
                      consume_eq_ok hconsume
                    · exact ⟨var0, hget0, .inr (.inl h)⟩
                    · exact ⟨var0, hget0, .inl ⟨var1, htokens, h⟩⟩
    · cases hcount

/-- A fold in `Except` that succeeds applies its step successfully to every element, from some
accumulator. -/
theorem foldlM_ok_mem {α β ε : Type} {f : β → α → Except ε β} :
    ∀ {list : List α} {init result : β}, list.foldlM f init = .ok result →
      ∀ a ∈ list, ∃ acc b, f acc a = .ok b
  | [], _, _, _, _, hmem => absurd hmem List.not_mem_nil
  | x :: xs, init, result, h, a, hmem => by
      simp only [List.foldlM_cons, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i b hb
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨init, b, hb⟩
        · exact foldlM_ok_mem h a hmem

/-- The checker accepts `cases x` with `fuel + 1`, where `x` is not a `resetjp` flag, when it
accepts the code of every alternative `alt` with `fuel` from `refineAlt state x alt`. -/
theorem checkCodeWithFuel_cases {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {cases : Cases .impure} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.cases cases) = .ok out)
    (hplain : ∀ var, state.get? cases.discr = some var → (var.kind == .flag) = false) :
    ∀ alt ∈ cases.alts.toList, ∃ out',
      checkCodeWithFuel fuel ctx (refineAlt state cases.discr alt) (altCode alt) = .ok out' := by
  intro alt halt
  simp only [checkCodeWithFuel, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i var halive
    split at h
    · rename_i hflag
      rw [hplain var (get?_of_requireAlive halive)] at hflag
      cases hflag
    · split at h
      · cases h
      · obtain ⟨acc, b, hb⟩ := foldlM_ok_mem h alt halt
        split at hb
        · cases hb
        · exact ⟨_, ‹_›⟩

/-! ## Steps: the checker's acceptance and `Holds` together -/

/-- `let x := y.i; next` accepted by the checker with `fuel + 1`, where no variable of `state` has
the name of `x`: after both states write the same value to `x`, the checker accepts `next` with
`fuel` from a state for which `Holds` holds. -/
theorem Holds.check_objectProjection {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure} {index : Nat}
    {object : FVarId} {next : Code .impure} {out : Out}
    (hdecl : decl.value = .oproj index object)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) (value : Runtime.Value) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame cells (logical.write decl.fvarId value)
        (counted.write decl.fvarId value) := by
  obtain ⟨state', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  exact ⟨state', hnext, h.objectProjection hdecl hvalue hfresh value⟩

/-- `let x := l; next` (a literal) or `let x := ◾; next` of a type that is not a reference,
accepted by the checker with `fuel + 1`, where no variable of `state` has the name of `x`: after
both states write the same value to `x`, the checker accepts `next` with `fuel` from a state for
which `Holds` holds. -/
theorem Holds.check_letScalar {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure}
    {next : Code .impure} {out : Out}
    (hdecl : (∃ lit, decl.value = .lit lit) ∨ decl.value = .erased)
    (htype : refType decl.type = none)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) (value : Runtime.Value) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame cells (logical.write decl.fvarId value)
        (counted.write decl.fvarId value) := by
  obtain ⟨state', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  exact ⟨state', hnext, h.letScalar hdecl htype hvalue hfresh value⟩

/-- `inc x n c; next`, not persistent, accepted by the checker with `fuel + 1`, given the counted
increment of the value of `x` by `n`: the checker accepts `next` with `fuel` from a state for
which `Holds` holds after the increment. -/
theorem Holds.check_increment {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted counted' : Runtime.State}
    (h : Holds state frame cells logical counted) {x : FVarId} {count : Nat} {check : Bool}
    {next : Code .impure} {out : Out} {value : Runtime.Value}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.inc x count check false next) = .ok out)
    (hread : logical.read x = some value)
    (hincrement : Increment value count check false counted counted') :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame cells logical counted' := by
  obtain ⟨var, hget, ⟨var', -, -, htokens, hnext⟩ | hnext⟩ := checkCodeWithFuel_increment hcheck
  · exact ⟨_, hnext, h.increment hget htokens hread hincrement⟩
  · exact ⟨_, hnext, h.increment_same hincrement⟩

/-- `return x` accepted by the checker with `fuel + 1`: the tokens of `state` are, up to order, a
sublist `added` of the value of `x`, and `Holds` holds for the empty checker state with `added`
in front of the frame. -/
theorem Holds.check_return {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {x : FVarId} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.return x) = .ok out) :
    ∃ added, added.Sublist (logical.read x).toList ∧
      Holds [] (added ++ frame) cells logical counted := by
  obtain ⟨state', hconsume, hno⟩ := checkCodeWithFuel_return hcheck
  exact h.return hconsume hno

/-- `cases x` accepted by the checker with `fuel + 1`, where `x` is not a `resetjp` flag: for
every alternative, the checker accepts its code with `fuel` from a state for which `Holds`
holds. -/
theorem Holds.check_cases {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {cases : Cases .impure} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.cases cases) = .ok out)
    (hplain : ∀ var, state.get? cases.discr = some var → (var.kind == .flag) = false) :
    ∀ alt ∈ cases.alts.toList, ∃ state' out',
      checkCodeWithFuel fuel ctx state' (altCode alt) = .ok out' ∧
        Holds state' frame cells logical counted := by
  intro alt halt
  obtain ⟨out', hnext⟩ := checkCodeWithFuel_cases hcheck hplain alt halt
  exact ⟨_, out', hnext, h.cases cases.discr alt⟩

/-- `dec x 1 c; next`, not persistent, at every known object count, accepted by the checker with
`fuel + 1`, where the checker takes a token of `x` (the first case of
`checkCodeWithFuel_decrement`), given the counted decrement of the value of `x`: with no reuse
cells, the checker accepts `next` with `fuel` from a state for which `Holds` holds after the
decrement. -/
theorem Holds.check_decrement {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted counted' : Runtime.State}
    (h : Holds state frame [] logical counted) {x : FVarId} {count : Nat} {check : Bool}
    {knownObjects : Option Nat}
    {next : Code .impure} {out : Out} {value : Runtime.Value} {var var' : Var}
    (hget : state.get? x = some var) (htokens : var'.kind.tokens + 1 = var.kind.tokens)
    (hnext : checkCodeWithFuel fuel ctx (state.set x var') next = .ok out)
    (hread : logical.read x = some value)
    (hdecrement : ReferenceDecrement value count check false knownObjects counted counted') :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame [] logical counted' :=
  ⟨_, hnext, h.decrement hget htokens hread hdecrement⟩

/-- Whether `consume state x` takes a token of `x`: `x` is in `state` with a kind that
`takesToken`. -/
def takesTokenAt (state : Ownership.State) (x : FVarId) : Bool :=
  match state.get? x with
  | some var => takesToken var.kind
  | none => false

/-- The tokens that `consumeArgs state args` takes when `logical` holds the values: the value of
each variable argument `x` with `takesTokenAt state x`, in order. -/
def argTokens (logical : Runtime.State) (state : Ownership.State) :
    List (Arg .impure) → List Runtime.Value
  | [] => []
  | .fvar x :: args =>
      (if takesTokenAt state x then (logical.read x).toList else []) ++
        argTokens logical state args
  | _ :: args => argTokens logical state args

/-- Setting a variable `x` of a state without duplicate variables to an entry whose kind
`takesToken` exactly when the old one's does changes `takesTokenAt` nowhere. -/
theorem takesTokenAt_set {x : FVarId} {var var' : Var}
    (htakes : takesToken var'.kind = takesToken var.kind) :
    ∀ {state : Ownership.State}, (state.map (·.1)).Nodup → state.get? x = some var →
      ∀ y, takesTokenAt (state.set x var') y = takesTokenAt state y
  | [], _, hget, _ => by simp [Ownership.State.get?] at hget
  | (z, w) :: rest, hnodup, hget, y => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      rw [get?_cons] at hget
      unfold takesTokenAt
      rw [set_cons]
      cases hzx : (z == x)
      · simp only [hzx, Bool.false_eq_true, ↓reduceIte] at hget ⊢
        have ih := takesTokenAt_set htakes hnodup.2 hget y
        unfold takesTokenAt at ih
        rw [get?_cons, get?_cons]
        cases hzy : (z == y)
        · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
        · rfl
      · simp only [hzx, ↓reduceIte, Option.some.injEq] at hget ⊢
        have hz : z = x := (fvarId_beq_iff z x).mp hzx
        subst hz hget
        rw [set_of_not_mem z var' rest hnodup.1, get?_cons, get?_cons]
        cases hzy : (z == y)
        · rfl
        · simpa only [↓reduceIte] using htakes

/-- `consume state x` accepted by the checker, for a state without duplicate variables, changes
`takesTokenAt` nowhere. -/
theorem takesTokenAt_consume {state state' : Ownership.State} {x : FVarId}
    (hnodup : (state.map (·.1)).Nodup) (hconsume : consume state x = .ok state') :
    ∀ y, takesTokenAt state' y = takesTokenAt state y := by
  obtain ⟨var, hget, ⟨-, -, rfl⟩ | ⟨var', -, htakes, htakes', rfl⟩⟩ := consume_eq_ok hconsume
  · exact fun _ => rfl
  · exact takesTokenAt_set (htakes'.trans htakes.symm) hnodup hget

/-- `argTokens` depends on the checker state only through `takesTokenAt`. -/
theorem argTokens_congr {logical : Runtime.State} {state state' : Ownership.State}
    (htakes : ∀ y, takesTokenAt state' y = takesTokenAt state y) :
    ∀ args : List (Arg .impure), argTokens logical state' args = argTokens logical state args
  | [] => rfl
  | .fvar x :: args => by
      simp only [argTokens, htakes x, argTokens_congr htakes args]
  | .erased :: args => argTokens_congr htakes args
  | .type _ _ :: args => argTokens_congr htakes args

/-- `consume state x` accepted by the checker: `Holds` holds for the new state with the token it
takes, the value of `x` if `takesTokenAt state x` and nothing otherwise, in front of the
frame. -/
theorem Holds.consume {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {x : FVarId}
    (hconsume : consume state x = .ok state') :
    Holds state' ((if takesTokenAt state x then (logical.read x).toList else []) ++ frame) cells
      logical counted := by
  obtain ⟨var, hget, ⟨-, htakes, rfl⟩ | ⟨var', htokens, htakes, -, rfl⟩⟩ :=
    consume_eq_ok hconsume
  · simp only [takesTokenAt, hget, htakes, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact h
  · simp only [takesTokenAt, hget, htakes, ↓reduceIte]
    obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' h.nodup hget
    have hnodup : ((state.set x var').map (·.1)).Nodup := by rw [keys_set]; exact h.nodup
    cases hread : logical.read x with
    | none =>
        refine h.perm ?_ hnodup
        simp only [varTokens, hread, List.nil_append] at hbefore hafter
        simp only [Option.toList_none, List.nil_append]
        exact (hafter.append_right frame).trans (hbefore.append_right frame).symm
    | some value =>
        refine h.perm ?_ hnodup
        simp only [varTokens, hread] at hbefore hafter
        rw [← htokens, List.replicate_succ] at hbefore
        refine ((hafter.append_right _).trans ?_).trans (hbefore.append_right frame).symm
        simp only [Option.toList_some, List.cons_append, List.nil_append]
        exact List.perm_middle

/-- `consumeArgs state args` accepted by the checker: `Holds` holds for the new state with the
tokens `argTokens logical state args` in front of the frame. -/
theorem Holds.consumeArgs {cells : List Address} {logical counted : Runtime.State} :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State} {frame : List Runtime.Value},
      Holds state frame cells logical counted → consumeArgs state args = .ok state' →
        Holds state' (argTokens logical state args ++ frame) cells logical counted
  | [], _, _, _, h, hconsume => by
      cases hconsume
      exact h
  | .fvar x :: args, state, state', frame, h, hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle =>
          have hholds := Holds.consumeArgs (h.consume hmiddle) hconsume
          rw [argTokens_congr (takesTokenAt_consume h.nodup hmiddle)] at hholds
          refine hholds.perm ?_ hholds.nodup
          simp only [argTokens, List.append_assoc]
          exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  | .erased :: args, _, _, _, h, hconsume => Holds.consumeArgs (args := args) h hconsume
  | .type _ _ :: args, _, _, _, h, hconsume => Holds.consumeArgs (args := args) h hconsume

/-- `consumeArgs` keeps the variables. -/
theorem keys_consumeArgs :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Ownership.consumeArgs state args = .ok state' → state'.map (·.1) = state.map (·.1)
  | [], _, _, hconsume => by cases hconsume; rfl
  | .fvar x :: args, state, state', hconsume => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle =>
          rw [keys_consumeArgs hconsume]
          obtain ⟨var, -, ⟨-, -, rfl⟩ | ⟨var', -, -, -, rfl⟩⟩ := consume_eq_ok hmiddle
          · rfl
          · exact keys_set x var' state
  | .erased :: args, _, _, hconsume => keys_consumeArgs (args := args) hconsume
  | .type _ _ :: args, _, _, hconsume => keys_consumeArgs (args := args) hconsume

/-- The checker's `let x := ctor info args`: `consumeArgs` accepts the arguments, and `x` gets,
for a constructor with fields (`info.isRef`), the kind of a new reference that is known to be a
pointer to a cell of `info`, and otherwise (`box(cidx)`) kind `scalar`. -/
theorem letValue_of_constructor {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {info : CtorInfo} {args : Array (Arg .impure)}
    (hdecl : decl.value = .ctor info args) (h : letValue ctx state decl = .ok state') :
    ∃ middle, Ownership.consumeArgs state args.toList = .ok middle ∧
      state' = (decl.fvarId, if info.isRef then
        { freshVar decl.type with definite := true, ctor? := some info }
        else { kind := .scalar, ctor? := some info }) :: middle := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, ‹_›, by rw [ite_eq_left ‹_›]⟩)
    | (cases h; exact ⟨_, ‹_›, by rw [ite_eq_right ‹_›]⟩)

/-- `Holds` for a state with `x` in front gives `Holds` with an entry for `x` that holds no
token instead. -/
theorem Holds.dropHead {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State} {x : FVarId} {var var' : Var}
    (h : Holds ((x, var) :: state) frame cells logical counted) (htokens : var'.kind.tokens = 0) :
    Holds ((x, var') :: state) frame cells logical counted := by
  have hnil : varTokens logical x var' = [] := by
    unfold varTokens
    split <;> simp [htokens]
  refine h.mono (fun address => ?_) (fun value hvalue => ?_) h.nodup
  · rw [tokensOf_cons, tokensOf_cons, hnil, List.nil_append, List.append_assoc,
      ownedAddressCount_append address (varTokens logical x var)]
    omega
  · rw [tokensOf_cons, hnil, List.nil_append] at hvalue
    rw [tokensOf_cons, List.append_assoc]
    exact List.mem_append_right _ hvalue

/-- `consumeArgs` keeps a name that no variable of the state has out of the new state. -/
theorem fresh_consumeArgs {state state' : Ownership.State} {args : List (Arg .impure)}
    {name : Name} (hconsume : Ownership.consumeArgs state args = .ok state')
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ name) : ∀ entry ∈ state', entry.1.name ≠ name := by
  intro entry hentry
  have hkey : entry.1 ∈ state.map (·.1) := by
    rw [← keys_consumeArgs hconsume]
    exact List.mem_map.mpr ⟨entry, hentry, rfl⟩
  obtain ⟨found, hfound, hsame⟩ := List.mem_map.mp hkey
  rw [← hsame]
  exact hfresh found hfound

/-- `Holds` with `moved` in front of the frame gives `Holds` with `fields` in front of the frame
when, at every counted object of `counted`, `fields` has at most as many owning occurrences as
`moved`, and every address that `fields` points to is in the heap of `counted`. -/
theorem Holds.replaceFront {state : Ownership.State} {moved fields frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state (moved ++ frame) cells logical counted)
    (hcount : ∀ address object references, counted.heap address = some object →
      object.header.references.count? = some references →
      ownedAddressCount address fields ≤ ownedAddressCount address moved)
    (hlive : ∀ address, Runtime.Value.heap address ∈ fields → (counted.heap address).isSome) :
    Holds state (fields ++ frame) cells logical counted := by
  refine ⟨h.rel, h.below, fun address object references hlookup hreferences => ?_,
    fun address hmem => ?_, h.nodup⟩
  · have hcovered := h.covers address object references hlookup hreferences
    have hle := hcount address object references hlookup hreferences
    simp only [ownedAddressCount_append] at hcovered ⊢
    omega
  · rcases List.mem_append.mp hmem with hstate | hrest
    · exact h.live _ (List.mem_append_left _ hstate)
    · rcases List.mem_append.mp hrest with hfield | hframe
      · exact hlive address hfield
      · exact h.live _ (List.mem_append_right _ (List.mem_append_right _ hframe))

/-- `let x := ctor info args; next` of a constructor with fields, accepted by the checker with
`fuel + 1`, where no variable of `state` has the name of `x`: the checker accepts `next` with
`fuel` from a state `state'`, in which `x` holds one token of the cell if its type is a reference
type and none otherwise. For object fields `fields` that point only into the heap of `counted`
and own each counted object of `counted` at most as often as the tokens
`argTokens logical state args` that `consumeArgs` takes, when the new address `counted.next` is
not a reuse cell and no object of `counted` outside `cells` has an edge into it, `Holds` holds for
`state'` after both states allocate the cell and write it to `x`. -/
theorem Holds.check_constructor {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = true)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      ∀ fields : List Runtime.Value,
        (∀ address object references, counted.heap address = some object →
          object.header.references.count? = some references →
          ownedAddressCount address fields ≤
            ownedAddressCount address (argTokens logical state args.toList)) →
        (∀ address, Runtime.Value.heap address ∈ fields → (counted.heap address).isSome) →
        counted.next ∉ cells → counted.heapOwnedCountExcept cells counted.next = 0 →
        Holds state' frame cells
          ((logical.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next))
          ((counted.allocateConstructor info fields).1.write decl.fvarId (.heap counted.next)) := by
  obtain ⟨state'', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hvalue
  have hholds := h.consumeArgs hconsume
  refine ⟨_, hnext, fun fields hfields hlive hcell hedges => ?_⟩
  rw [ite_eq_left hinfo]
  have hfresh' := fresh_consumeArgs hconsume hfresh
  unfold freshVar
  cases refType decl.type with
  | none =>
      exact ((hholds.replaceFront hfields hlive).allocateConstructor (var := { kind := .owned 1 })
        hfresh' rfl info hcell hedges).dropHead rfl
  | some _ =>
      exact (hholds.replaceFront hfields hlive).allocateConstructor hfresh' rfl info hcell hedges

/-- `let x := ctor info args; next` of a constructor without fields (`box(cidx)`), accepted by the
checker with `fuel + 1`, where no variable of `state` has the name of `x`: the checker accepts
`next` with `fuel` from a state `state'`, and `Holds` holds for `state'` with the tokens
`argTokens logical state args` that `consumeArgs` takes in front of the frame, after both states
write the same value to `x`. -/
theorem Holds.check_box {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = false)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) (value : Runtime.Value) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' (argTokens logical state args.toList ++ frame) cells
        (logical.write decl.fvarId value) (counted.write decl.fvarId value) := by
  obtain ⟨state'', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨middle, hconsume, rfl⟩ := letValue_of_constructor hdecl hvalue
  refine ⟨_, hnext, ?_⟩
  rw [ite_eq_right (by simp [hinfo])]
  exact (h.consumeArgs hconsume).push (fresh_consumeArgs hconsume hfresh) rfl value

/-! ## The site of a jump

`transfer` moves the tokens of the variable arguments of the owned parameters of the join point
(`transferArgs`); `normalize` keeps the tokens. -/

/-- The arguments of a jump whose tokens `transfer` moves, from the entry kind of each
parameter: the variable arguments of the parameters whose entry kind is `owned`. -/
def transferArgs : List (Var × Arg .impure) → List (Arg .impure)
  | [] => []
  | (entry, arg) :: rest =>
      match entry.kind, arg with
      | .owned _, .fvar x => .fvar x :: transferArgs rest
      | _, _ => transferArgs rest

/-- `transfer` accepted by the checker consumes the arguments `transferArgs`. -/
theorem consumeArgs_of_transfer :
    ∀ {pairs : List (Var × Arg .impure)} {state state' : Ownership.State},
      transfer state pairs = .ok state' → consumeArgs state (transferArgs pairs) = .ok state'
  | [], _, _, h => h
  | (entry, arg) :: rest, state, state', h => by
      obtain ⟨kind, definite, ctor?, field?, slot?, known?⟩ := entry
      cases kind <;> cases arg <;>
        simp only [transfer, transferArgs, bind, Except.bind, pure, Except.pure] at h ⊢
      all_goals first
        | exact consumeArgs_of_transfer h
        | skip
      rename_i x
      simp only [consumeArgs, bind, Except.bind]
      split at h
      · cases h
      · split at h
        · cases h
        · exact consumeArgs_of_transfer h

/-- `transfer state pairs` accepted by the checker: `Holds` holds for the new state with the
tokens it takes, `argTokens logical state (transferArgs pairs)`, in front of the frame. -/
theorem Holds.transfer {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {pairs : List (Var × Arg .impure)}
    (htransfer : Ownership.transfer state pairs = .ok state') :
    Holds state' (argTokens logical state (transferArgs pairs) ++ frame) cells logical counted :=
  h.consumeArgs (consumeArgs_of_transfer htransfer)

/-- `get?` finds every entry of a state without repeated variables. -/
theorem get?_of_mem :
    ∀ {state : Ownership.State} {x : FVarId} {var : Var}, (state.map (·.1)).Nodup →
      (x, var) ∈ state → state.get? x = some var
  | [], _, _, _, hmem => by cases hmem
  | (y, w) :: rest, x, var, hnodup, hmem => by
      rw [List.map_cons, List.nodup_cons] at hnodup
      rw [get?_cons]
      rcases List.mem_cons.mp hmem with heq | hrest
      · have hx : x = y := congrArg Prod.fst heq
        have hv : var = w := congrArg Prod.snd heq
        subst hx hv
        simp
      · have hne : (y == x) = false := by
          cases hb : (y == x)
          · rfl
          · refine absurd ?_ hnodup.1
            rw [(fvarId_beq_iff y x).mp hb]
            exact List.mem_map.mpr ⟨(x, var), hrest, rfl⟩
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact get?_of_mem hnodup.2 hrest

/-- A variable that is not alive (`State.alive`) holds no token. -/
theorem tokens_eq_zero_of_alive_eq_false {state : Ownership.State} {x : FVarId} {var : Var}
    (hget : state.get? x = some var) (halive : State.alive state x = false) :
    var.kind.tokens = 0 := by
  unfold State.alive aliveWithFuel at halive
  rw [hget] at halive
  cases hkind : var.kind <;> simp [hkind, Kind.tokens] at halive ⊢
  · omega
  · exact halive.1

/-- Mapping the entries of a checker state by `f`, which keeps the variable and the number of
tokens of each entry, keeps the tokens. -/
theorem tokensOf_map {logical : Runtime.State} {f : FVarId × Var → FVarId × Var} :
    ∀ {state : Ownership.State},
      (∀ entry ∈ state, (f entry).1 = entry.1 ∧ (f entry).2.kind.tokens = entry.2.kind.tokens) →
      tokensOf logical (state.map f) = tokensOf logical state
  | [], _ => rfl
  | (x, var) :: rest, hf => by
      obtain ⟨hkey, htokens⟩ := hf (x, var) List.mem_cons_self
      have hhead : f (x, var) = (x, (f (x, var)).2) := Prod.ext hkey rfl
      rw [List.map_cons, hhead, tokensOf_cons, tokensOf_cons,
        tokensOf_map fun entry hmem => hf entry (List.mem_cons_of_mem _ hmem)]
      simp only [varTokens, htokens]

/-- Mapping the entries of a checker state by `f`, which keeps the variable of each entry, keeps
the variables. -/
theorem keys_map {f : FVarId × Var → FVarId × Var} :
    ∀ {state : Ownership.State}, (∀ entry ∈ state, (f entry).1 = entry.1) →
      (state.map f).map (·.1) = state.map (·.1)
  | [], _ => rfl
  | entry :: rest, hf => by
      rw [List.map_cons, List.map_cons, List.map_cons, hf entry List.mem_cons_self,
        keys_map fun other hmem => hf other (List.mem_cons_of_mem _ hmem)]

/-- `normalize` keeps the tokens of a state without repeated variables. -/
theorem tokensOf_normalize (logical : Runtime.State) {state : Ownership.State}
    (hnodup : (state.map (·.1)).Nodup) :
    tokensOf logical (normalize state) = tokensOf logical state := by
  unfold normalize
  refine tokensOf_map fun entry hmem => ?_
  obtain ⟨x, var⟩ := entry
  dsimp only
  split
  · next halive =>
      refine ⟨rfl, ?_⟩
      show (Kind.owned 0).tokens = var.kind.tokens
      exact (tokens_eq_zero_of_alive_eq_false (get?_of_mem hnodup hmem)
        (by simpa using halive)).symm
  · split <;> simp [Kind.tokens, *]

/-- `normalize` keeps the variables. -/
theorem keys_normalize (state : Ownership.State) :
    (normalize state).map (·.1) = state.map (·.1) := by
  unfold normalize
  refine keys_map fun entry _ => ?_
  obtain ⟨x, var⟩ := entry
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- `normalize` keeps `Holds`. -/
theorem Holds.normalize {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) :
    Holds (Ownership.normalize state) frame cells logical counted :=
  h.perm (by rw [tokensOf_normalize logical h.nodup]) (by rw [keys_normalize]; exact h.nodup)

/-- The site of a jump in the checker: after `transfer state pairs`, accepted by the checker, and
`normalize`, `Holds` holds with the tokens that `transfer` takes in front of the frame. -/
theorem Holds.jumpSite {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {pairs : List (Var × Arg .impure)}
    (htransfer : Ownership.transfer state pairs = .ok state') :
    Holds (Ownership.normalize state') (argTokens logical state (transferArgs pairs) ++ frame) cells
      logical counted :=
  (h.transfer htransfer).normalize

/-- The entry kinds that the checker gives the parameters of the join point `join` at a jump with
the arguments `args` in check mode (`jump`): the kind of each parameter in the entry state of the
witness, and `owned 0` for a parameter that it does not record. -/
def entryParams (join : Join) (args : List (Arg .impure)) : List Var :=
  (join.params.zip args).map fun (param, _) =>
    (join.entry.lookup param.fvarId).getD { kind := .owned 0 }

/-- The checker accepts `jmp target args` with `fuel + 1` in check mode: `target` is a join point
`join` of the context, `transfer` with the entry kinds `entryParams join args` of its parameters
gives a state `state'`, after `normalize` the variables of `state'` outside the domain of `join`
hold no tokens, and each variable in the domain has a record in the entry state of `join` that it
`agrees` with, or that is `owned n` for a `box(cidx)`, and that it `implies`; and `args` has as
many entries as `join` has parameters. -/
theorem checkCodeWithFuel_jump {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {target : FVarId} {args : Array (Arg .impure)} {out : Out}
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) :
    ∃ join state', ctx.joins.lookup target = some join ∧
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      noTokens ((Ownership.normalize state').filter fun entry =>
        !join.domain.contains entry.1) = true ∧
      ((Ownership.normalize state').filter fun entry => join.domain.contains entry.1).all
        (fun (x, var) => match join.entry.lookup x with
          | some entry => (var.kind.agrees entry.kind ||
              var.isBox && entry.kind matches .owned _) && var.implies entry
          | none => false) = true ∧
      join.params.length = args.toList.length := by
  simp only [checkCodeWithFuel] at h
  cases hjoin : List.lookup target ctx.joins with
  | none => simp [hjoin] at h
  | some join =>
  simp only [hjoin, jump, hsearch, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, harity, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨state', htransfer, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, hleak, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, hvisible, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  refine ⟨join, state', rfl, htransfer, ?_, ?_, ?_⟩
  · unfold require at hleak
    split at hleak
    · assumption
    · cases hleak
  · unfold require at hvisible
    split at hvisible
    · assumption
    · cases hvisible
  · unfold require at harity
    split at harity
    · next hlength => exact beq_iff_eq.mp hlength
    · cases harity

/-- The tokens of a checker state are those of the entries for which `p` holds and those of the
others. -/
theorem tokensOf_filter_perm (logical : Runtime.State) (p : FVarId × Var → Bool) :
    ∀ state : Ownership.State, (tokensOf logical state).Perm
      (tokensOf logical (state.filter p) ++ tokensOf logical (state.filter fun entry => !p entry))
  | [] => .refl _
  | (x, var) :: rest => by
      have ih := tokensOf_filter_perm logical p rest
      by_cases hp : p (x, var) = true
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          tokensOf_cons, List.append_assoc]
        exact ih.append_left _
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_false, Bool.false_eq_true,
          tokensOf_cons]
        exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)

/-- Dropping the entries of a checker state that hold no tokens (`noTokens` of the entries for
which `p` does not hold) keeps `Holds`. -/
theorem Holds.filter {state : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) (p : FVarId × Var → Bool)
    (hno : noTokens (state.filter fun entry => !p entry) = true) :
    Holds (state.filter p) frame cells logical counted := by
  refine h.perm ?_ ?_
  · have hperm := tokensOf_filter_perm logical p state
    rw [tokensOf_eq_nil_of_noTokens logical hno, List.append_nil] at hperm
    exact hperm.symm.append_right _
  · exact h.nodup.sublist ((List.filter_sublist).map _)

/-- `jmp target args`, accepted by the checker with `fuel + 1` in check mode, from a state for
which `Holds` holds: `target` is a join point `join` of the context, `transfer` with the entry
kinds `entryParams join args` of its parameters gives a state `state'`, and `Holds` holds for the
variables of `normalize state'` in the domain of `join`, with the tokens that `transfer` takes in
front of the frame. -/
theorem Holds.check_jump {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {target : FVarId}
    {args : Array (Arg .impure)} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) :
    ∃ join state', ctx.joins.lookup target = some join ∧
      Ownership.transfer state ((entryParams join args.toList).zip args.toList) = .ok state' ∧
      Holds ((Ownership.normalize state').filter fun entry => join.domain.contains entry.1)
        (argTokens logical state (transferArgs ((entryParams join args.toList).zip args.toList)) ++
          frame) cells logical counted := by
  obtain ⟨join, state', hjoin, htransfer, hno, -⟩ := checkCodeWithFuel_jump hcheck hsearch
  exact ⟨join, state', hjoin, htransfer, (h.jumpSite htransfer).filter _ hno⟩

/-! ## Binding the parameters of a join point -/

/-- A new variable `x`, whose name no variable of `state` has, whose tokens `moved` (as many
copies of `value` as its record `var` holds tokens) are at the front of the frame: `Holds` holds
with `x` in front of `state` and the rest of the frame after both states write `value` to `x`. -/
theorem Holds.pushFrame {state : Ownership.State} {moved frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state (moved ++ frame) cells logical counted)
    {x : FVarId} {var : Var} (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    {value : Runtime.Value} (hmoved : List.replicate var.kind.tokens value = moved) :
    Holds ((x, var) :: state) frame cells (logical.write x value) (counted.write x value) := by
  have hpush := h.push (var := { kind := .scalar }) hfresh rfl value
  refine hpush.perm ?_ hpush.nodup
  have hread : (logical.write x value).read x = some value := by
    simp [State.read, State.write]
  have hzero : ({ kind := .scalar } : Var).kind.tokens = 0 := rfl
  rw [tokensOf_cons, tokensOf_cons, tokensOf_write hfresh]
  simp only [varTokens, hread, hmoved, hzero, List.replicate_zero, List.nil_append,
    List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

/-- The tokens of parameters with the records `records` bound to the values `values`: for each
parameter, as many copies of its value as its record holds tokens. -/
def boundTokens : List Var → List Runtime.Value → List Runtime.Value
  | record :: records, value :: values =>
      List.replicate record.kind.tokens value ++ boundTokens records values
  | _, _ => []

/-- The checker records `records` of the parameters `params`, the last parameter first. -/
def paramRecords (params : List (Param .impure)) (records : List Var) : Ownership.State :=
  ((params.map (·.fvarId)).zip records).reverse

/-- Binding the parameters `params` to the values `values` (`bindParams`) in the logical state
under `ghostRC` binds them in a related counted state, for every two primitive sets, and `Holds`
passes to the records `records` of the parameters (`paramRecords`) in front of the state, with
their tokens `boundTokens records values` taken from the front of the frame, when the parameters
have distinct names that no variable of the state has. -/
theorem Holds.bindParams {primitives primitives' : Primitives} {frame : List Runtime.Value}
    {cells : List Address} :
    ∀ {params : List (Param .impure)} {records : List Var} {values : List Runtime.Value}
      {state : Ownership.State} {logical counted bound : Runtime.State},
      Holds state (boundTokens records values ++ frame) cells logical counted →
      records.length = params.length →
      (∀ entry ∈ state, ∀ param ∈ params, entry.1.name ≠ param.fvarId.name) →
      (params.map (·.fvarId.name)).Nodup →
      CertiLean.bindParams (ghostRC (model primitives)) params values logical = some bound →
      ∃ countedBound,
        CertiLean.bindParams (model primitives') params values counted = some countedBound ∧
          Holds (paramRecords params records ++ state) frame cells bound countedBound
  | [], [], [], _, _, _, _, h, _, _, _, binding => by
      cases Option.some.inj binding
      exact ⟨_, rfl, h⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, _, binding => by
      simp [CertiLean.bindParams] at binding
  | [], _ :: _, _, _, _, _, _, _, hlength, _, _, _ => by simp at hlength
  | _ :: _, [], _, _, _, _, _, _, hlength, _, _, _ => by simp at hlength
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, binding => by
      simp [CertiLean.bindParams] at binding
  | param :: params, record :: records, value :: values, state, _, _, _, h, hlength, hfresh,
      hnodup, binding => by
      simp only [CertiLean.bindParams] at binding ⊢
      simp only [boundTokens, List.append_assoc] at h
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hpush := h.pushFrame (x := param.fvarId) (var := record)
        (fun entry hmem => hfresh entry hmem param List.mem_cons_self) rfl
      have hfresh' : ∀ entry ∈ (param.fvarId, record) :: state, ∀ other ∈ params,
          entry.1.name ≠ other.fvarId.name := by
        intro entry hmem other hother
        rcases List.mem_cons.mp hmem with rfl | hmem
        · intro hname
          exact hnodup.1 (List.mem_map.mpr ⟨other, hother, hname.symm⟩)
        · exact hfresh entry hmem other (List.mem_cons_of_mem _ hother)
      obtain ⟨countedBound, hbind, hbound⟩ :=
        Holds.bindParams (primitives := primitives) (primitives' := primitives') hpush
          (Nat.succ.inj hlength) hfresh' hnodup.2 binding
      have hrecords : paramRecords (param :: params) (record :: records) ++ state =
          paramRecords params records ++ (param.fvarId, record) :: state := by
        simp [paramRecords]
      exact ⟨countedBound, hbind, hrecords ▸ hbound⟩

/-! ## The caller's side of a call

`call` consumes the arguments at the owned positions (`callOwnedArgs`): their tokens go to the
callee. -/

/-- The arguments of a call with the borrow flags `flags` at the owned positions, the ones that
`call` consumes. -/
def callOwnedArgs (flags : List Bool) (args : List (Arg .impure)) : List (Arg .impure) :=
  (flags.zip args).filterMap fun (borrow, arg) => if borrow then none else some arg

/-- `call` accepted by the checker consumes the arguments at the owned positions,
`callOwnedArgs`. -/
theorem consumeArgs_of_call {state state' : Ownership.State} {flags : List Bool}
    {args : List (Arg .impure)} (h : Ownership.call state flags args = .ok state') :
    consumeArgs state (callOwnedArgs flags args) = .ok state' := by
  unfold Ownership.call at h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨middle, hconsume, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  cases h
  exact hconsume

/-- The caller's side of a call accepted by the checker (`call` with the borrow flags of the
callee): `Holds` holds for the new state with the tokens of the arguments at the owned positions,
`argTokens logical state (callOwnedArgs flags args)`, in front of the frame. -/
theorem Holds.call {state state' : Ownership.State} {frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {flags : List Bool}
    {args : List (Arg .impure)} (hcall : Ownership.call state flags args = .ok state') :
    Holds state' (argTokens logical state (callOwnedArgs flags args) ++ frame) cells logical
      counted :=
  h.consumeArgs (consumeArgs_of_call hcall)

/-- `let x := f args` accepted by `letValue`, for a call with arguments of a function `f` without
derived borrows: `f` has the borrow flags `flags` (`signature`), `call` with them gives a state
`state'`, and `x` is pushed with `freshVar` of its type in front of it. -/
theorem letValue_of_call {ctx : Ctx} {state state'' : Ownership.State}
    {decl : LetDecl .impure} {f : Name} {args : Array (Arg .impure)}
    (hvalue : decl.value = .fap f args) (hargs : args.isEmpty = false)
    (hderived : derivedParents f = none)
    (hlet : letValue ctx state decl = .ok state'') :
    ∃ flags state', signature ctx f = some flags ∧
      Ownership.call state flags args.toList = .ok state' ∧
      state'' = (decl.fvarId, freshVar decl.type) :: state' := by
  unfold letValue at hlet
  rw [hvalue] at hlet
  simp only [hargs, hderived, Bool.false_eq_true, ↓reduceIte] at hlet
  cases hsig : signature ctx f with
  | none => simp [hsig] at hlet
  | some flags =>
      simp only [hsig] at hlet
      obtain ⟨_, -, hlet⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hlet
      obtain ⟨state', hcall, hpush⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hlet
      cases hpush
      exact ⟨flags, state', rfl, hcall, rfl⟩

/-- `let x := f args; next`, a call with arguments of a function `f` without derived borrows,
accepted by the checker with `fuel + 1`, from a state for which `Holds` holds: `f` has the borrow
flags `flags`, `call` with them gives a state `state'`, the checker accepts `next` with `fuel`
after `x` is pushed with `freshVar` of its type, and `Holds` holds for `state'` with the tokens of
the arguments at the owned positions in front of the frame (the caller's side of the call). -/
theorem Holds.check_call {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state frame cells logical counted) {decl : LetDecl .impure}
    {next : Code .impure} {out : Out} {f : Name} {args : Array (Arg .impure)}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hvalue : decl.value = .fap f args) (hargs : args.isEmpty = false)
    (hderived : derivedParents f = none) :
    ∃ flags state', signature ctx f = some flags ∧
      Ownership.call state flags args.toList = .ok state' ∧
      checkCodeWithFuel fuel ctx ((decl.fvarId, freshVar decl.type) :: state') next = .ok out ∧
      Holds state' (argTokens logical state (callOwnedArgs flags args.toList) ++ frame) cells
        logical counted := by
  obtain ⟨state'', hlet, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨flags, state', hsig, hcall, rfl⟩ := letValue_of_call hvalue hargs hderived hlet
  exact ⟨flags, state', hsig, hcall, hnext, h.call hcall⟩

/-! ## The initial state -/

open CertiLean.CompCert.V318.Concrete.Runtime (HeapImage ImageValue) in
/-- The no-sharing premise of the initial `Holds` from a heap image (`Holds.initial`, in
`Source/Ownership/Initial.lean`). `HeapImage.source image` allocates object `i` of `image` at
address `i` with count 1, and the owned parameters receive the values `roots`, one token each.
`State.CoversExcept` of the source state with these roots, no reuse cells and no queued values
says exactly that every object is referenced at most once among the object fields of all objects
of the image and `roots`. -/
def ImageUnshared (image : HeapImage) (roots : List ImageValue) : Prop :=
  ∀ index < image.length,
    ownedAddressCount index
      ((image.flatMap (·.objectFields) ++ roots).map ImageValue.source) ≤ 1

end CertiLean.Source.Ownership.Invariant
