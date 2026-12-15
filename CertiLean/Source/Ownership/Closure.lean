/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.PartialApply
import CertiLean.Source.Ownership.Values

/-!
# The ownership invariant across a partial application

At a reference type the checker's rule for `let x := pap f args` (`Source.Ownership.letValue`)
consumes every argument, as for a constructor, and gives `x` one token of a pointer: the C code
allocates the closure with `lean_alloc_closure`, which takes no reference, and each
`lean_closure_set` moves the reference of one argument into it. The runtime model allocates
`HeapObject.initialClosure f n fields` with count one, whose children are the argument values
`fields` (`Runtime.State.allocateClosure`, the transition `Runtime.PartialApplication`).

* `State.allocate_heapOwnedCountExcept`, `State.CoversExcept.allocate`, `Holds.allocate`,
  `Values.allocate`: the allocation of any object with count one whose
  synchronous children are `fields` replaces `fields` among the roots by the new pointer, in
  both states;
* `letValue_of_partialApplication`: the checker's rule, inverted;
* `Tracks.check_partialApplication`: one accepted `pap` step keeps `Tracks`, for every program,
  every function `f`, every arity `n` and every argument list;
* `Tracks.check_partialApplication_of_evalLet`: the same for every evaluation of the `pap` in
  the runtime model with the concrete partial application (`Primitives.withPartialApply`), with
  the counted state allocating the same closure.
-/

namespace CertiLean.Runtime

open Lean

/-- The new cell of `allocate object`, whose synchronous children are `fields`, has one edge to
`target` per copy of `.heap target` among `fields`. -/
theorem State.allocate_ownedContribution_next (state : State) {object : HeapObject}
    {fields : List Value} (hchildren : object.payload.synchronousChildren? = some fields)
    (target : Address) :
    (state.allocate object).1.heap.ownedContribution state.next target =
      ownedAddressCount target fields := by
  simp [State.allocate, Heap.ownedContribution, Heap.insert_self,
    HeapObject.synchronousOwnedCount, hchildren]

/-- `allocate` keeps the edges of every other address. -/
theorem State.allocate_ownedContribution_other (state : State) (object : HeapObject)
    {source : Address} (hsource : source ≠ state.next) (target : Address) :
    (state.allocate object).1.heap.ownedContribution source target =
      state.heap.ownedContribution source target := by
  simp [State.allocate, Heap.ownedContribution, Heap.insert_other _ _ _ _ hsource]

/-- `allocate object`, whose synchronous children are `fields`, adds the edges of the new cell,
which is outside `cells`, to the edges into `target`. -/
theorem State.allocate_heapOwnedCountExcept (state : State) {object : HeapObject}
    {fields : List Value} (hchildren : object.payload.synchronousChildren? = some fields)
    {cells : List Address} (hcell : state.next ∉ cells) (target : Address) :
    (state.allocate object).1.heapOwnedCountExcept cells target =
      state.heapOwnedCountExcept cells target + ownedAddressCount target fields := by
  simp only [State.heapOwnedCountExcept]
  change (state.allocate object).1.heap.ownedCountUpToExcept cells (state.next + 1) target = _
  rw [Heap.ownedCountUpToExcept]
  simp only [hcell, ↓reduceIte]
  rw [State.allocate_ownedContribution_next state hchildren,
    Heap.ownedCountUpToExcept_congr_below cells
      (fun source hsource => State.allocate_ownedContribution_other state object
        (Nat.ne_of_lt hsource) target)]

/-- Allocating an object with count one whose synchronous children `fields` are moved owned
references: the new cell replaces `fields` among the roots (`front ++ fields ++ back` becomes
`.heap state.next :: (front ++ back)`). Requires that the new cell is not a reuse cell, that no
root or queued value is `.heap state.next`, and that no object outside `cells` has an edge into
`state.next`. -/
theorem State.CoversExcept.allocate {state : State} {cells : List Address}
    {front fields back worklist : List Value} {object : HeapObject}
    (hreferences : object.header.references.count? = some 1)
    (hchildren : object.payload.synchronousChildren? = some fields)
    (hcovers : state.CoversExcept cells (front ++ fields ++ back) worklist)
    (hcell : state.next ∉ cells)
    (hfresh : ownedAddressCount state.next (front ++ fields ++ back ++ worklist) = 0)
    (hedges : state.heapOwnedCountExcept cells state.next = 0) :
    (state.allocate object).1.CoversExcept cells
      (.heap state.next :: (front ++ back)) worklist := by
  intro address found references hlookup hfound
  rw [State.allocate_heapOwnedCountExcept state hchildren hcell]
  rw [ownedAddressCount_cons]
  simp only [ownedAddressCount_append] at hfresh hcovers ⊢
  by_cases haddress : address = state.next
  · subst haddress
    rw [State.allocate_lookup] at hlookup
    cases hlookup
    have hone : references = 1 := by
      rw [hreferences] at hfound
      exact (Option.some.inj hfound).symm
    rw [Value.ownedAddressCount_heap_self]
    omega
  · have hold : state.heap address = some found := by
      simpa [State.allocate, Heap.insert_other _ _ _ _ haddress] using hlookup
    have h := hcovers address found references hold hfound
    simp only [ownedAddressCount_append] at h
    rw [Value.ownedAddressCount_heap_other _ _ (fun h' => haddress h'.symm)]
    omega

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {byteOrder : ByteOrder}

/-- `allocate` changes no local: the tokens of a checker state stay. -/
theorem tokensOf_allocate (logical : Runtime.State) (object : HeapObject) :
    ∀ state : Ownership.State, tokensOf (logical.allocate object).1 state = tokensOf logical state
  | [] => rfl
  | (x, var) :: rest => by
      simp only [tokensOf_cons, tokensOf_allocate logical object rest]
      rfl

/-- An object with count one allocated by both states and written to a new variable `x`, whose
name no variable of `state` has and whose kind holds one token, where the synchronous children
`fields` of the object are moved out of the frame: `Holds` holds with the token of `x` in place of
`fields`. Requires that the new address `counted.next` is not a reuse cell and that no object of
`counted` outside `cells` has an edge into it. -/
theorem Holds.allocate {state : Ownership.State} {fields frame : List Runtime.Value}
    {cells : List Address} {logical counted : Runtime.State}
    (h : Holds state (fields ++ frame) cells logical counted) {x : FVarId} {var : Var}
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name) (htokens : var.kind.tokens = 1)
    {object : HeapObject} (hreferences : object.header.references.count? = some 1)
    (hchildren : object.payload.synchronousChildren? = some fields) (hcell : counted.next ∉ cells)
    (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    Holds ((x, var) :: state) frame cells
      ((logical.allocate object).1.write x (.heap counted.next))
      ((counted.allocate object).1.write x (.heap counted.next)) := by
  have htok : tokensOf ((logical.allocate object).1.write x (.heap counted.next))
      ((x, var) :: state) = .heap counted.next :: tokensOf logical state := by
    rw [tokensOf_cons, tokensOf_write hfresh, tokensOf_allocate]
    simp [varTokens, State.read, State.write, htokens]
  have hnot : Runtime.Value.heap counted.next ∉ tokensOf logical state ++ (fields ++ frame) :=
    fun hmem => by
      obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (h.live _ hmem)
      exact Nat.lt_irrefl _ (h.below _ found hfound)
  have hpresent : ∀ address, (counted.heap address).isSome →
      ((counted.allocate object).1.heap address).isSome := by
    intro address hsome
    by_cases haddress : address = counted.next
    · subst haddress
      rw [State.allocate_lookup]
      rfl
    · simpa [State.allocate, Heap.insert_other _ _ _ _ haddress] using hsome
  refine ⟨⟨(h.rel.allocate object).1.erasure.write x _, (h.rel.allocate object).1.next⟩,
    counted.allocate_heapBelowNext _ h.below, ?_, ?_, ?_⟩
  · rw [htok, List.cons_append]
    have hcovers : counted.CoversExcept cells (tokensOf logical state ++ fields ++ frame) [] := by
      rw [List.append_assoc]
      exact h.covers
    have hzero : ownedAddressCount counted.next
        (tokensOf logical state ++ fields ++ frame ++ []) = 0 := by
      rw [List.append_nil, List.append_assoc]
      exact ownedAddressCount_eq_zero hnot
    exact State.CoversExcept.allocate hreferences hchildren hcovers hcell hzero hedges
  · rw [htok]
    intro address hmem
    rcases List.mem_cons.mp hmem with hsame | hrest
    · cases hsame
      show ((counted.allocate object).1.heap counted.next).isSome = true
      rw [State.allocate_lookup]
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

/-- Both states allocating the same object keep `Values`. -/
theorem Values.allocate {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) (hbelow : counted.HeapBelowNext)
    (object : HeapObject) :
    Values byteOrder state (logical.allocate object).1 (counted.allocate object).1 := by
  intro entry hmem value hread
  refine (h entry hmem value hread).mono (fun _ hy => hy) (fun y _ => rfl) hbelow
    (fun address hlt => State.allocate_preserves_lookup _ _ address (Nat.ne_of_lt hlt)) ?_
  simp [State.allocate]

/-- The checker accepts `let x := pap f args` (`letValue` gives `state'`) only at a reference
type, and then `state'` is `x`, with one token of a pointer, in front of the state after the
consumption of every argument. -/
theorem letValue_of_partialApplication {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {function : Name} {args : Array (Arg .impure)}
    (hdecl : decl.value = .pap function args) (h : letValue ctx state decl = .ok state') :
    (refType decl.type).isSome = true ∧ ∃ middle,
      Ownership.consumeArgs state args.toList = .ok middle ∧
        state' = (decl.fvarId, { kind := .owned 1, definite := true }) :: middle := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨‹_›, _, ‹_›, rfl⟩)

/-- The closure of `function` at arity `arity` with the fixed arguments `fields` has count one
and the children `fields`. -/
theorem initialClosure_counts (function : Name) (arity : Nat) (fields : List Runtime.Value) :
    (HeapObject.initialClosure function arity fields).header.references.count? = some 1 ∧
      (HeapObject.initialClosure function arity fields).payload.synchronousChildren? =
        some fields :=
  ⟨rfl, rfl⟩

/-- `let x := pap f args` at a reference type, accepted by the checker with `fuel + 1`, where no
variable of `state` has the name of `x`, from a state that `Tracks` the states: the checker
accepts `next` with `fuel` from a state `state'`, and for the values `fields` of the arguments in
`logical` (`EvalArgs` of the runtime model) and every arity `arity`, when the new address
`counted.next` is not a reuse cell and no object of `counted` outside `cells` has an edge into it,
`Tracks` holds for `state'` after both states allocate the closure
`HeapObject.initialClosure f arity fields` (`State.allocateClosure`, the transition
`PartialApplication`) and write a pointer to it to `x`. -/
theorem Tracks.check_partialApplication {primitives : Primitives} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted : Runtime.State} (h : Tracks byteOrder state frame cells logical counted)
    {decl : LetDecl .impure} {function : Name} {args : Array (Arg .impure)}
    {next : Code .impure} {out : Out} (hdecl : decl.value = .pap function args)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {fields : List Runtime.Value}
    (hargs : EvalArgs (Runtime.model primitives) logical args.toList fields) (arity : Nat)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Tracks byteOrder state' frame cells
        ((logical.allocateClosure function arity fields).1.write decl.fvarId (.heap counted.next))
        ((counted.allocateClosure function arity fields).1.write decl.fvarId
          (.heap counted.next)) := by
  obtain ⟨state', hvalue, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨-, middle, hconsume, rfl⟩ := letValue_of_partialApplication hdecl hvalue
  obtain ⟨hcount, hmem⟩ := fields_of_consumeArgs h.values h.nodup hconsume hargs
  have hholds := h.toHolds.consumeArgs hconsume
  have hmoved := hholds.replaceFront (fields := fields)
    (fun address object references hlookup hrefs =>
      Nat.le_of_eq (hcount address object references hlookup hrefs))
    (fun address hfield => by
      rcases hmem _ hfield with htoken | hpersistent | hnot
      · exact hholds.live address (List.mem_append_right _ (List.mem_append_left _ htoken))
      · obtain ⟨object, hlookup, -⟩ := hpersistent address rfl
        simp [hlookup]
      · exact absurd rfl (hnot address))
  have hfresh' := fresh_consumeArgs hconsume hfresh
  obtain ⟨hreferences, hchildren⟩ := initialClosure_counts function arity fields
  refine ⟨_, hnext, hmoved.allocate hfresh' rfl hreferences hchildren hcell hedges,
    ((h.values.consumeArgs hconsume).allocate h.below _).push hfresh'
      (counted.allocate_heapBelowNext _ h.below)
      ⟨fun hk => ?_, fun _ _ hfield => ?_, fun _ hctor _ => ?_, fun _ _ hslot => ?_⟩⟩
  · rcases hk with hk | hk <;> cases hk
  · cases hfield
  · cases hctor
  · cases hslot

/-- `let x := pap f args` at a reference type, accepted by the checker with `fuel + 1`, where no
variable of `state` has the name of `x`, from a state that `Tracks` the states, for every
evaluation of the `pap` from `logical` to `logical'` with the result `result` in the runtime
model with the concrete partial application at the arities of `globals`: the checker accepts
`next` with `fuel` from a state `state'` and, when `counted.next` is not a reuse cell and no object
of `counted` outside `cells` has an edge into it, `Tracks` holds for `state'` after `logical'`
and the counted state that allocates the same closure write `result` to `x`. -/
theorem Tracks.check_partialApplication_of_evalLet {primitives : Primitives}
    {globals : GlobalInfo} {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) {decl : LetDecl .impure}
    {function : Name} {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hdecl : decl.value = .pap function args)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {logical' : Runtime.State}
    {result : Runtime.Value}
    (heval : EvalLet (Runtime.model (primitives.withPartialApply globals)) logical decl.type
      (.pap function args) logical' result)
    (hcell : counted.next ∉ cells) (hedges : counted.heapOwnedCountExcept cells counted.next = 0) :
    ∃ (state' : Ownership.State) (counted' : Runtime.State),
      checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Tracks byteOrder state' frame cells (logical'.write decl.fvarId result)
        (counted'.write decl.fvarId result) := by
  obtain ⟨values, hargs, happlication⟩ := (EvalLet.partialApply_iff _ _ _ _ _ _ _).mp heval
  obtain ⟨arity, -, -, -, rfl, rfl⟩ := closurePartialApply_iff.mp happlication
  obtain ⟨state', hnext, htracks⟩ :=
    h.check_partialApplication hdecl hcheck hfresh hargs arity hcell hedges
  rw [h.rel.next] at htracks
  exact ⟨state', _, hnext, htracks⟩

end CertiLean.Source.Ownership.Invariant
