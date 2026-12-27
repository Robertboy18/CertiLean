/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Jump

/-!
# One accepted call step under the callee's ownership contract

The checker accepts `let x := f args` of a function `f` without derived borrows with the borrow
flags of `f` (`signature`): it consumes the arguments at the owned positions (`callOwnedArgs`)
and gives `x` the record `freshVar` of its type (one token at a reference type, a scalar
otherwise). What the callee must do for that to be sound is
`OwningCallFrom primitives primitives' function values owned borrowed logical` from the caller
state `logical` (in `Ownership/Final.lean`, where `FinalTree.owningCall` takes it: the callee
changes counts, frees objects and allocates new ones, `State.Grows`). This module
proves that one accepted call step under it keeps `Tracks`, for every program, every function and
every argument list.

* `State.Retains.heapBelowNext`: a change of counts that frees objects keeps `HeapBelowNext`.
* `Values.grows`: `Values` passes to a logical state with the same locals and a counted state
  that grows.
* `exists_evalArgs_callOwnedArgs`: the arguments at the owned positions have values;
  `evalArgs_callOwnedArgs_eq`, `evalArgs_callBorrowedArgs_eq`: their values, and those of the
  arguments at the borrowed positions, are the values whose flag is `false` and `true`;
  `alive_of_call_borrowed`: the checker's call leaves the arguments at the borrowed positions
  (`callOwnedArgs` of the negated flags) alive, so their values are backed (`Backed.evalArgs`).
* `Holds.exchange`: `Holds` for a new variable with at most one token in related states with the
  locals of the old logical state, from the covering of the result and the other tokens.
* `OwningCall.allocate`: a callee that allocates an object whose children are its owned arguments
  meets the contract.
* `Tracks.consumeCall`: the counted call after the checker consumed the owned arguments has an
  outcome, and `Tracks` holds after it for the consumed state with the new variable.
* `Tracks.check_owningCall`: from `Tracks` before `let x := f args; next`, accepted by the checker,
  when `f` meets `OwningCallFrom` at the caller state and the values of its owned and its borrowed
  arguments, the counted call has an outcome and `Tracks` holds after it for the state with which
  the checker continues.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A change of counts that frees objects keeps every object below `next`. -/
theorem State.Retains.heapBelowNext {state state' : State} (h : state.Retains state')
    (hbelow : state.HeapBelowNext) : state'.HeapBelowNext := fun address object' hlookup => by
  obtain ⟨object, _, hobject, -⟩ := h.objects address object' hlookup
  rw [h.next]
  exact hbelow address object hobject

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `Values` passes to a logical state with the same locals and a counted state that grows. -/
theorem Values.grows {byteOrder : ByteOrder} {state : Ownership.State}
    {logical logical' counted counted' : Runtime.State}
    (h : Values byteOrder state logical counted) (hbelow : counted.HeapBelowNext)
    (hlocals : logical'.locals = logical.locals) (hgrows : counted.Grows counted') :
    Values byteOrder state logical' counted' := by
  obtain ⟨mid, hretains, hnext, hheap⟩ := hgrows
  intro entry hmem value hread
  rw [State.read, hlocals] at hread
  exact ((h entry hmem value hread).retains hretains).mono (fun _ hy => hy)
    (fun y _ => by rw [State.read, State.read, hlocals]) (hretains.heapBelowNext hbelow) hheap
    hnext

/-- The arguments at the owned positions of every list of borrow flags have values. -/
theorem exists_evalArgs_callOwnedArgs {rt : RuntimeModel} {state : rt.State} :
    ∀ {flags : List Bool} {args : List (Arg .impure)} {values : List rt.Value},
      EvalArgs rt state args values → ∃ owned, EvalArgs rt state (callOwnedArgs flags args) owned
  | [], _, _, _ => ⟨[], by simpa [callOwnedArgs] using EvalArgs.nil⟩
  | _ :: _, [], _, _ => ⟨[], by simpa [callOwnedArgs] using EvalArgs.nil⟩
  | borrow :: flags, _ :: _, _, .cons harg hargs => by
      obtain ⟨owned, howned⟩ := exists_evalArgs_callOwnedArgs (flags := flags) hargs
      cases borrow
      · exact ⟨_ :: owned, by simpa [callOwnedArgs] using EvalArgs.cons harg howned⟩
      · exact ⟨owned, by simpa [callOwnedArgs] using howned⟩

/-- The arguments at the owned positions of the negated borrow flags are the arguments at the
borrowed positions. -/
theorem callOwnedArgs_map_not : ∀ (flags : List Bool) (args : List (Arg .impure)),
    callOwnedArgs (flags.map (!·)) args =
      (flags.zip args).filterMap fun pair => if pair.1 then some pair.2 else none
  | [], _ => rfl
  | _ :: _, [] => rfl
  | borrow :: flags, arg :: args => by
      have ih := callOwnedArgs_map_not flags args
      simp only [callOwnedArgs] at ih
      cases borrow <;> simp [callOwnedArgs, ih]

/-- The values of the arguments at the owned positions of the borrow flags `flags` are the values
whose flag is `false`, for every argument list and every list of flags. -/
theorem evalArgs_callOwnedArgs_eq {rt : RuntimeModel} {state : rt.State} :
    ∀ {flags : List Bool} {args : List (Arg .impure)} {values owned : List rt.Value},
      EvalArgs rt state args values → EvalArgs rt state (callOwnedArgs flags args) owned →
      owned = (flags.zip values).filterMap fun entry => if entry.1 then none else some entry.2
  | [], _, _, _, _, howned => by
      cases howned
      rfl
  | _ :: _, [], _, _, .nil, howned => by
      cases howned
      rfl
  | false :: flags, _ :: _, _ :: _, _, .cons harg hargs, .cons harg' howned => by
      rw [EvalArg.value_eq harg' harg, evalArgs_callOwnedArgs_eq hargs howned]
      rfl
  | true :: flags, _ :: _, _ :: _, _, .cons _ hargs, howned =>
      evalArgs_callOwnedArgs_eq (flags := flags) hargs howned

/-- The values of the arguments at the borrowed positions of the borrow flags `flags` (the owned
positions of the negated flags) are the values whose flag is `true`, for every argument list and
every list of flags. -/
theorem evalArgs_callBorrowedArgs_eq {rt : RuntimeModel} {state : rt.State} {flags : List Bool}
    {args : List (Arg .impure)} {values borrowed : List rt.Value}
    (hvalues : EvalArgs rt state args values)
    (hborrowed : EvalArgs rt state (callOwnedArgs (flags.map (!·)) args) borrowed) :
    borrowed = (flags.zip values).filterMap fun entry => if entry.1 then some entry.2 else none := by
  rw [evalArgs_callOwnedArgs_eq hvalues hborrowed]
  clear hvalues hborrowed
  induction flags generalizing values with
  | nil => rfl
  | cons borrow flags ih =>
      cases values with
      | nil => rfl
      | cons value values => cases borrow <;> simp [ih]

/-- The checker's call leaves the variable arguments at the borrowed positions of `flags`
(`callOwnedArgs` of the negated flags) alive. -/
theorem alive_of_call_borrowed {state state' : Ownership.State} {flags : List Bool}
    {args : List (Arg .impure)} (h : Ownership.call state flags args = .ok state') :
    ∀ y, Arg.fvar y ∈ callOwnedArgs (flags.map (!·)) args → state'.alive y = true := by
  intro y hy
  rw [callOwnedArgs_map_not] at hy
  obtain ⟨⟨borrow, arg⟩, hpair, hsome⟩ := List.mem_filterMap.mp hy
  unfold Ownership.call at h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨middle, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, hreq, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  obtain ⟨_, -, h⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp h
  cases h
  simp only [require] at hreq
  split at hreq
  · rename_i hall
    exact List.all_eq_true.mp hall (.fvar y) (List.mem_filterMap.mpr ⟨(borrow, arg), hpair, hsome⟩)
  · cases hreq

/-- The write of a value to a new variable `x`, whose name no variable of `state` has and whose
kind holds at most one token, in a logical state `logical'` with the locals of `logical` and in a
related counted state `counted'` whose objects lie below `next`, gives `Holds` with the frame
`frame'`, when the value, the tokens of `state` and `frame'` stay within the counts of `counted'`
and point to present objects. -/
theorem Holds.exchange {state : Ownership.State} {frame' : List Runtime.Value}
    {cells : List Address} {logical logical' counted' : Runtime.State}
    (hnodup : (state.map (·.1)).Nodup) (hrel : Rel logical' counted')
    (hbelow : counted'.HeapBelowNext) (hlocals : logical'.locals = logical.locals)
    {x : FVarId} {var : Var} (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    (htokens : var.kind.tokens ≤ 1) {value : Runtime.Value}
    (hcovers : counted'.CoversExcept cells (value :: (tokensOf logical state ++ frame')) [])
    (hlive : ∀ address, Runtime.Value.heap address ∈ value :: (tokensOf logical state ++ frame') →
      (counted'.heap address).isSome) :
    Holds ((x, var) :: state) frame' cells (logical'.write x value) (counted'.write x value) := by
  have hsub : (tokensOf (logical'.write x value) ((x, var) :: state) ++ frame').Sublist
      (value :: (tokensOf logical state ++ frame')) := by
    rw [tokensOf_cons, tokensOf_write hfresh, tokensOf_of_locals hlocals]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htokens with h | h <;>
      simp [varTokens, State.read, State.write, h]
  have hcovers' : counted'.CoversExcept cells
      (tokensOf (logical'.write x value) ((x, var) :: state) ++ frame') [] :=
    fun address object references hlookup hrefs => by
      have := hcovers address object references hlookup hrefs
      have := ownedAddressCount_le_of_sublist hsub address
      omega
  refine ⟨⟨hrel.erasure.write x _, hrel.next⟩, hbelow, hcovers',
    fun address hmem => hlive address (hsub.subset hmem), ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hnodup⟩
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    exact hfresh entry hentry (congrArg FVarId.name hx)

/-- A call that allocates an object `object` with count one, the same in the logical and the
counted state, whose synchronous children are the owned arguments `owned` (none of them a
scalar), and returns it, meets `OwningCall`: the references of `owned` move into the new object.
This holds for every function, every argument list and every such object. -/
theorem OwningCall.allocate {primitives primitives' : Primitives} {function : Name}
    {values owned borrowed : List Runtime.Value} {object : HeapObject}
    (hreferences : object.header.references.count? = some 1)
    (hchildren : object.payload.synchronousChildren? = some owned)
    (hscalar : ∀ value ∈ owned, ∀ scalar, value ≠ .scalar scalar)
    (hlogical : ∀ logical logical' result, primitives.call function values logical logical' result →
      logical' = (logical.allocate object).1 ∧ result = .heap logical.next)
    (hcounted : ∀ counted : Runtime.State,
      primitives'.call function values counted (counted.allocate object).1 (.heap counted.next)) :
    OwningCall primitives primitives' function values owned borrowed := by
  intro logical logical' result hcall
  obtain ⟨rfl, rfl⟩ := hlogical _ _ _ hcall
  refine ⟨rfl, fun kept counted hrel hbelow hchildrenP hcovers hlive _ _ => ?_⟩
  rw [← hrel.next]
  have hnot : Runtime.Value.heap counted.next ∉ owned ++ kept := fun hmem => by
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp (hlive _ hmem)
    exact Nat.lt_irrefl _ (hbelow _ found hfound)
  have hfields : ∀ value ∈ owned, PresentValue counted value := by
    intro value hmem
    cases value with
    | tagged => trivial
    | heap address => exact hlive address (List.mem_append_left _ hmem)
    | scalar scalar => exact absurd rfl (hscalar _ hmem scalar)
  have hcovers' : counted.CoversExcept [] ([] ++ owned ++ kept) [] := by
    rw [List.nil_append]
    exact hcovers.coversExcept []
  have hzero : ownedAddressCount counted.next ([] ++ owned ++ kept ++ []) = 0 := by
    rw [List.nil_append, List.append_nil]
    exact ownedAddressCount_eq_zero hnot
  refine ⟨(counted.allocate object).1, hcounted counted,
    ⟨counted, .refl _, by simp [State.allocate],
      fun address hlt => counted.allocate_preserves_lookup object address (Nat.ne_of_lt hlt)⟩,
    (hrel.allocate object).1, counted.allocate_heapBelowNext object hbelow,
    (State.CoversExcept.allocate hreferences hchildren hcovers' List.not_mem_nil hzero
      (hchildrenP.heapOwnedCountExcept_next hbelow [])).covers_of_nil,
    fun address hmem => ?_, hchildrenP.allocate hchildren hfields⟩
  rcases List.mem_cons.mp hmem with hsame | hrest
  · cases hsame
    rw [State.allocate_lookup]
    rfl
  · exact counted.allocate_isSome object (hlive _ (List.mem_append_right _ hrest))

/-- Arguments evaluate to the same values in a state with the same locals, for every two
primitive sets. -/
theorem _root_.CertiLean.EvalArgs.ofLocals {primitives primitives' : Primitives}
    {state state' : Runtime.State} (hlocals : state'.locals = state.locals) :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (Runtime.model primitives) state args values →
        EvalArgs (Runtime.model primitives') state' args values
  | _, _, .nil => .nil
  | _, _, .cons .erased htail => .cons .erased (EvalArgs.ofLocals hlocals htail)
  | _, _, .cons (.fvar hread) htail =>
      .cons (.fvar (by show state'.locals _ = _; rw [hlocals]; exact hread))
        (EvalArgs.ofLocals hlocals htail)

/-- With `AlivePresent`, the values of arguments (`EvalArgs`) that the checker considers alive and
that are objects are present. -/
theorem AlivePresent.evalArgs_heap {primitives : Primitives} {state : Ownership.State}
    {counted : Runtime.State} (h : AlivePresent state counted) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      (∀ y, Arg.fvar y ∈ arguments → state.alive y = true) →
      EvalArgs (Runtime.model primitives) counted arguments values →
      ∀ value ∈ values, ∀ address, value = .heap address → (counted.heap address).isSome
  | _, _, _, .nil => fun _ hmem => by cases hmem
  | _, _, halive, .cons .erased htail => fun value hmem address hvalue => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases hvalue
      · exact h.evalArgs_heap (fun y hy => halive y (List.mem_cons_of_mem _ hy)) htail value hmem
          address hvalue
  | _, _, halive, .cons (.fvar hread) htail => fun value hmem address hvalue => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · subst hvalue
        exact h _ (halive _ List.mem_cons_self) _ hread
      · exact h.evalArgs_heap (fun y hy => halive y (List.mem_cons_of_mem _ hy)) htail value hmem
          address hvalue

/-- With `AlivePresent`, arguments that the checker considers alive and whose variables hold
objects (`Value.IsObject`: tagged values or heap objects) evaluate (`EvalArgs`) to tagged values
or present objects. -/
theorem AlivePresent.evalArgs {primitives : Primitives} {state : Ownership.State}
    {counted : Runtime.State} (h : AlivePresent state counted) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      (∀ y, Arg.fvar y ∈ arguments → state.alive y = true) →
      EvalArgs (Runtime.model primitives) counted arguments values →
      (∀ x, Arg.fvar x ∈ arguments → ∃ value, counted.read x = some value ∧ value.IsObject) →
        ∀ value ∈ values, PresentValue counted value
  | _, _, _, .nil => fun _ _ hmem => by cases hmem
  | _, _, halive, .cons harg htail => fun hheap value hmem => by
      cases hmem with
      | head =>
          cases harg with
          | erased => trivial
          | fvar hread =>
              have hread' : State.read _ _ = some _ := hread
              obtain ⟨found, hfound, hobject⟩ := hheap _ List.mem_cons_self
              rw [hread'] at hfound
              cases found with
              | scalar => cases hobject
              | tagged => cases hfound; trivial
              | heap => cases hfound; exact h _ (halive _ List.mem_cons_self) _ hread'
      | tail _ hmem =>
          exact h.evalArgs (fun y hy => halive y (List.mem_cons_of_mem _ hy)) htail
            (fun x hx => hheap x (List.mem_cons_of_mem _ hx)) value hmem

/-- With `Backed` and `Values`, the values of arguments (`EvalArgs`) that the checker considers
alive are backed by the tokens of `state` and the frame (`Backs`). -/
theorem Backed.evalArgs {byteOrder : ByteOrder} {primitives : Primitives}
    {state : Ownership.State} {frame : List Runtime.Value} {logical counted : Runtime.State}
    (h : Backed state frame logical counted) (hvalues : Values byteOrder state logical counted) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      (∀ y, Arg.fvar y ∈ arguments → state.alive y = true) →
      EvalArgs (Runtime.model primitives) logical arguments values →
      ∀ value ∈ values, Backs counted (tokensOf logical state ++ frame) value
  | _, _, _, .nil => fun _ hmem => by cases hmem
  | _, _, halive, .cons .erased htail => fun value hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .persistent fun _ hv => by cases hv
      · exact h.evalArgs hvalues (fun y hy => halive y (List.mem_cons_of_mem _ hy)) htail value
          hmem
  | _, _, halive, .cons (.fvar hread) htail => fun value hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact h.backs hvalues _ _ (halive _ List.mem_cons_self) _ hread
      · exact h.evalArgs hvalues (fun y hy => halive y (List.mem_cons_of_mem _ hy)) htail value
          hmem

/-- The counted half of a call of `function` on `values` from `logical` under `OwningCallFrom`:
from `Tracks` before
the call, when the checker consumes the arguments `args` at the owned positions of `flags` from
`state` to `middle` and `owned` are their values, a logical call of `function` to `logical'`
keeps the locals, and there is a counted outcome `counted'` of the call, in which the result is
present and which grows `counted` (`State.Grows`), such that `Tracks` holds for `middle` with a
new variable `x` (no variable of `state` has its name) of type `type` after `logical'` and
`counted'` write the result to `x`, when `type` is a reference type or the result is not a heap
reference; the counted objects keep their children present. -/
theorem Tracks.consumeCall {byteOrder : ByteOrder} {primitives primitives' : Primitives}
    {state middle : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State} (h : Tracks byteOrder state frame [] logical counted)
    {flags : List Bool} {args : List (Arg .impure)}
    (hconsume : consumeArgs state (callOwnedArgs flags args) = .ok middle)
    {x : FVarId} {type : Expr} (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    {function : Name} {values owned borrowed : List Runtime.Value}
    (howned : EvalArgs (Runtime.model primitives) logical (callOwnedArgs flags args) owned)
    (hcontract : OwningCallFrom primitives primitives' function values owned borrowed logical)
    {logical' : Runtime.State} {result : Runtime.Value}
    (hcall : primitives.call function values logical logical' result)
    (htype : (refType type).isSome = true ∨ ∀ address, result ≠ .heap address)
    (hchildren : ChildrenPresent counted)
    (hvalues : ∀ value ∈ values, ∀ address, value = .heap address →
      (counted.heap address).isSome)
    (hborrowed : ∀ value ∈ borrowed, Backs counted (tokensOf logical middle ++ frame) value) :
    logical'.locals = logical.locals ∧
      ∃ counted', primitives'.call function values counted counted' result ∧
      Tracks byteOrder ((x, freshVar type) :: middle) frame [] (logical'.write x result)
        (counted'.write x result) ∧
      (∀ address, result = .heap address → (counted'.heap address).isSome) ∧
      counted.Grows counted' ∧ ChildrenPresent counted' := by
  obtain ⟨hlocals, hcounted⟩ := hcontract _ _ hcall
  obtain ⟨hcount, hmem⟩ := fields_of_consumeArgs h.values h.nodup hconsume howned
  have h1 := h.toHolds.consumeArgs hconsume
  have h2 := h1.replaceFront (fields := owned)
    (fun address object references hlookup hrefs =>
      Nat.le_of_eq (hcount address object references hlookup hrefs))
    (fun address hvalue => by
      rcases hmem _ hvalue with htoken | hpersistent | hscalar
      · exact h1.live address (List.mem_append_right _ (List.mem_append_left _ htoken))
      · obtain ⟨object, hobject, -⟩ := hpersistent address rfl
        rw [hobject]
        rfl
      · exact absurd rfl (hscalar address))
  have hperm : (tokensOf logical middle ++ (owned ++ frame)).Perm
      (owned ++ (tokensOf logical middle ++ frame)) := List.perm_append_comm_assoc _ _ _
  obtain ⟨counted', hcallC, hgrows, hrel, hbelow, hcovers, hlive, hchildren'⟩ :=
    hcounted (tokensOf logical middle ++ frame) counted h.rel h.below hchildren
      (h2.covers.perm hperm).covers_of_nil
      (fun address hvalue => h2.live address (hperm.mem_iff.mpr hvalue)) hvalues hborrowed
  have htokens : (freshVar type).kind.tokens ≤ 1 := by
    cases hdef : refType type <;> simp [freshVar, hdef, Kind.tokens]
  exact ⟨hlocals, counted', hcallC,
    ⟨Holds.exchange h2.nodup hrel hbelow hlocals (fresh_consumeArgs hconsume hfresh) htokens
        (hcovers.coversExcept []) hlive,
      ((h.values.consumeArgs hconsume).grows h.below hlocals hgrows).pushFresh hbelow
        (fresh_consumeArgs hconsume hfresh) result htype⟩,
    fun address hresult => hlive address (hresult ▸ List.mem_cons_self), hgrows, hchildren'⟩

/-- `let x := f args; next` at a reference type, a call with arguments of a function `f` without
derived borrows, accepted by the checker with `fuel + 1` from a state with `Tracks`, where no
variable of the state has the name of `x`: for the values `values` of the arguments in `logical` and
a logical call of `f` on them, when `f` meets `OwningCallFrom` from `logical` at the values of its
arguments at the owned and at the borrowed positions of its borrow flags (`signature`) and the
objects of the variables that the checker considers alive are present (`AlivePresent`), there are a
state `state'` from which the checker accepts `next` with `fuel` and a counted outcome `counted'` of
the call such that `Tracks` and `Backed` hold for `state'` after the logical outcome `logical'` and
`counted'` write the result to `x` (when `Backed` holds before), and the counted objects keep their
children present. -/
theorem Tracks.check_owningCall {byteOrder : ByteOrder} {primitives primitives' : Primitives}
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {frame : List Runtime.Value}
    {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame [] logical counted) {decl : LetDecl .impure}
    {function : Name} {args : Array (Arg .impure)} {next : Code .impure} {out : Out}
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.let decl next) = .ok out)
    (hdecl : decl.value = .fap function args) (hargs : args.isEmpty = false)
    (hderived : derivedParents function = none) (htype : (refType decl.type).isSome = true)
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ decl.fvarId.name) {values : List Runtime.Value}
    (heval : EvalArgs (Runtime.model primitives) logical args.toList values)
    (hcontract : ∀ flags owned borrowed, signature ctx function = some flags →
      EvalArgs (Runtime.model primitives) logical (callOwnedArgs flags args.toList) owned →
      EvalArgs (Runtime.model primitives) logical (callOwnedArgs (flags.map (!·)) args.toList)
        borrowed →
        OwningCallFrom primitives primitives' function values owned borrowed logical)
    {logical' : Runtime.State} {result : Runtime.Value}
    (hcall : primitives.call function values logical logical' result)
    (halive : AlivePresent state counted) (hbacked : Backed state frame logical counted)
    (hchildren : ChildrenPresent counted) :
    ∃ state' counted', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      primitives'.call function values counted counted' result ∧
      Tracks byteOrder state' frame [] (logical'.write decl.fvarId result)
        (counted'.write decl.fvarId result) ∧
      Backed state' frame (logical'.write decl.fvarId result) (counted'.write decl.fvarId result) ∧
      ChildrenPresent counted' := by
  obtain ⟨state'', hlet, hnext⟩ := checkCodeWithFuel_let hcheck
  obtain ⟨flags, middle, hsig, hcallChecked, rfl⟩ := letValue_of_call hdecl hargs hderived hlet
  obtain ⟨owned, howned⟩ : ∃ owned : List Runtime.Value,
      EvalArgs (Runtime.model primitives) logical (callOwnedArgs flags args.toList) owned :=
    exists_evalArgs_callOwnedArgs heval
  obtain ⟨borrowed, hborrowed⟩ : ∃ borrowed : List Runtime.Value,
      EvalArgs (Runtime.model primitives) logical (callOwnedArgs (flags.map (!·)) args.toList)
        borrowed :=
    exists_evalArgs_callOwnedArgs heval
  have hconsume := consumeArgs_of_call hcallChecked
  obtain ⟨hlocals, counted', hcallC, htracks, -, hgrows, hchildren'⟩ :=
    h.consumeCall hconsume hfresh howned
      (hcontract flags owned borrowed hsig howned hborrowed) hcall (.inl htype) hchildren
      (halive.evalArgs_heap (alive_of_call hcallChecked)
        (heval.ofLocals (primitives' := primitives) h.rel.erasure.locals))
      ((hbacked.call h.nodup hcallChecked).evalArgs (h.values.consumeArgs hconsume)
        (alive_of_call_borrowed hcallChecked) hborrowed)
  exact ⟨_, counted', hnext, hcallC, htracks,
    ((hbacked.call h.nodup hcallChecked).locals hlocals).cons
      (fresh_consumeArgs (consumeArgs_of_call hcallChecked) hfresh)
      ((Keeps.grows h.below hgrows).trans (.of_heap rfl rfl)) KindBacked.fresh, hchildren'⟩

end CertiLean.Source.Ownership.Invariant
