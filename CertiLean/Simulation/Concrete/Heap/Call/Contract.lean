/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Locals

/-!
# The ownership contract of a call, at every heap condition

* `Source.Ownership.Invariant.Entry.sublist`: `Entry` holds for every sublist of its tokens.
* `ownedArguments flags arguments`: the arguments at the owned positions of the borrow flags.
* `ObjectArgumentsBoxed objects arguments`: no argument at an object position is an unboxed
  scalar.
* `CallContractWith heap signature objects call`: the ownership contract of a call relation of
  the counted model at a heap condition `heap`, at the borrow flags and the increment cost that
  `signature` gives the callee and the object positions `objects`. A call from a state at
  `Source.Ownership.Invariant.Entry` (at the state itself) for the arguments at the owned
  positions of the borrow flags (`ownedArguments`) and a frame of values the caller keeps, with
  present synchronous children (`ChildrenPresent`) and `heap`, whose counts have room for
  `headroom + cost` (`CountsFit`), with every argument allocated and no unboxed scalar at an
  object parameter (`ObjectArgumentsBoxed`), keeps the caller's reads and returns in a state at
  `Entry` for the result and the same frame, with `ChildrenPresent` and `heap`, with room for
  `headroom`, and with no unboxed scalar result when the callee's result is an object.
  `CallContractWith.imp` moves it between heap conditions that give each other.
* `CallContract signature objects call`: `CallContractWith` at the heap scope
  `State.CascadeHeap`. The room is in the contract because the heap scope alone is not kept by a
  callee's `inc`: a single-threaded count without room saturates to the stuck count, which
  `State.CascadeHeap` excludes.
* `OwnedLocalsCovered.call_frameWith`: under `CallContractWith heap`, at every heap condition
  that writing a local keeps, a call whose owned arguments are the values of the consumed locals
  keeps `OwnedLocalsCovered`, `ChildrenPresent`, `heap` and the room less the cost for the kept
  locals and the result, bound to a new local; `OwnedLocalsCovered.call_frame` is its case of
  `CallContract`.
* `OwnedLocalsCovered.returned`: at `return x` of an owned local, `Entry` for its value and the
  frame (the other owned references are leaked, `Entry.sublist`).
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

/-- `Entry` holds for every sublist of its tokens: dropping owned references lowers the owned
count of each address (`ownedAddressCount_le_of_sublist`), and `State.Covers` is a `≤`. The
dropped references are leaked, not released. -/
theorem Entry.sublist {tokens tokens' : List Runtime.Value} {logical counted : Runtime.State}
    (entry : Entry tokens logical counted) (sublist : tokens'.Sublist tokens) :
    Entry tokens' logical counted :=
  ⟨entry.rel, entry.below, fun address object references lookup count => by
      have le := Runtime.ownedAddressCount_le_of_sublist sublist address
      have cover := entry.covers address object references lookup count
      omega,
    fun address member => entry.live address (sublist.subset member)⟩

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean

/-- The arguments `arguments` at the owned positions of the borrow flags `flags` (`false` is
owned), in order. -/
def ownedArguments {α : Type} (flags : List Bool) (arguments : List α) : List α :=
  (flags.zip arguments).filterMap fun (borrow, value) => if borrow then none else some value

/-- The owned arguments are a sublist of the arguments. -/
theorem ownedArguments_sublist {α : Type} :
    ∀ (flags : List Bool) (arguments : List α), (ownedArguments flags arguments).Sublist arguments
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.Sublist.refl _
  | borrow :: flags, argument :: arguments => by
      have rest := ownedArguments_sublist flags arguments
      unfold ownedArguments at rest ⊢
      cases borrow
      · simpa [List.zip_cons_cons] using rest.cons_cons argument
      · simpa [List.zip_cons_cons] using rest.cons argument

/-- No argument at an object position is an unboxed scalar: `objects` says, position by position,
whether the parameter has an object type. -/
def ObjectArgumentsBoxed (objects : List Bool) (arguments : List Value) : Prop :=
  ∀ argument, (true, argument) ∈ objects.zip arguments → ∀ scalar, argument ≠ .scalar scalar

/-- The ownership contract of a call relation `call` of the counted model at a heap condition
`heap`, at the borrow flags and the increment cost that `signature` gives its callees: a call of a
callee with flags `flags` and cost `cost`, from a state at `Source.Ownership.Invariant.Entry` (at
the state itself) for the owned arguments and any frame `frame` of values the caller keeps, whose
objects have present synchronous children, which satisfies `heap`, whose counts have room
for increments by `headroom + cost` in total (`CountsFit`) below the largest count
(`1 + (headroom + cost) < 2 ^ 31`), with every argument allocated and no unboxed scalar at a
parameter of object type (`ObjectArgumentsBoxed`, at the object positions `(objects callee).1`),
keeps the caller's reads and returns in a state at `Entry` for the result
and `frame` with the same two heap conditions and room for `headroom`, and returns no unboxed
scalar when the result has an object type (`(objects callee).2`). -/
def CallContractWith (heap : State → Prop) (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool)
    (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Name) (flags : List Bool) (cost : Nat) (arguments : List Value)
    (state state' : State) (result : Value) (frame : List Value) (headroom : Nat),
    signature callee = some (flags, cost) → call callee arguments state state' result →
    Source.Ownership.Invariant.Entry (ownedArguments flags arguments ++ frame) state state →
    Source.Ownership.Invariant.ChildrenPresent state ∧ heap state →
    CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state →
    (∀ address, Value.heap address ∈ arguments → (state.heap address).isSome) →
    ObjectArgumentsBoxed (objects callee).1 arguments → 1 + (headroom + cost) < 2 ^ 31 →
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
        Source.Ownership.Invariant.Entry (result :: frame) state' state' ∧
        Source.Ownership.Invariant.ChildrenPresent state' ∧ heap state' ∧
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state' ∧
        ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar)

/-- The ownership contract of a call relation `call` of the counted model in the heap scope:
`CallContractWith` at `State.CascadeHeap`, objects that are uncounted or single-threaded
constructors. The room is a premise because a single-threaded count without room saturates at an
increment to the stuck count, which `State.CascadeHeap` excludes. -/
def CallContract (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool)
    (call : Name → List Value → State → State → Value → Prop) : Prop :=
  CallContractWith State.CascadeHeap signature objects call

/-- `CallContractWith heap` gives `CallContractWith heap'` when `heap'` gives `heap` at the call
(`enter`) and `heap` gives `heap'` at the return (`leave`). -/
theorem CallContractWith.imp {heap heap' : State → Prop}
    {signature : Name → Option (List Bool × Nat)} {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop}
    (contract : CallContractWith heap signature objects call)
    (enter : ∀ state, heap' state → heap state) (leave : ∀ state, heap state → heap' state) :
    CallContractWith heap' signature objects call :=
  fun callee flags cost arguments state state' result frame headroom signature_eq run entry scope
      fits allocated boxed bounded =>
    have done := contract callee flags cost arguments state state' result frame headroom
      signature_eq run entry ⟨scope.1, enter _ scope.2⟩ fits allocated boxed bounded
    ⟨done.1, done.2.1, done.2.2.1, leave _ done.2.2.2.1, done.2.2.2.2⟩

/-- The frame of a call on `OwnedLocalsCovered`: under `CallContractWith heap`, at every heap
condition `heap` that writing a local keeps (`keepsWrite`), a call whose arguments at the owned
positions are the values of the locals `consumed`, from room for `headroom + cost` below the
largest count, keeps `OwnedLocalsCovered` for the result, bound to `resultId`, and the locals
`kept`, with the same frame, the heap conditions `ChildrenPresent` and `heap`, and room for
`headroom`; the call keeps the reads, and its result is no unboxed scalar when `objects` gives
the callee an object result. -/
theorem OwnedLocalsCovered.call_frameWith {heap : State → Prop}
    {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {callee : Name}
    {flags : List Bool} {cost headroom : Nat} {consumed kept : List FVarId}
    {frame arguments : List Value} {state later : State} {result : Value} {resultId : FVarId}
    (ready : OwnedLocalsCovered frame (consumed ++ kept) state)
    (contract : CallContractWith heap signature objects call)
    (keepsWrite : ∀ state fvarId value, heap state → heap (state.write fvarId value))
    (flags_eq : signature callee = some (flags, cost))
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ heap state)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state)
    (owned : ownedArguments flags arguments = consumed.filterMap state.read)
    (allocated : ∀ address, Value.heap address ∈ arguments → (state.heap address).isSome)
    (boxedArguments : ObjectArgumentsBoxed (objects callee).1 arguments)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee arguments state later result)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: kept) (later.write resultId result) ∧
      Source.Ownership.Invariant.ChildrenPresent (later.write resultId result) ∧
      heap (later.write resultId result) ∧
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom
        (later.write resultId result) ∧
      (∀ fvarId, later.read fvarId = state.read fvarId) ∧
      ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar) := by
  have entry :
      Source.Ownership.Invariant.Entry ((consumed ++ kept).filterMap state.read ++ frame) state
        state := ready
  rw [List.filterMap_append, List.append_assoc, ← owned] at entry
  obtain ⟨reads, entry', children', cascade', fits', boxedResult⟩ :=
    contract callee flags cost arguments state later result (kept.filterMap state.read ++ frame)
      headroom flags_eq run entry scope fits allocated boxedArguments bounded
  have same : later.read = state.read := funext reads
  have head : (later.write resultId result).read resultId = some result := by
    rw [State.read_write]
    simp
  have values : (resultId :: kept).filterMap (later.write resultId result).read =
      result :: kept.filterMap state.read := by
    rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh, same]
  refine ⟨?_, children'.write resultId result, keepsWrite _ resultId result cascade', fits', reads,
    boxedResult⟩
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.cons_append]
  exact entry'.write resultId result

/-- The frame of a call on `OwnedLocalsCovered` under `CallContract`, in the heap scope
(`ChildrenPresent` and `State.CascadeHeap`): `OwnedLocalsCovered.call_frameWith` at
`State.CascadeHeap`. -/
theorem OwnedLocalsCovered.call_frame {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop} {callee : Name}
    {flags : List Bool} {cost headroom : Nat} {consumed kept : List FVarId}
    {frame arguments : List Value} {state later : State} {result : Value} {resultId : FVarId}
    (ready : OwnedLocalsCovered frame (consumed ++ kept) state)
    (contract : CallContract signature objects call)
    (flags_eq : signature callee = some (flags, cost))
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state)
    (owned : ownedArguments flags arguments = consumed.filterMap state.read)
    (allocated : ∀ address, Value.heap address ∈ arguments → (state.heap address).isSome)
    (boxedArguments : ObjectArgumentsBoxed (objects callee).1 arguments)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : call callee arguments state later result)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: kept) (later.write resultId result) ∧
      Source.Ownership.Invariant.ChildrenPresent (later.write resultId result) ∧
      (later.write resultId result).CascadeHeap ∧
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom
        (later.write resultId result) ∧
      (∀ fvarId, later.read fvarId = state.read fvarId) ∧
      ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar) :=
  ready.call_frameWith contract (fun _ _ _ cascade => cascade.write _ _) flags_eq scope fits owned
    allocated boxedArguments bounded run fresh

/-- At `return x` of an owned local `x` that reads `value`, `OwnedLocalsCovered frame owned`
gives `Entry` for `value` and the frame: `x` brings its token to the front and the tokens of the
other owned locals are dropped (`Entry.sublist`). -/
theorem OwnedLocalsCovered.returned {frame : List Value} {owned : List FVarId}
    {fvarId : FVarId} {state : State} {value : Value}
    (ready : OwnedLocalsCovered frame owned state)
    (owned_mem : fvarId ∈ owned) (read : state.read fvarId = some value) :
    Source.Ownership.Invariant.Entry (value :: frame) state state := by
  have member : value ∈ owned.filterMap state.read :=
    List.mem_filterMap.mpr ⟨fvarId, owned_mem, read⟩
  have entry : Source.Ownership.Invariant.Entry
      (value :: ((owned.filterMap state.read).erase value ++ frame)) state state :=
    Source.Ownership.Invariant.Entry.perm ready
      ((List.perm_cons_erase member).append (List.Perm.refl frame))
  exact entry.sublist ((List.sublist_append_right _ frame).cons_cons value)

end CertiLean.Runtime
