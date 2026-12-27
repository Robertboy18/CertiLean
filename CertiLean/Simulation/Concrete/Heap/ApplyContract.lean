/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call.Contract

/-!
# The ownership contract of a closure application, at every heap condition

A closure application `let y := f xs` passes one reference to the closure `f` and one to each
argument `xs` to the runtime's application of the closure, and owns its result. This module states
the contract of an application relation of the counted model at a heap condition, and the frame of
an application on `OwnedLocalsCovered`, the counterparts of `CallContractWith` and
`OwnedLocalsCovered.call_frameWith` at the call of a closure:

* `ApplyContractWith heap cost apply`: an application of a closure to arguments, from a state at
  `Source.Ownership.Invariant.Entry` (at the state itself) for the closure, the arguments and any
  frame `frame` of values the caller keeps, with present synchronous children (`ChildrenPresent`)
  and `heap`, whose counts have room for `headroom + cost` (`CountsFit`) below the largest count,
  with the closure and every argument allocated and none an unboxed scalar, keeps the caller's
  reads and returns in a state at `Entry` for the result and the same frame, with
  `ChildrenPresent` and `heap` and room for `headroom`, and its result is no unboxed scalar.
  `cost` bounds the increments of every application.
* `OwnedLocalsCovered.apply_frameWith`: under `ApplyContractWith heap`, at every heap condition
  that writing a local keeps, an application whose closure and arguments are the values of the
  consumed locals keeps `OwnedLocalsCovered`, `ChildrenPresent`, `heap` and the room less the cost
  for the kept locals and the result, bound to a new local.

Both hold for every heap condition, cost, application relation, frame and state.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- The ownership contract of an application relation `apply` of the counted model at a heap
condition `heap` and the increment cost `cost`: an application of the closure `closure` to
`arguments`, from a state at `Source.Ownership.Invariant.Entry` (at the state itself) for the
closure, the arguments and any frame `frame` of values the caller keeps, whose objects have present
synchronous children, which satisfies `heap`, whose counts have room for increments by
`headroom + cost` in total (`CountsFit`) below the largest count (`1 + (headroom + cost) < 2 ^ 31`),
with the closure and every argument allocated and none an unboxed scalar, keeps the caller's reads
and returns in a state at `Entry` for the result and `frame` with the same two heap conditions and
room for `headroom`, and returns no unboxed scalar. -/
def ApplyContractWith (heap : State → Prop) (cost : Nat)
    (apply : Value → List Value → State → State → Value → Prop) : Prop :=
  ∀ (closure : Value) (arguments : List Value) (state state' : State) (result : Value)
    (frame : List Value) (headroom : Nat),
    apply closure arguments state state' result →
    Source.Ownership.Invariant.Entry (closure :: arguments ++ frame) state state →
    Source.Ownership.Invariant.ChildrenPresent state ∧ heap state →
    CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state →
    (∀ address, Value.heap address ∈ closure :: arguments → (state.heap address).isSome) →
    (∀ value ∈ closure :: arguments, ∀ scalar, value ≠ .scalar scalar) →
    1 + (headroom + cost) < 2 ^ 31 →
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
        Source.Ownership.Invariant.Entry (result :: frame) state' state' ∧
        Source.Ownership.Invariant.ChildrenPresent state' ∧ heap state' ∧
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state' ∧
        ∀ scalar, result ≠ .scalar scalar

/-- **The frame of a closure application on `OwnedLocalsCovered`.** Under
`ApplyContractWith heap cost apply`, at every heap condition `heap` that writing a local keeps
(`keepsWrite`), an application whose closure and arguments are the values of the locals
`consumed`, from room for `headroom + cost` below the largest count, keeps `OwnedLocalsCovered`
for the result, bound to `resultId`, and the locals `kept`, with the same frame, the heap
conditions `ChildrenPresent` and `heap`, and room for `headroom`; the application keeps the reads,
and its result is no unboxed scalar. It holds for every frame, locals and state. -/
theorem OwnedLocalsCovered.apply_frameWith {heap : State → Prop} {cost headroom : Nat}
    {apply : Value → List Value → State → State → Value → Prop} {consumed kept : List FVarId}
    {frame arguments : List Value} {closure result : Value} {state later : State}
    {resultId : FVarId}
    (ready : OwnedLocalsCovered frame (consumed ++ kept) state)
    (contract : ApplyContractWith heap cost apply)
    (keepsWrite : ∀ state fvarId value, heap state → heap (state.write fvarId value))
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ heap state)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state)
    (owned : consumed.filterMap state.read = closure :: arguments)
    (allocated : ∀ address, Value.heap address ∈ closure :: arguments →
      (state.heap address).isSome)
    (boxed : ∀ value ∈ closure :: arguments, ∀ scalar, value ≠ .scalar scalar)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (run : apply closure arguments state later result)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    OwnedLocalsCovered frame (resultId :: kept) (later.write resultId result) ∧
      Source.Ownership.Invariant.ChildrenPresent (later.write resultId result) ∧
      heap (later.write resultId result) ∧
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom
        (later.write resultId result) ∧
      (∀ fvarId, later.read fvarId = state.read fvarId) ∧
      ∀ scalar, result ≠ .scalar scalar := by
  have entry :
      Source.Ownership.Invariant.Entry ((consumed ++ kept).filterMap state.read ++ frame) state
        state := ready
  rw [List.filterMap_append, List.append_assoc, owned, List.cons_append] at entry
  obtain ⟨reads, entry', children', heap', fits', boxedResult⟩ :=
    contract closure arguments state later result (kept.filterMap state.read ++ frame) headroom
      run (by rwa [List.cons_append]) scope fits allocated boxed bounded
  have same : later.read = state.read := funext reads
  have head : (later.write resultId result).read resultId = some result := by
    rw [State.read_write]
    simp
  have values : (resultId :: kept).filterMap (later.write resultId result).read =
      result :: kept.filterMap state.read := by
    rw [List.filterMap_cons, head, Source.Ownership.Invariant.filterMap_read_write fresh, same]
  refine ⟨?_, children'.write resultId result, keepsWrite _ resultId result heap',
    fits'.write _ _, reads, boxedResult⟩
  show Source.Ownership.Invariant.Entry (_ ++ frame) _ _
  rw [values, List.cons_append]
  exact entry'.write resultId result

end CertiLean.Runtime
