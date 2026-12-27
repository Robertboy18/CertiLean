/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Final

/-!
# The facts of the covered route across a scalar store

A scalar store `sset x[i, o] : t := v` (`CertiLean.Runtime.ScalarSet`) replaces the constructor
cell of `x` by the same cell with other scalar bytes (`HeapObject.withScalarBytes`), and a
machine-word store `uset x[i] := v` (`CertiLean.Runtime.USizeSet`) by the same cell with another
machine-word field (`HeapObject.withUSizeField`): the locals, the header and the synchronous
children stay. So both keep every fact of the covered route (`CoveredFact` and the room of the
counts, Heap/CoveredRun.lean):

* `Source.Ownership.Invariant.Entry.replaceObject`: replacing an object of a state by one with the
  same header and the same synchronous children keeps `Entry` at the state itself.
* `OwnedLocalsCovered.scalarSet`, `Source.Ownership.Invariant.ChildrenPresent.scalarSet`,
  `State.CascadeHeap.scalarSet` and `CountsFit.scalarSet`: a scalar store keeps
  `OwnedLocalsCovered`, `ChildrenPresent`, `State.CascadeHeap` and `CountsFit`.
* `OwnedLocalsCovered.usizeSet`, `Source.Ownership.Invariant.ChildrenPresent.usizeSet`,
  `State.CascadeHeap.usizeSet` and `CountsFit.usizeSet`: the same for a machine-word store.
* `State.KindHeap.scalarSet`, `State.KindHeap.usizeSet`: both stores keep `State.KindHeap kind` at
  every `kind` that holds of every constructor payload; the `State.CascadeHeap` lemmas are their
  instances.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- Replacing an object of `state` by one with the same header and the same synchronous children
keeps `Entry` at the state itself: the frontier, the counts, the synchronous heap edges into every
address and the present addresses stay. -/
theorem Entry.replaceObject {tokens : List Runtime.Value} {state : Runtime.State}
    (entry : Entry tokens state state) {address : Address} {object replacement : HeapObject}
    (lookup : state.heap address = some object) (header : replacement.header = object.header)
    (children : replacement.payload.synchronousChildren? = object.payload.synchronousChildren?) :
    Entry tokens (state.replaceObject address replacement)
      (state.replaceObject address replacement) := by
  have contribution : ∀ source target,
      (state.replaceObject address replacement).heap.ownedContribution source target =
        state.heap.ownedContribution source target := by
    intro source target
    by_cases same : source = address
    · subst same
      simp only [State.replaceObject, Heap.ownedContribution, Heap.insert_self, lookup,
        HeapObject.synchronousOwnedCount, children]
    · simp only [State.replaceObject, Heap.ownedContribution, Heap.insert_other _ _ _ _ same]
  have count : ∀ target, (state.replaceObject address replacement).heapOwnedCount target =
      state.heapOwnedCount target := by
    intro target
    unfold State.heapOwnedCount
    rw [← Heap.ownedCountUpToExcept_nil, ← Heap.ownedCountUpToExcept_nil]
    exact Heap.ownedCountUpToExcept_congr_outside (fun source _ => contribution source target) _
  refine ⟨Rel.refl _, State.replaceObject_heapBelowNext state address object replacement
      entry.below lookup, fun other found references hfound hcount => ?_,
    fun other member => state.replaceObject_isSome address replacement (entry.live other member)⟩
  rw [count]
  by_cases same : other = address
  · subst same
    obtain rfl : replacement = found :=
      Option.some.inj ((Heap.insert_self _ _ _).symm.trans hfound)
    exact entry.covers other object references lookup (header ▸ hcount)
  · rw [show (state.replaceObject address replacement).heap other = state.heap other from
      Heap.insert_other _ _ _ _ same] at hfound
    exact entry.covers other found references hfound hcount

/-- A scalar store keeps `ChildrenPresent`: it keeps the synchronous children of the cell. -/
theorem ChildrenPresent.scalarSet {state later : Runtime.State} {byteOrder : ByteOrder}
    {object value : Runtime.Value} {wordIndex offset : Nat} {type : Lean.Expr}
    (present : ChildrenPresent state)
    (step : ScalarSet byteOrder object wordIndex offset value type state later) :
    ChildrenPresent later := by
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact present.replaceObject lookup (HeapObject.withScalarBytes_synchronousChildren? _ _ _)

/-- A machine-word store keeps `ChildrenPresent`: it keeps the synchronous children of the
cell. -/
theorem ChildrenPresent.usizeSet {state later : Runtime.State} {object value : Runtime.Value}
    {index : Nat} (present : ChildrenPresent state)
    (step : USizeSet object index value state later) : ChildrenPresent later := by
  cases step with
  | constructor lookup _ _ _ =>
      exact present.replaceObject lookup (HeapObject.withUSizeField_synchronousChildren? _ _ _)

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

open Lean

/-- A scalar store keeps `OwnedLocalsCovered`: it keeps the locals, and the cell it replaces keeps
its header and its synchronous children (`Source.Ownership.Invariant.Entry.replaceObject`). -/
theorem OwnedLocalsCovered.scalarSet {frame : List Value} {owned : List FVarId}
    {state later : State} {byteOrder : ByteOrder} {object value : Value}
    {wordIndex offset : Nat} {type : Expr} (ready : OwnedLocalsCovered frame owned state)
    (step : ScalarSet byteOrder object wordIndex offset value type state later) :
    OwnedLocalsCovered frame owned later := by
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact Source.Ownership.Invariant.Entry.replaceObject ready lookup
        (HeapObject.withScalarBytes_header _ _ _)
        (HeapObject.withScalarBytes_synchronousChildren? _ _ _)

/-- A scalar store keeps `State.KindHeap kind` at every `kind` that holds of every constructor
payload: the cell keeps its header and stays a constructor. -/
theorem State.KindHeap.scalarSet {kind : Payload → Prop} {state later : State}
    {byteOrder : ByteOrder} {object value : Value} {wordIndex offset : Nat} {type : Expr}
    (heap : state.KindHeap kind)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (step : ScalarSet byteOrder object wordIndex offset value type state later) :
    later.KindHeap kind := by
  cases step with
  | constructor lookup payload _ _ _ _ =>
      apply heap.replaceObject
      rw [HeapObject.withScalarBytes_header]
      rcases heap _ _ lookup with uncounted | ⟨references, single, _⟩
      · exact .inl uncounted
      · refine .inr ⟨references, single, ?_⟩
        unfold HeapObject.withScalarBytes
        rw [payload]
        exact constructor _ _ _

/-- A scalar store keeps `State.CascadeHeap`: the cell keeps its header and stays a
constructor. -/
theorem State.CascadeHeap.scalarSet {state later : State} {byteOrder : ByteOrder}
    {object value : Value} {wordIndex offset : Nat} {type : Expr} (cascade : state.CascadeHeap)
    (step : ScalarSet byteOrder object wordIndex offset value type state later) :
    later.CascadeHeap :=
  (cascade.kindHeap.scalarSet (fun _ _ _ => ⟨_, _, _, rfl⟩) step).cascadeHeap

/-- A machine-word store keeps `OwnedLocalsCovered`: it keeps the locals, and the cell it replaces
keeps its header and its synchronous children (`Source.Ownership.Invariant.Entry.replaceObject`). -/
theorem OwnedLocalsCovered.usizeSet {frame : List Value} {owned : List FVarId}
    {state later : State} {object value : Value} {index : Nat}
    (ready : OwnedLocalsCovered frame owned state)
    (step : USizeSet object index value state later) : OwnedLocalsCovered frame owned later := by
  cases step with
  | constructor lookup _ _ _ =>
      exact Source.Ownership.Invariant.Entry.replaceObject ready lookup
        (HeapObject.withUSizeField_header _ _ _)
        (HeapObject.withUSizeField_synchronousChildren? _ _ _)

/-- A machine-word store keeps `State.KindHeap kind` at every `kind` that holds of every
constructor payload: the cell keeps its header and stays a constructor. -/
theorem State.KindHeap.usizeSet {kind : Payload → Prop} {state later : State} {object value : Value}
    {index : Nat} (heap : state.KindHeap kind)
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (step : USizeSet object index value state later) : later.KindHeap kind := by
  cases step with
  | constructor lookup payload _ _ =>
      apply heap.replaceObject
      rw [HeapObject.withUSizeField_header]
      rcases heap _ _ lookup with uncounted | ⟨references, single, _⟩
      · exact .inl uncounted
      · refine .inr ⟨references, single, ?_⟩
        unfold HeapObject.withUSizeField
        rw [payload]
        exact constructor _ _ _

/-- A machine-word store keeps `State.CascadeHeap`: the cell keeps its header and stays a
constructor. -/
theorem State.CascadeHeap.usizeSet {state later : State} {object value : Value} {index : Nat}
    (cascade : state.CascadeHeap) (step : USizeSet object index value state later) :
    later.CascadeHeap :=
  (cascade.kindHeap.usizeSet (fun _ _ _ => ⟨_, _, _, rfl⟩) step).cascadeHeap

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- A scalar store keeps `CountsFit`: the cell it replaces keeps its header. -/
theorem CountsFit.scalarSet {headroom : Nat} {state later : CertiLean.Runtime.State}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Lean.Expr} (fits : CountsFit headroom state)
    (step : CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state
      later) :
    CountsFit headroom later := by
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact fits.replaceObject
        ((CertiLean.Runtime.HeapObject.withScalarBytes_header _ _ _).symm ▸ fits _ _ lookup)

/-- A machine-word store keeps `CountsFit`: the cell it replaces keeps its header. -/
theorem CountsFit.usizeSet {headroom : Nat} {state later : CertiLean.Runtime.State}
    {object value : CertiLean.Runtime.Value} {index : Nat} (fits : CountsFit headroom state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    CountsFit headroom later := by
  cases step with
  | constructor lookup _ _ _ =>
      exact fits.replaceObject
        ((CertiLean.Runtime.HeapObject.withUSizeField_header _ _ _).symm ▸ fits _ _ lookup)

end CertiLean.CompCert.V318.Concrete.Runtime
