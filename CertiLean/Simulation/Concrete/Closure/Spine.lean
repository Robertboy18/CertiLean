/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.LastReference
public import CertiLean.Simulation.Concrete.Cases.ObjTag
public import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Constructor spines

A body that branches on a parameter and calls itself in tail position on a field of it (the tail
of a list, a subtree of a tree) branches on that field in the next round, so at every restart the
field it passes on must be a constructor value (`ObjectTagDiscriminant`). A field of a constructor
need not be one, so the fact of such a loop is about the whole spine of the parameter.

* `SpineConstructors indices state value`: `value` is a constructor value of `state`, and so is
  every object field of its constructor at a position among `indices`, again with its own fields
  at `indices`.
* `SpineConstructors.objectTag`, `SpineConstructors.caseTagBounded`: a spine value is a constructor
  value, so its tag is exactly representable by the result of `lean_obj_tag`.
* `SpineConstructors.of_treeHolds`: a value of the tree shape `TreeHolds` (the shape a module's
  shape signature claims for a parameter of a recursive inductive type) is a spine value at its
  recursive positions.
* `SpineConstructors.projection`: the field of a spine value at a position among `indices` is a
  spine value.
* `SpineConstructors.of_payloads`, `SpineConstructors.of_heap_eq`: a spine value stays one in a
  state that keeps the payload of every object, or the heap.
* `SpineConstructors.increment`: a spine value stays one over a nonpersistent increment.
* `SpineConstructors.of_reached`: a spine value stays one in a state that keeps the payload of
  every object that a worklist reaching it reaches, on a heap of single-threaded or saturated
  objects.
* `SpineConstructors.of_shapesOf`, `SpineConstructors.release`: a spine value stays one in a state
  that keeps the shapes and every object that a worklist reaching it reaches, so the spine of
  another owned local survives the release of an owned local;
  `ReferenceDecrement.release_of_unknown`: a decrement with no known object count is such a
  release.
* `ApplicationsKeepFrameShapes applyClosure`, `SpineConstructors.applyClosure`: the premise that
  closure applications keep the payload of every object that the further values of the caller
  reach, under which the spine of such a value survives an application.

All results hold for every state, every value and every list of positions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- `SpineConstructors indices state value`: `value` is a tagged scalar whose payload is below
`2^32`, or a heap object of `state` whose payload is a constructor each of whose object fields at a
position among `indices` is again `SpineConstructors indices state`. At `indices = [1]` the values
of this kind of a list type are the lists whose every tail is a constructor value. -/
inductive SpineConstructors (indices : List Nat) (state : CertiLean.Runtime.State) :
    CertiLean.Runtime.Value → Prop where
  | tagged (payload : Nat) (fits : payload < UInt32.size) :
      SpineConstructors indices state (.tagged payload)
  | heap (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject)
      (lookup : state.heap address = some object)
      (objectFields : List CertiLean.Runtime.Value) (usizeFields : List UInt64)
      (scalarBytes : List UInt8)
      (constructor : object.payload = .constructor objectFields usizeFields scalarBytes)
      (fields :
        ∀ index ∈ indices, ∀ field, objectFields[index]? = some field →
          SpineConstructors indices state field) :
      SpineConstructors indices state (.heap address)

/-- A spine value is a constructor value. -/
theorem SpineConstructors.objectTag {indices : List Nat} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (spine : SpineConstructors indices state value) :
    ObjectTagDiscriminant state value := by
  cases spine with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor _ =>
      exact .heap address object lookup objectFields usizeFields scalarBytes constructor

/-- A spine value is a tagged scalar below `2^32` or a heap value, whose tag the result of
`lean_obj_tag` represents exactly (`Value.ObjectCaseTagBounded`). -/
theorem SpineConstructors.caseTagBounded {indices : List Nat} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (spine : SpineConstructors indices state value) :
    value.ObjectCaseTagBounded := by
  cases spine with
  | tagged payload fits => exact .tagged payload fits
  | heap address => exact .heap address

/-- The object field that a projection at a position among `indices` reads from a spine value is
a spine value. -/
theorem SpineConstructors.projection {indices : List Nat} {index : Nat}
    {state later : CertiLean.Runtime.State} {value result : CertiLean.Runtime.Value}
    (spine : SpineConstructors indices state value) (member : index ∈ indices)
    (projection : CertiLean.Runtime.ObjectProjection index value state later result) :
    SpineConstructors indices state result := by
  cases projection with
  | constructor lookup payload field =>
    cases spine with
    | heap _ object' lookup' _ _ _ constructor fields =>
      rw [lookup] at lookup'
      cases lookup'
      rw [payload] at constructor
      cases constructor
      exact fields index member _ field

/-- A spine value stays one in a state that keeps the payload of every object at its address. -/
theorem SpineConstructors.of_payloads {indices : List Nat}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (kept : ∀ address object, state.heap address = some object →
      ∃ object', later.heap address = some object' ∧ object'.payload = object.payload)
    (spine : SpineConstructors indices state value) : SpineConstructors indices later value := by
  induction spine with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor _ fields =>
      obtain ⟨object', lookup', payload⟩ := kept address object lookup
      exact .heap address object' lookup' objectFields usizeFields scalarBytes
        (payload.trans constructor) fields

/-- A spine value stays one in a state with the same heap, such as the state after the write of a
local. -/
theorem SpineConstructors.of_heap_eq {indices : List Nat}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (heap_eq : later.heap = state.heap) (spine : SpineConstructors indices state value) :
    SpineConstructors indices later value :=
  spine.of_payloads fun _ object lookup => ⟨object, by rw [heap_eq]; exact lookup, rfl⟩

/-- **A tree value is a spine value.** A value of the tree shape `TreeHolds heap layouts recursive`
in the heap of `state` is a spine value at the positions `recursive`: each object of the tree
matches a constructor layout (`ConstructorLayout.Matches`), so its payload is a constructor, and
its object fields at those positions are tree values again. -/
theorem SpineConstructors.of_treeHolds {heap : CertiLean.Runtime.Heap}
    {layouts : List CertiLean.Simulation.Concrete.Heap.ConstructorLayout} {recursive : List Nat}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (heap_eq : state.heap = heap)
    (tree : CertiLean.Simulation.Concrete.Heap.TreeHolds heap layouts recursive value) :
    SpineConstructors recursive state value := by
  induction tree with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup _ _ matched _ fields =>
      obtain ⟨-, objectFields, usizeFields, scalarBytes, payload, -⟩ := matched
      exact .heap address object (by rw [heap_eq]; exact lookup) objectFields usizeFields
        scalarBytes payload fun _ member _ atIndex => fields payload member atIndex

/-- An increment without a persistence mark preserves every object payload. -/
theorem _root_.CertiLean.Runtime.Increment.samePayloads
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check false state later) :
    ∀ a o, state.heap a = some o → ∃ p, later.heap a = some p ∧ p.payload = o.payload := by
  cases step with
  | taggedChecked => exact fun _ o h => ⟨o, h, rfl⟩
  | @heap object address _ _ _ lookup =>
    intro target found foundLookup
    by_cases same : target = address
    · subst same
      rw [lookup] at foundLookup
      cases foundLookup
      exact ⟨_, CertiLean.Runtime.Heap.insert_self _ _ _, rfl⟩
    · exact ⟨found, by
        simpa [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert, same]
          using foundLookup, rfl⟩

/-- A spine value stays one over a nonpersistent increment, which changes only the count of the
object it increments. -/
theorem SpineConstructors.increment {indices : List Nat} {value tag : CertiLean.Runtime.Value}
    {count : Nat} {check : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check false state later)
    (spine : SpineConstructors indices state tag) : SpineConstructors indices later tag :=
  spine.of_payloads step.samePayloads

/-- **A spine value stays one where the objects it reaches keep their payloads.** On a heap of
single-threaded or saturated objects every object of the spine of a value that a worklist reaches
is reached by that worklist (`Reaches.field`), so a state that keeps the payload of every object
the worklist reaches keeps the spine. -/
theorem SpineConstructors.of_reached {indices : List Nat}
    {state later : CertiLean.Runtime.State} {worklist : List CertiLean.Runtime.Value}
    {value : CertiLean.Runtime.Value} (single : state.SingleOrStuckHeap)
    (kept : ∀ address object, CertiLean.Runtime.Reaches state worklist address →
      state.heap address = some object →
        ∃ object', later.heap address = some object' ∧ object'.payload = object.payload)
    (spine : SpineConstructors indices state value)
    (root : ∀ address, value = .heap address → CertiLean.Runtime.Reaches state worklist address) :
    SpineConstructors indices later value := by
  revert root
  induction spine with
  | tagged payload fits => exact fun _ => .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor _ fields =>
      intro root
      have reached := root address rfl
      obtain ⟨object', lookup', payload⟩ := kept address object reached lookup
      refine .heap address object' lookup' objectFields usizeFields scalarBytes
        (payload.trans constructor) fun index member field atIndex => ?_
      exact fields index member field atIndex fun target field_eq => by
        subst field_eq
        exact .field reached lookup (single address object lookup) constructor
          (List.mem_of_getElem? atIndex)

/-- **A spine value stays one in a state that keeps the shapes and what a worklist reaches.** In a
state `later` that keeps the shapes of `state` (`State.ShapesOf`), whose objects are
single-threaded or saturated and that allocates every object that a worklist reaches in `later`,
a spine value of `state` whose object the worklist reaches is a spine value of `later`: each
object of its spine is reached there, so it is allocated, with the payload it had. -/
theorem SpineConstructors.of_shapesOf {indices : List Nat}
    {state later : CertiLean.Runtime.State} {worklist : List CertiLean.Runtime.Value}
    {value : CertiLean.Runtime.Value} (shapes : later.ShapesOf state)
    (single : later.SingleOrStuckHeap)
    (present : ∀ address, CertiLean.Runtime.Reaches later worklist address →
      (later.heap address).isSome)
    (spine : SpineConstructors indices state value)
    (root : ∀ address, value = .heap address → CertiLean.Runtime.Reaches later worklist address) :
    SpineConstructors indices later value := by
  revert root
  induction spine with
  | tagged payload fits => exact fun _ => .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor _ fields =>
      intro root
      have reached := root address rfl
      obtain ⟨object', lookup'⟩ := Option.isSome_iff_exists.mp (present address reached)
      obtain ⟨found, foundLookup, payload, -⟩ := shapes address object' lookup'
      obtain rfl := Option.some.inj (lookup.symm.trans foundLookup)
      refine .heap address object' lookup' objectFields usizeFields scalarBytes
        (payload.trans constructor) fun index member field atIndex => ?_
      exact fields index member field atIndex fun target field_eq => by
        subst field_eq
        exact .field reached lookup' (single address object' lookup') (payload.trans constructor)
          (List.mem_of_getElem? atIndex)

/-- A nonpersistent single decrement with no known object count is a synchronous release of the
value down to the empty worklist: a tagged scalar releases nothing, and the decrement of a heap
value is its release (`ReferenceDecrement.genericHeap`). -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.release_of_unknown
    {value : CertiLean.Runtime.Value} {check : Bool} {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    CertiLean.Runtime.SynchronousRelease [value] state [] later := by
  cases step with
  | taggedChecked payload => exact .tail (.tagged payload [] _) (.refl [] _)
  | genericHeap _ release => exact release

/-- **The spine of another owned local survives the release of an owned local.** A synchronous
release of the value of an owned local `x` (`member`) of `OwnedLocalsReady` locals, whatever
values it leaves on its worklist (`rest`), keeps the shapes (`SynchronousRelease.shapesOf`) and
leaves the other owned locals `OwnedLocalsReady` (`OwnedLocalsReady.release`): every object that
they reach is allocated, so the spine value of another owned local (`otherMember`) stays one. -/
theorem SpineConstructors.release {indices : List Nat} {closures : Bool}
    {owned borrowed : List FVarId} {objectId other : FVarId}
    {value tag : CertiLean.Runtime.Value} {rest : List CertiLean.Runtime.Value}
    {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (otherMember : other ∈ owned.erase objectId) (otherRead : state.read other = some tag)
    (spine : SpineConstructors indices state tag) : SpineConstructors indices later tag := by
  have after := (ready.perm (List.perm_cons_erase member)).release read release
  have laterRead := (release.preserves_read other).trans otherRead
  refine spine.of_shapesOf (worklist := (owned.erase objectId).filterMap later.read)
    release.shapesOf after.2.2.1 (fun address reaches => ?_) fun address tag_eq => ?_
  · obtain ⟨object, lookup, _⟩ := after.1 address reaches
    simp [lookup]
  · subst tag_eq
    exact .root (List.mem_filterMap.mpr ⟨other, otherMember, laterRead⟩)

/-- `ApplicationsKeepFrameShapes applyClosure`: every application `applyClosure closure values
state finalState result` from a state where the closure, its arguments and further values `frame`
of the caller form an `ArgumentsReady` worklist (at `closures := true`) keeps, at its address, the
payload of every object that `frame` reaches. The caller holds the references of `frame`, so such
an object is never the application's alone to free or to reuse; its count may change. It is a
premise on the applications of the model, beside `ApplicationsKeepReady`. -/
def ApplicationsKeepFrameShapes (applyClosure : CertiLean.Runtime.Value →
    List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
    CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ ⦃closure values state finalState result⦄, applyClosure closure values state finalState result →
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Runtime.ArgumentsReady (closure :: values ++ frame) state true →
      ∀ address object, CertiLean.Runtime.Reaches state frame address →
        state.heap address = some object →
          ∃ object', finalState.heap address = some object' ∧ object'.payload = object.payload

/-- **The spine of a further value of the caller survives a closure application.** Under
`ApplicationsKeepFrameShapes`, an application from an `ArgumentsReady` state of the closure, its
arguments and further values `frame` keeps the spine value of every member of `frame`
(`SpineConstructors.of_reached`, on the heap of single-threaded or saturated objects of
`ArgumentsReady`). -/
theorem SpineConstructors.applyClosure {indices : List Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (keeps : ApplicationsKeepFrameShapes applyClosure)
    {closure result tag : CertiLean.Runtime.Value} {values frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (apply : applyClosure closure values state finalState result)
    (ready : CertiLean.Runtime.ArgumentsReady (closure :: values ++ frame) state true)
    (member : tag ∈ frame) (spine : SpineConstructors indices state tag) :
    SpineConstructors indices finalState tag :=
  spine.of_reached ready.2.2.1 (keeps apply frame ready) fun _ tag_eq => .root (tag_eq ▸ member)

end CertiLean.CompCert.V318.Concrete.Runtime
