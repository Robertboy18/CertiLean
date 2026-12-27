/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.KnownCovers
public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Concrete.Heap.Covered.Locals
public import CertiLean.Simulation.Concrete.Heap.Shape
public import CertiLean.Simulation.Contract.Increment
public import CertiLean.Source.Ownership.Invariant

/-!
# Shapes after a release

A final decrement frees its object and releases the object's fields, so it is not a shape step
(`ShapeStep`): a value whose shape reads a freed cell loses it. This module proves the frame of
every release: the shapes that hold in the part of the heap the release leaves hold after it.

* `CertiLean.Runtime.Heap.restrict heap later`: the objects of `heap` at the addresses where
  `later` has an object; `Heap.restrict_self`, `Heap.restrict_erase`, and
  `Heap.restrict_insert_away`, `Heap.restrict_erase_away` (a write or an erasure at an address
  outside the restriction does not change it).
* `ObjectShape.Holds.heap_isSome`: a value of every shape at an address has an object there.
* `ObjectShape.ownCell`, `ObjectShape.Holds.restrictOwnCell`: the shapes that read at most the
  value's own cell (`.live`, `.constructor`); a value of such a shape at an address keeps its shape
  in the heap restricted to every heap with an object at its address.
* `TreeHolds.restrict`, `TreeAtHolds.restrict`, `ObjectShape.Holds.restrict`: a value of every
  shape at an address the later heap keeps keeps its shape in the restricted heap when the later
  heap keeps every object field cell of every constructor it keeps.
* `CertiLean.Runtime.SynchronousRelease.absent`: a release frees cells and never adds one.
* `CertiLean.Runtime.SynchronousReleaseStep.shapesKept`: one release step keeps the shapes of the
  heap restricted to every heap that has no object at a cell the step frees.
* `CertiLean.Runtime.SynchronousRelease.shapesKeptOn`: every release keeps the shapes of the heap
  restricted to every heap that has no object at a cell the release frees.
* `CertiLean.Runtime.SynchronousRelease.shapesKept`: every release, final steps included, keeps
  the shapes of the earlier heap restricted to the cells it leaves
  (`ShapesKept (state.heap.restrict later.heap) later.heap`).
* `CertiLean.Runtime.ConstructorReleaseFields.absent`, `ConstructorReleaseFields.shapesKeptOn`:
  the release of the object fields of a constructor never adds a cell, and keeps the shapes of
  the heap restricted to every heap without the constructor's cell and the cells it frees.
* `CertiLean.Runtime.SynchronousRelease.constructorKept`: a release from a covering state keeps
  the constructor shape of every root.
* `CertiLean.Runtime.ReferenceDecrement.shapesKept`: the frame of `SynchronousRelease.shapesKept`
  for every non-persistent decrement (`lean_dec`, `lean_dec_ref`, and the decrements of a known
  layout, shared or exclusive).
* `CertiLean.Runtime.SynchronousRelease.heap_isSome_of_child_ownershipBalanced`,
  `SynchronousRelease.heap_isSome_of_child`, `ConstructorReleaseField.heap_isSome_of_child`,
  `ConstructorReleaseFields.heap_isSome_of_child`, `ReferenceDecrement.heap_isSome_of_child`: a
  release from a balanced or covering state, and every non-persistent decrement from a covering
  state, frees no owned child of an object it leaves.

* `LocalsShaped.restrictOwnCell`, `LocalsShaped.restrict`, `HeapInvariant.decrement`: the heap
  invariant of the shape witness (`HeapInvariant`) holds after every non-persistent decrement,
  final ones included, when the locals keep their claimed shapes in the heap restricted to the
  cells the decrement leaves; for own-cell shapes it is enough that every shaped local holds a
  cell the decrement leaves, and for every shape that the decrement also frees no object field
  cell of a constructor it leaves.
* `HeapInvariant.releaseCovered`: the invariant, for every claimed shape, through every release
  from a state that covers the roots and the worklist, when every shaped local holds a root.
* `ShapeContext.drop`, `ShapeContext.drop_isSome`, `LocalsShaped.drop`,
  `HeapInvariant.decrementCovered`: the shape witness without the claim of a dead local, and the
  invariant under it, for every claimed shape, through every non-persistent decrement (generic or
  of a known layout) from a covering state (`ReferenceDecrement.coversRoots`,
  `ReferenceDecrement.heap_isSome_of_child`).
* `HeapInvariant.decrementOwnedCovered`: the same at the `dec` of an owned local, a cell or a
  tagged scalar, of a state whose owned locals are covered (`OwnedLocalsCovered`), with the values
  of the other owned locals and the frame as roots; it keeps `OwnedLocalsCovered` for the other
  owned locals too.
* `ShapeContext.restrictOwned`, `ShapeContext.restrictOwned_isSome`, `LocalsShaped.weaken`,
  `HeapInvariant.decrementOwned`: the ownership rule at a `dec`: the claims of the other owned
  locals survive it, with no premise on the claims.

So a value of an own-cell shape at an address the release leaves keeps its shape
(`restrictOwnCell`, then `SynchronousRelease.shapesKept`). All statements are for every heap,
every worklist, every release and every decrement.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open CertiLean.Runtime (Address Heap HeapObject State Value)

/-- `heap.restrict later`: the objects of `heap` at the addresses where `later` has an object, and
no object elsewhere. -/
def _root_.CertiLean.Runtime.Heap.restrict (heap later : Heap) : Heap :=
  fun address => if (later address).isSome then heap address else none

/-- A heap restricted to its own cells is itself. -/
theorem _root_.CertiLean.Runtime.Heap.restrict_self (heap : Heap) :
    heap.restrict heap = heap := by
  funext address
  cases found : heap address <;> simp [Heap.restrict, found]

/-- Writing an object at an address that `cells` does not have leaves the restriction to `cells`
unchanged. -/
theorem _root_.CertiLean.Runtime.Heap.restrict_insert_away {heap cells : Heap}
    {address : Address} (away : cells address = none) (object : HeapObject) :
    (heap.insert address object).restrict cells = heap.restrict cells := by
  funext candidate
  by_cases same : candidate = address
  · subst same
    simp [Heap.restrict, away]
  · simp [Heap.restrict, Heap.insert, same]

/-- Erasing an address that `cells` does not have leaves the restriction to `cells` unchanged. -/
theorem _root_.CertiLean.Runtime.Heap.restrict_erase_away {heap cells : Heap}
    {address : Address} (away : cells address = none) :
    (heap.erase address).restrict cells = heap.restrict cells := by
  funext candidate
  by_cases same : candidate = address
  · subst same
    simp [Heap.restrict, away]
  · simp [Heap.restrict, CertiLean.Runtime.Heap.erase_other _ _ _ same]

/-- A heap restricted to its own erasure at an address is that erasure. -/
theorem _root_.CertiLean.Runtime.Heap.restrict_erase (heap : Heap) (address : Address) :
    heap.restrict (heap.erase address) = heap.erase address := by
  funext candidate
  by_cases same : candidate = address
  · simp [Heap.restrict, CertiLean.Runtime.Heap.erase, same]
  · cases found : heap candidate <;>
      simp [Heap.restrict, CertiLean.Runtime.Heap.erase, same, found]

/-- `shape.ownCell`: the shape reads at most the value's own cell (`.live` and `.constructor`). -/
def ObjectShape.ownCell : ObjectShape → Bool
  | .live | .constructor _ => true
  | .tree _ _ | .fields _ | .treeAt _ _ | .typed _ _ => false

/-- A value of every shape at an address has an object there: every shape of a cell reads it. -/
theorem ObjectShape.Holds.heap_isSome {heap : Heap} {shape : ObjectShape} {address : Address}
    (holds : shape.Holds heap (.heap address)) : (heap address).isSome := by
  cases holds with
  | liveHeap _ _ lookup | constructorHeap _ _ _ lookup | fieldsHeap _ _ _ lookup => simp [lookup]
  | tree _ _ _ tree =>
      cases tree with
      | heap _ _ lookup => simp [lookup]
  | treeAt _ _ _ tree =>
      cases tree with
      | heap _ _ _ lookup => simp [lookup]
  | typed _ _ _ typed =>
      cases typed with
      | heap _ _ _ lookup => simp [lookup]

/-- A value of an own-cell shape keeps it in the heap restricted to every heap that has an object
at its address: the shape reads only the value's own cell. -/
theorem ObjectShape.Holds.restrictOwnCell {heap later : Heap} {shape : ObjectShape}
    {value : Value} (own : shape.ownCell = true) (holds : shape.Holds heap value)
    (live : ∀ address, value = .heap address → (later address).isSome) :
    shape.Holds (heap.restrict later) value := by
  cases holds with
  | liveTagged payload fits => exact .liveTagged payload fits
  | liveHeap address object lookup =>
      exact .liveHeap address object (by simp [Heap.restrict, live address rfl, lookup])
  | constructorTagged layouts payload fits => exact .constructorTagged layouts payload fits
  | constructorHeap layouts address object lookup layout member matched =>
      exact .constructorHeap layouts address object
        (by simp [Heap.restrict, live address rfl, lookup]) layout member matched
  | tree | fieldsTagged | fieldsHeap | treeAt | typed => simp [ObjectShape.ownCell] at own

/-- A tree value keeps its shape in the heap restricted to every heap `later` with an object at the
value's cell that keeps the cells of the object fields of the objects it keeps. -/
theorem TreeHolds.restrict {heap later : Heap} {layouts : List ConstructorLayout}
    {recursive : List Nat} {value : Value} (holds : TreeHolds heap layouts recursive value)
    (live : ∀ address, value = .heap address → (later address).isSome)
    (fieldsKept : ∀ ⦃parent object⦄, heap parent = some object → (later parent).isSome →
      ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃child⦄, Value.heap child ∈ objectFields → (heap child).isSome →
          (later child).isSome) :
    TreeHolds (heap.restrict later) layouts recursive value := by
  induction holds with
  | tagged payload fits => exact .tagged payload fits
  | heap address object found layout member matched fields next =>
      have cell := live address rfl
      exact .heap address object (by simp [Heap.restrict, cell, found]) layout member matched
        fun _ _ _ payload _ field position fieldAt => next payload position fieldAt
          fun child same => by
            subst same
            exact fieldsKept found cell payload (List.mem_of_getElem? fieldAt)
              (ObjectShape.Holds.tree layouts recursive _
                (fields payload position fieldAt)).heap_isSome

/-- A value of `TreeAtHolds` keeps it in the heap restricted to every heap `later` with an object
at the value's cell that keeps the cells of the object fields of the objects it keeps. -/
theorem TreeAtHolds.restrict {heap later : Heap} {entries : List (ConstructorLayout × List Nat)}
    {tag : Option Nat} {value : Value} (holds : TreeAtHolds heap entries tag value)
    (live : ∀ address, value = .heap address → (later address).isSome)
    (fieldsKept : ∀ ⦃parent object⦄, heap parent = some object → (later parent).isSome →
      ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃child⦄, Value.heap child ∈ objectFields → (heap child).isSome →
          (later child).isSome) :
    TreeAtHolds (heap.restrict later) entries tag value := by
  induction holds with
  | tagged tag payload fits => exact .tagged tag payload fits
  | heap tag address object found layout positions member matched known fields next =>
      have cell := live address rfl
      exact .heap tag address object (by simp [Heap.restrict, cell, found]) layout positions member
        matched known fun _ _ _ payload _ field position fieldAt => next payload position fieldAt
          fun child same => by
            subst same
            exact fieldsKept found cell payload (List.mem_of_getElem? fieldAt)
              (ObjectShape.Holds.treeAt entries none _
                (fields payload position fieldAt)).heap_isSome

/-- A value of `TypedHolds` keeps it in the heap restricted to every heap `later` with an object
at the value's cell that keeps the cells of the object fields of the objects it keeps. -/
theorem TypedHolds.restrict {heap later : Heap}
    {table : List (List (ConstructorLayout × List (Nat × Nat)))} {type : Nat} {value : Value}
    (holds : TypedHolds heap table type value)
    (live : ∀ address, value = .heap address → (later address).isSome)
    (fieldsKept : ∀ ⦃parent object⦄, heap parent = some object → (later parent).isSome →
      ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃child⦄, Value.heap child ∈ objectFields → (heap child).isSome →
          (later child).isSome) :
    TypedHolds (heap.restrict later) table type value := by
  induction holds with
  | tagged type payload fits => exact .tagged type payload fits
  | heap type address object found layout children member matched fields next =>
      have cell := live address rfl
      exact .heap type address object (by simp [Heap.restrict, cell, found]) layout children
        member matched fun _ _ _ payload _ child field position fieldAt =>
          next payload position fieldAt fun address same => by
            subst same
            exact fieldsKept found cell payload (List.mem_of_getElem? fieldAt)
              (ObjectShape.Holds.typed table child _
                (fields payload position fieldAt)).heap_isSome

/-- **Every shape in a restricted heap.** A value of every shape keeps it in the heap restricted to
every heap `later` with an object at the value's cell that keeps, beside each object of `heap` at a
cell it has, the cells of that object's fields that `heap` has: a shape reads the value's cell
and, for `.fields`, `.tree`, `.treeAt` and `.typed`, cells reached from it through object fields. -/
theorem ObjectShape.Holds.restrict {heap later : Heap} {shape : ObjectShape} {value : Value}
    (holds : shape.Holds heap value)
    (live : ∀ address, value = .heap address → (later address).isSome)
    (fieldsKept : ∀ ⦃parent object⦄, heap parent = some object → (later parent).isSome →
      ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃child⦄, Value.heap child ∈ objectFields → (heap child).isSome →
          (later child).isSome) :
    shape.Holds (heap.restrict later) value := by
  by_cases own : shape.ownCell = true
  · exact holds.restrictOwnCell own live
  · cases holds with
    | tree layouts recursive _ tree =>
        exact .tree layouts recursive _ (tree.restrict live fieldsKept)
    | treeAt entries tag _ tree => exact .treeAt entries tag _ (tree.restrict live fieldsKept)
    | typed table type _ typed => exact .typed table type _ (typed.restrict live fieldsKept)
    | fieldsTagged positions payload fits => exact .fieldsTagged positions payload fits
    | fieldsHeap positions address object found fieldShapes =>
        have cell := live address rfl
        exact .fieldsHeap positions address object (by simp [Heap.restrict, cell, found])
          fun _ _ _ payload _ _ field position fieldAt =>
            (fieldShapes payload position fieldAt).restrictOwnCell rfl fun child same => by
              subst same
              exact fieldsKept found cell payload (List.mem_of_getElem? fieldAt)
                (fieldShapes payload position fieldAt).heap_isSome
    | liveTagged | liveHeap | constructorTagged | constructorHeap =>
        simp [ObjectShape.ownCell] at own

/-- A release frees cells and never adds one: an address without an object before has none
after. -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.absent {worklist worklist' : List Value}
    {state later : State}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    {address : Address} (absent : state.heap address = none) : later.heap address = none := by
  cases found : later.heap address with
  | none => rfl
  | some object =>
      obtain ⟨before, lookup, _⟩ := release.payloads found
      rw [absent] at lookup
      cases lookup

/-- One release step keeps the shapes of the heap restricted to `cells`, for every heap `cells`
without an object where the step leaves none: a tagged or uncounted step keeps the state, a
non-final step replaces only the count of an object, and a final step erases a cell that `cells`
does not have. -/
theorem _root_.CertiLean.Runtime.SynchronousReleaseStep.shapesKept
    {worklist worklist' : List Value} {state middle : State} {cells : Heap}
    (step : CertiLean.Runtime.SynchronousReleaseStep worklist state worklist' middle)
    (absent : ∀ address, middle.heap address = none → cells address = none) :
    ShapesKept (state.heap.restrict cells) (middle.heap.restrict cells) := by
  cases step with
  | tagged | uncounted => exact ShapesKept.refl _
  | @nonfinal object references address _ _ hlookup _ =>
      by_cases live : (cells address).isSome
      · have restricted :
            (state.replaceObject address (object.withReferences references)).heap.restrict cells =
              (state.heap.restrict cells).insert address (object.withReferences references) := by
          funext candidate
          by_cases same : candidate = address
          · subst same
            simp [Heap.restrict, CertiLean.Runtime.State.replaceObject, Heap.insert, live]
          · simp [Heap.restrict, CertiLean.Runtime.State.replaceObject, Heap.insert, same]
        rw [restricted]
        exact ShapesKept.insert_replace (object := object) (by simp [Heap.restrict, live, hlookup])
          (fun _ matched => matched.transfer rfl
            fun objectFields usizeFields scalarBytes found =>
              ⟨objectFields, usizeFields, scalarBytes, found, rfl, rfl, rfl⟩)
          fun _ usizeFields scalarBytes found => ⟨usizeFields, scalarBytes, found⟩
      · have restricted :
            (state.replaceObject address (object.withReferences references)).heap.restrict cells =
              state.heap.restrict cells :=
          Heap.restrict_insert_away (by simpa using live) _
        rw [restricted]
        exact ShapesKept.refl _
  | @final _ _ address _ _ _ _ _ =>
      have restricted : (state.eraseObject address).heap.restrict cells =
          state.heap.restrict cells :=
        Heap.restrict_erase_away (absent address (by simp [CertiLean.Runtime.State.eraseObject]))
      rw [restricted]
      exact ShapesKept.refl _

/-- Every release keeps the shapes of the heap restricted to `cells`, for every heap `cells` without
an object where the release leaves none. -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.shapesKeptOn
    {worklist worklist' : List Value} {state later : State} {cells : Heap}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    (absent : ∀ address, later.heap address = none → cells address = none) :
    ShapesKept (state.heap.restrict cells) (later.heap.restrict cells) := by
  induction release with
  | refl => exact ShapesKept.refl _
  | tail step rest kept =>
      exact (step.shapesKept fun address gone => absent address (rest.absent gone)).trans
        (kept absent)

/-- Every release keeps the shapes of the earlier heap restricted to the cells it leaves: a value
whose shape holds in `state.heap.restrict later.heap` has it in `later.heap`, whatever cells the
release frees. -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.shapesKept {worklist worklist' : List Value}
    {state later : State}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later) :
    ShapesKept (state.heap.restrict later.heap) later.heap := by
  have kept := release.shapesKeptOn (cells := later.heap) fun _ gone => gone
  rwa [Heap.restrict_self] at kept

/-- Releasing the object fields of the constructor at `address` (`lean_dec` of a known exclusive
constructor, before the object is freed) never adds a cell. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseFields.absent {address : Address}
    {start count : Nat} {state later : State}
    (fields : CertiLean.Runtime.ConstructorReleaseFields address start count state later)
    {candidate : Address} (absent : state.heap candidate = none) :
    later.heap candidate = none := by
  induction fields with
  | zero => exact absent
  | succ field _ kept =>
      apply kept
      cases field with
      | intro _ _ _ release lookup _ _ =>
          have gone := release.absent absent
          by_cases same : candidate = address
          · subst same
            rw [lookup] at gone
            cases gone
          · simpa [CertiLean.Runtime.State.replaceObject, Heap.insert, same] using gone

/-- Releasing the object fields of the constructor at `address` keeps the shapes of the heap
restricted to every heap `cells` without an object at `address` or where the fields' release
leaves none: each field is a release, and the field write is at `address`. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseFields.shapesKeptOn {address : Address}
    {start count : Nat} {state later : State} {cells : Heap}
    (fields : CertiLean.Runtime.ConstructorReleaseFields address start count state later)
    (freed : cells address = none)
    (absent : ∀ candidate, later.heap candidate = none → cells candidate = none) :
    ShapesKept (state.heap.restrict cells) (later.heap.restrict cells) := by
  induction fields with
  | zero => exact ShapesKept.refl _
  | succ field rest kept =>
      refine ShapesKept.trans ?_ (kept absent)
      cases field with
      | intro _ _ _ release _ _ _ =>
          simp only [CertiLean.Runtime.State.replaceObject]
          rw [Heap.restrict_insert_away freed]
          exact release.shapesKeptOn fun candidate gone => by
            by_cases same : candidate = address
            · subst same
              exact freed
            · exact absent candidate (rest.absent
                (by simpa [CertiLean.Runtime.State.replaceObject, Heap.insert, same] using gone))

/-- Every non-persistent decrement (`lean_dec`, `lean_dec_ref`, and the decrements of a known
layout) keeps the shapes of the earlier heap restricted to the cells it leaves: on a tagged value
it changes nothing, on a heap value it is a release (`SynchronousRelease.shapesKept`) or, for a
known exclusive constructor, the release of its fields and the erasure of its cell. -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.shapesKept {value : Value} {count : Nat}
    {check : Bool} {knownObjects : Option Nat} {state later : State}
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value count check false knownObjects state later) :
    ShapesKept (state.heap.restrict later.heap) later.heap := by
  cases decrement with
  | taggedChecked => exact (Heap.restrict_self _).symm ▸ ShapesKept.refl _
  | genericHeap _ release | knownShared _ _ _ release => exact release.shapesKept
  | knownExclusive _ _ _ _ _ fields =>
      refine (fields.shapesKeptOn (by simp [CertiLean.Runtime.State.eraseObject])
        fun candidate gone => ?_).trans ?_
      · simp [CertiLean.Runtime.State.eraseObject, Heap.erase, gone]
      · simp only [CertiLean.Runtime.State.eraseObject]
        rw [Heap.restrict_erase]
        exact ShapesKept.refl _

/-- A release from a covering state whose objects lie below `next` keeps the constructor shape of
every root: it frees no object a root points to (`SynchronousRelease.heap_isSome_of_covers`), and
the shape reads only that object. -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.constructorKept
    {roots worklist worklist' : List Value} {state later : State} {address : Address}
    {layouts : List ConstructorLayout}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    (below : state.HeapBelowNext) (covers : state.Covers roots worklist)
    (root : Value.heap address ∈ roots)
    (holds : (ObjectShape.constructor layouts).Holds state.heap (.heap address)) :
    (ObjectShape.constructor layouts).Holds later.heap (.heap address) :=
  release.shapesKept (holds.restrictOwnCell rfl fun _ same => by
    cases same
    exact release.heap_isSome_of_covers below covers root holds.heap_isSome)

/-- A release from a balanced state below its frontier frees no owned child of an object it
leaves: when `parent` has an object after the release, every cell among the synchronous children
of its object before it that had an object has one after it. A release step keeps the payload of
every object it leaves and frees only a cell of final count at the head of the worklist, which
nothing else references (`SynchronousReleaseStep.final_has_no_other_owners`), while the edge of
the parent is such a reference (`heapOwnedCount_pos_of_mem`). -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.heap_isSome_of_child_ownershipBalanced
    {roots worklist worklist' : List Value} {state later : State} {parent child : Address}
    {object : HeapObject} {children : List Value}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    (below : state.HeapBelowNext) (balanced : state.OwnershipBalanced roots worklist)
    (lookup : state.heap parent = some object)
    (owned : object.payload.synchronousChildren? = some children)
    (member : Value.heap child ∈ children) (kept : (later.heap parent).isSome)
    (live : (state.heap child).isSome) : (later.heap child).isSome := by
  induction release generalizing object with
  | refl => exact live
  | tail step rest next =>
      have below' := step.preserves_heapBelowNext below
      have balanced' :=
        step.preserves_ownershipBalanced_of_heapBelowNext _ _ _ _ _ below balanced
      cases step with
      | tagged | uncounted => exact next below' balanced' lookup owned kept live
      | @nonfinal found references address _ _ foundLookup _ =>
          have fresh : ∀ {target : State} {value : HeapObject}, (target.heap child).isSome →
              ((target.replaceObject address value).heap child).isSome := by
            intro target value present
            simp only [CertiLean.Runtime.State.replaceObject, Heap.insert]
            split
            · rfl
            · exact present
          by_cases same : parent = address
          · subst same
            cases lookup.symm.trans foundLookup
            exact next (object := object.withReferences references) below' balanced'
              (by simp [CertiLean.Runtime.State.replaceObject, Heap.insert]) owned kept
              (fresh live)
          · exact next below' balanced'
              (by simp [CertiLean.Runtime.State.replaceObject, Heap.insert, same, lookup]) owned
              kept (fresh live)
      | @final _ _ address _ _ foundLookup final _ =>
          have other : parent ≠ address := by
            intro same
            have gone := rest.absent (address := parent) (by
              rw [same]
              simp [CertiLean.Runtime.State.eraseObject])
            simp [gone] at kept
          have childOther : child ≠ address := by
            intro same
            rw [same] at member
            have unowned := (CertiLean.Runtime.SynchronousReleaseStep.final_has_no_other_owners
              _ _ _ _ _ balanced foundLookup final).2.1
            have edge := CertiLean.Source.Ownership.Invariant.heapOwnedCount_pos_of_mem below
              lookup owned member
            omega
          exact next below' balanced'
            (by simpa [CertiLean.Runtime.State.eraseObject, Heap.erase_other _ _ _ other] using
              lookup) owned kept
            (by simpa [CertiLean.Runtime.State.eraseObject, Heap.erase_other _ _ _ childOther]
              using live)

/-- A release from a covering state below its frontier frees no owned child of an object it
leaves (`SynchronousRelease.heap_isSome_of_child_ownershipBalanced` with the surplus references as
roots). -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.heap_isSome_of_child
    {roots worklist worklist' : List Value} {state later : State} {parent child : Address}
    {object : HeapObject} {children : List Value}
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    (below : state.HeapBelowNext) (covers : state.Covers roots worklist)
    (lookup : state.heap parent = some object)
    (owned : object.payload.synchronousChildren? = some children)
    (member : Value.heap child ∈ children) (kept : (later.heap parent).isSome)
    (live : (state.heap child).isSome) : (later.heap child).isSome :=
  release.heap_isSome_of_child_ownershipBalanced below (covers.ownershipBalanced_surplus below)
    lookup owned member kept live

/-- The release of one object field of a constructor of count 1 that `roots` own once, from a
balanced state below its frontier, frees no owned child of another object it leaves: the field's
release runs as on the state where the slot is already cleared
(`SynchronousRelease.clearConstructorField_of_heapBelowNext_withRoots`), which is balanced
(`State.OwnershipBalanced.transferConstructorField`). -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseField.heap_isSome_of_child
    {address index : Nat} {state later : State} {roots : List Value}
    {object parentObject : HeapObject} {children : List Value} {parent child : Address}
    (field : CertiLean.Runtime.ConstructorReleaseField address index state later)
    (below : state.HeapBelowNext) (balanced : state.OwnershipBalanced roots [])
    (owned : CertiLean.Runtime.ownedAddressCount address roots = 1)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) (other : parent ≠ address)
    (parentLookup : state.heap parent = some parentObject)
    (parentOwned : parentObject.payload.synchronousChildren? = some children)
    (member : Value.heap child ∈ children) (kept : (later.heap parent).isSome)
    (live : (state.heap child).isSome) : (later.heap child).isSome := by
  cases field with
  | @intro found objectFields _ fieldChild _ released _ releasedObject _ _ _ usizeFields
      scalarBytes foundLookup payload fieldAt release releasedLookup _ _ =>
      have same : object = found := Option.some.inj (lookup.symm.trans foundLookup)
      subst same
      have transferred :=
        balanced.transferConstructorField state roots address object objectFields usizeFields
          scalarBytes index fieldChild lookup payload fieldAt (below address object lookup)
      obtain ⟨cleared, keptCell⟩ :=
        release.clearConstructorField_of_heapBelowNext_withRoots roots address object objectFields
          usizeFields scalarBytes index below lookup payload single transferred owned
      have sameReleased : releasedObject = object :=
        Option.some.inj (releasedLookup.symm.trans keptCell)
      subst sameReleased
      refine cleared.heap_isSome_of_child_ownershipBalanced
        (CertiLean.Runtime.State.replaceObject_heapBelowNext state address releasedObject _ below
          lookup)
        transferred ?_ parentOwned member kept ?_
      · simpa [CertiLean.Runtime.State.replaceObject, Heap.insert, other] using parentLookup
      · simp only [CertiLean.Runtime.State.replaceObject, Heap.insert]
        split
        · rfl
        · exact live

/-- The release of a prefix of the object fields of a constructor of count 1 that `roots` own
once, from a balanced state below its frontier, frees no owned child of another object it
leaves. -/
theorem _root_.CertiLean.Runtime.ConstructorReleaseFields.heap_isSome_of_child
    {address start count : Nat} {state later : State} {roots : List Value}
    {object parentObject : HeapObject} {children : List Value} {parent child : Address}
    (fields : CertiLean.Runtime.ConstructorReleaseFields address start count state later)
    (below : state.HeapBelowNext) (balanced : state.OwnershipBalanced roots [])
    (owned : CertiLean.Runtime.ownedAddressCount address roots = 1)
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1) (other : parent ≠ address)
    (parentLookup : state.heap parent = some parentObject)
    (parentOwned : parentObject.payload.synchronousChildren? = some children)
    (member : Value.heap child ∈ children) (kept : (later.heap parent).isSome)
    (live : (state.heap child).isSome) : (later.heap child).isSome := by
  induction fields generalizing object parentObject with
  | zero => exact live
  | @succ _ _ middle _ _ field rest next =>
      obtain ⟨middleBalanced, _, middleLookup, middleSingle⟩ :=
        field.preserves_ownershipBalanced_of_heapBelowNext_withRoots roots object below balanced
          owned lookup single
      have present : (middle.heap parent).isSome := by
        cases gone : middle.heap parent with
        | none => simp [rest.absent gone] at kept
        | some _ => rfl
      obtain ⟨found, foundLookup, foundPayload⟩ : ∃ found, middle.heap parent = some found ∧
          found.payload = parentObject.payload := by
        cases field with
        | intro _ _ _ release _ _ _ =>
            simp only [CertiLean.Runtime.State.replaceObject, Heap.insert, other,
              ite_false] at present ⊢
            obtain ⟨found, foundLookup⟩ := Option.isSome_iff_exists.mp present
            obtain ⟨before, beforeLookup, beforePayload⟩ := release.payloads foundLookup
            rw [parentLookup] at beforeLookup
            cases beforeLookup
            exact ⟨found, foundLookup, beforePayload.symm⟩
      exact next (field.preserves_heapBelowNext below) middleBalanced middleLookup middleSingle
        foundLookup (foundPayload ▸ parentOwned) kept
        (field.heap_isSome_of_child below balanced owned lookup single other parentLookup
          parentOwned member present live)

/-- **No owned child of a cell a decrement leaves is freed.** Every non-persistent decrement of
`.heap address` (`lean_dec`, `lean_dec_ref`, and the decrements of a known layout, shared or
exclusive), from a state below its frontier that covers `roots` and `[.heap address]`, frees no
cell among the synchronous children of an object it leaves: a generic or known shared decrement
is a release (`SynchronousRelease.heap_isSome_of_child`); a known exclusive one releases the
fields of its cell, which no object owns (`State.Covers.exclusiveBalanced`), then erases the
cell. -/
theorem _root_.CertiLean.Runtime.ReferenceDecrement.heap_isSome_of_child {roots : List Value}
    {state later : State} {address parent child : Address} {check : Bool}
    {knownObjects : Option Nat} {object : HeapObject} {children : List Value}
    (decrement :
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 check false knownObjects state
        later)
    (below : state.HeapBelowNext) (covers : state.Covers roots [.heap address])
    (lookup : state.heap parent = some object)
    (owned : object.payload.synchronousChildren? = some children)
    (member : Value.heap child ∈ children) (kept : (later.heap parent).isSome)
    (live : (state.heap child).isSome) : (later.heap child).isSome := by
  cases decrement with
  | genericHeap _ release | knownShared _ _ _ release =>
      exact release.heap_isSome_of_child below covers lookup owned member kept live
  | @knownExclusive _ _ _ _ _ released _ _ _ _ _ cellLookup _ single _ fields =>
      obtain ⟨balanced, cellOwned, _⟩ := covers.exclusiveBalanced below cellLookup single
      have other : parent ≠ address := by
        intro same
        rw [same] at kept
        simp [CertiLean.Runtime.State.eraseObject] at kept
      have childOther : child ≠ address := by
        intro same
        rw [same] at member
        have edge := CertiLean.Source.Ownership.Invariant.heapOwnedCount_pos_of_mem below lookup
          owned member
        have count := covers address _ 1 cellLookup (by rw [single]; rfl)
        simp only [CertiLean.Runtime.ownedAddressCount_cons,
          CertiLean.Runtime.ownedAddressCount_nil,
          CertiLean.Runtime.Value.ownedAddressCount_heap_self] at count
        omega
      have keptReleased : (released.heap parent).isSome := by
        simpa [CertiLean.Runtime.State.eraseObject, Heap.erase_other _ _ _ other] using kept
      simp only [CertiLean.Runtime.State.eraseObject]
      rw [Heap.erase_other _ _ _ childOther]
      exact fields.heap_isSome_of_child below balanced cellOwned cellLookup single other lookup
        owned member keptReleased live

/-- Locals whose claimed shapes are own-cell shapes stay shaped in the heap restricted to every
heap with an object at each address they hold. -/
theorem LocalsShaped.restrictOwnCell {shapes : ShapeContext} {heap later : Heap}
    {state : State} (locals : LocalsShaped shapes heap state)
    (own : ∀ localId shape, shapes localId = some shape → shape.ownCell = true)
    (live : ∀ localId address, state.read localId = some (.heap address) →
      (shapes localId).isSome → (later address).isSome) :
    LocalsShaped shapes (heap.restrict later) state := by
  intro localId value read required claimed
  exact (locals read _ claimed).restrictOwnCell (own localId required claimed) fun address same =>
    live localId address (same ▸ read) (by simp [claimed])

/-- Locals stay shaped, whatever their claimed shapes, in the heap restricted to every heap with an
object at each cell a shaped local holds that keeps the cells of the object fields of the objects
it keeps (`ObjectShape.Holds.restrict`). -/
theorem LocalsShaped.restrict {shapes : ShapeContext} {heap later : Heap} {state : State}
    (locals : LocalsShaped shapes heap state)
    (live : ∀ localId address, state.read localId = some (.heap address) →
      (shapes localId).isSome → (later address).isSome)
    (fieldsKept : ∀ ⦃parent object⦄, heap parent = some object → (later parent).isSome →
      ∀ ⦃objectFields usizeFields scalarBytes⦄,
        object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ ⦃child⦄, Value.heap child ∈ objectFields → (heap child).isSome →
          (later child).isSome) :
    LocalsShaped shapes (heap.restrict later) state := by
  intro localId value read required claimed
  exact (locals read _ claimed).restrict (fun address same =>
    live localId address (same ▸ read) (by simp [claimed])) fieldsKept

/-- **The heap invariant through a decrement.** Every non-persistent decrement (`lean_dec`,
`lean_dec_ref`, the decrements of a known layout; final ones included) keeps the invariant under
`shapes` when every local holds a value of its claimed shape in the heap restricted to the cells
the decrement leaves (`LocalsShaped.restrict`; for own-cell shapes
`LocalsShaped.restrictOwnCell`). -/
theorem HeapInvariant.decrement {shapes : ShapeContext} {state later : State} {value : Value}
    {count : Nat} {check : Bool} {knownObjects : Option Nat}
    (invariant : HeapInvariant shapes state)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value count check false knownObjects state later)
    (kept : LocalsShaped shapes (state.heap.restrict later.heap) state) :
    HeapInvariant shapes later :=
  ⟨decrement.preserves_heapBelowNext invariant.heapBelowNext, fun localId _ read =>
    (kept ((decrement.preserves_read localId).symm.trans read)).kept decrement.shapesKept⟩

/-- **The heap invariant through a covered release.** A release from a state that covers `roots`
and its worklist keeps the invariant under `shapes`, whatever the claimed shapes, when every
shaped local that holds a cell holds a root: the release frees no root
(`SynchronousRelease.heap_isSome_of_covers`) and no owned child of a cell it leaves
(`SynchronousRelease.heap_isSome_of_child`). -/
theorem HeapInvariant.releaseCovered {shapes : ShapeContext} {roots worklist worklist' : List Value}
    {state later : State} (invariant : HeapInvariant shapes state)
    (release : CertiLean.Runtime.SynchronousRelease worklist state worklist' later)
    (covers : state.Covers roots worklist)
    (rooted : ∀ localId address, state.read localId = some (.heap address) →
      (shapes localId).isSome → Value.heap address ∈ roots) :
    HeapInvariant shapes later := by
  refine ⟨release.preserves_heapBelowNext invariant.heapBelowNext, fun localId _ read => ?_⟩
  refine (invariant.localsShaped.restrict (later := later.heap)
    (fun held address found claimed => ?_)
    (fun _ _ found kept _ _ _ payload _ member live =>
      release.heap_isSome_of_child invariant.heapBelowNext covers found (by rw [payload]; rfl)
        member kept live)
    ((release.preserves_read localId).symm.trans read)).kept release.shapesKept
  refine release.heap_isSome_of_covers invariant.heapBelowNext covers
    (rooted held address found claimed) ?_
  obtain ⟨_, some⟩ := Option.isSome_iff_exists.mp claimed
  exact (invariant.localsShaped found _ some).heap_isSome

/-- `shapes.drop dropped`: the shape witness `shapes` without a claimed shape for the local
`dropped` (a local that is dead after its last decrement). -/
def ShapeContext.drop (shapes : ShapeContext) (dropped : Lean.FVarId) : ShapeContext :=
  fun localId => if localId.name = dropped.name then none else shapes localId

/-- A local with a claimed shape under `shapes.drop dropped` is not `dropped`, and its claim is
that of `shapes`. -/
theorem ShapeContext.drop_isSome {shapes : ShapeContext} {dropped localId : Lean.FVarId}
    (claimed : (shapes.drop dropped localId).isSome) :
    localId.name ≠ dropped.name ∧ shapes.drop dropped localId = shapes localId := by
  unfold ShapeContext.drop at claimed ⊢
  by_cases same : localId.name = dropped.name
  · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at claimed
    simp at claimed
  · exact ⟨same, ite_eq_right_of_eq_false _ _ (eq_false same)⟩

/-- `shapes.restrictOwned owned`: the claims of `shapes` at the locals named in `owned`, and no
other claim. -/
def ShapeContext.restrictOwned (shapes : ShapeContext) (owned : List Lean.FVarId) :
    ShapeContext :=
  fun localId => if localId.name ∈ owned.map Lean.FVarId.name then shapes localId else none

/-- A local with a claimed shape under `shapes.restrictOwned owned` is in `owned`, and its claim
is that of `shapes`. -/
theorem ShapeContext.restrictOwned_isSome {shapes : ShapeContext} {owned : List Lean.FVarId}
    {localId : Lean.FVarId} (claimed : (shapes.restrictOwned owned localId).isSome) :
    localId ∈ owned ∧ shapes.restrictOwned owned localId = shapes localId := by
  unfold ShapeContext.restrictOwned at claimed ⊢
  by_cases named : localId.name ∈ owned.map Lean.FVarId.name
  · refine ⟨?_, ite_eq_left_of_eq_true _ _ (eq_true named)⟩
    obtain ⟨other, member, same⟩ := List.mem_map.mp named
    cases other
    cases localId
    cases same
    exact member
  · rw [ite_eq_right_of_eq_false _ _ (eq_false named)] at claimed
    simp at claimed

/-- Fewer claimed shapes keep the locals shaped: every claim of `fewer` is one of `shapes`. -/
theorem LocalsShaped.weaken {shapes fewer : ShapeContext} {heap : Heap} {state : State}
    (locals : LocalsShaped shapes heap state)
    (claims : ∀ localId required, fewer localId = some required → shapes localId = some required) :
    LocalsShaped fewer heap state :=
  fun _ _ read required claimed => locals read required (claims _ _ claimed)

/-- Dropping the claimed shape of a local keeps the locals shaped. -/
theorem LocalsShaped.drop {shapes : ShapeContext} {heap : Heap} {state : State}
    (locals : LocalsShaped shapes heap state) (dropped : Lean.FVarId) :
    LocalsShaped (shapes.drop dropped) heap state :=
  locals.weaken fun _ required claimed =>
    (ShapeContext.drop_isSome (Option.isSome_iff_exists.mpr ⟨required, claimed⟩)).2.symm.trans
      claimed

/-- **The heap invariant through the decrement of a dead local.** Every non-persistent decrement
(`lean_dec`, `lean_dec_ref`, the decrements of a known layout, shared or exclusive; final or not)
of the cell `.heap address`, from a state that covers `roots` and `[.heap address]`, keeps the
invariant under `shapes.drop x` for every local `x`, whatever the claimed shapes, when every
shaped local other than `x` that holds a cell holds a root: the decrement frees no root
(`ReferenceDecrement.coversRoots`) and no owned child of a cell it leaves
(`ReferenceDecrement.heap_isSome_of_child`), so every cell a shape reads survives. -/
theorem HeapInvariant.decrementCovered {shapes : ShapeContext} {roots : List Value}
    {state later : State} {x : Lean.FVarId} {address : Address} {check : Bool}
    {knownObjects : Option Nat}
    (invariant : HeapInvariant shapes state)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement (.heap address) 1 check false knownObjects state
        later)
    (covers : state.Covers roots [.heap address])
    (rooted : ∀ localId held, localId.name ≠ x.name → state.read localId = some (.heap held) →
      (shapes localId).isSome → Value.heap held ∈ roots) :
    HeapInvariant (shapes.drop x) later := by
  refine HeapInvariant.decrement ⟨invariant.heapBelowNext, invariant.localsShaped.drop x⟩
    decrement ((invariant.localsShaped.drop x).restrict (fun localId held read claimed => ?_)
      fun _ _ found kept _ _ _ payload _ member live =>
        decrement.heap_isSome_of_child invariant.heapBelowNext covers found
          (by rw [payload]; rfl) member kept live)
  obtain ⟨other, same⟩ := ShapeContext.drop_isSome claimed
  have claimed' : (shapes localId).isSome := by rw [← same]; exact claimed
  obtain ⟨_, some⟩ := Option.isSome_iff_exists.mp claimed'
  exact (decrement.coversRoots invariant.heapBelowNext covers).2 held
    (rooted localId held other read claimed') (invariant.localsShaped read _ some).heap_isSome

/-- **The shape witness and the owned locals through the `dec` of an owned local.** Every
non-persistent decrement of the value that the first owned local `objectId` holds (the checked
`dec` of a tagged scalar, `lean_dec`, `lean_dec_ref`, the decrements of a known layout; final or
not), from a state with the heap invariant under `shapes` and its owned locals covered by their
counts (`OwnedLocalsCovered`), keeps the other owned locals covered and the invariant under
`shapes.drop objectId`, whatever the claimed shapes, when every other shaped local that holds a
cell holds the value of an owned local or of the frame: those values are the roots of the
covering (`Entry.covers_cons`, `HeapInvariant.decrementCovered`, `OwnedLocalsCovered.decrement`);
the decrement of a tagged scalar keeps the state. -/
theorem HeapInvariant.decrementOwnedCovered {shapes : ShapeContext} {frame : List Value}
    {objectId : Lean.FVarId} {kept : List Lean.FVarId} {state later : State}
    {value : Value} {check : Bool} {knownObjects : Option Nat}
    (invariant : HeapInvariant shapes state)
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame (objectId :: kept) state)
    (read : state.read objectId = some value)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects state later)
    (rooted : ∀ localId held, localId.name ≠ objectId.name →
      state.read localId = some (.heap held) → (shapes localId).isSome →
        Value.heap held ∈ kept.filterMap state.read ++ frame) :
    HeapInvariant (shapes.drop objectId) later ∧
      CertiLean.Runtime.OwnedLocalsCovered frame kept later := by
  refine ⟨?_, ready.decrement read decrement⟩
  cases value with
  | heap =>
      have entry : Source.Ownership.Invariant.Entry _ state state := ready
      rw [List.filterMap_cons_some read, List.cons_append] at entry
      exact invariant.decrementCovered decrement entry.covers_cons rooted
  | _ => cases decrement <;> exact ⟨invariant.heapBelowNext, invariant.localsShaped.drop _⟩

/-- **The ownership rule at a `dec`.** Every non-persistent decrement of the value that the first
owned local `objectId` holds, from a state with the heap invariant under `shapes` and its owned
locals covered by their counts, keeps the claims of the other owned locals `kept`: the invariant
holds under `(shapes.restrictOwned kept).drop objectId` and `kept` stays covered, with no premise
on the claims (`HeapInvariant.decrementOwnedCovered` at `shapes.restrictOwned kept`, whose shaped
locals hold values of `kept`). -/
theorem HeapInvariant.decrementOwned {shapes : ShapeContext} {frame : List Value}
    {objectId : Lean.FVarId} {kept : List Lean.FVarId} {state later : State}
    {value : Value} {check : Bool} {knownObjects : Option Nat}
    (invariant : HeapInvariant shapes state)
    (ready : CertiLean.Runtime.OwnedLocalsCovered frame (objectId :: kept) state)
    (read : state.read objectId = some value)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value 1 check false knownObjects state later) :
    HeapInvariant ((shapes.restrictOwned kept).drop objectId) later ∧
      CertiLean.Runtime.OwnedLocalsCovered frame kept later :=
  HeapInvariant.decrementOwnedCovered
    ⟨invariant.heapBelowNext, invariant.localsShaped.weaken fun _ required claimed =>
      (ShapeContext.restrictOwned_isSome
        (Option.isSome_iff_exists.mpr ⟨required, claimed⟩)).2.symm.trans claimed⟩
    ready read decrement fun localId _ _ heldRead claimed =>
      List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨localId, (ShapeContext.restrictOwned_isSome claimed).1, heldRead⟩)

end CertiLean.Simulation.Concrete.Heap
