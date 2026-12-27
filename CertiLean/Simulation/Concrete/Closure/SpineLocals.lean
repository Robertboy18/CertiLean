/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.SpineApply

/-!
# Spine values of the locals of a closure body

A loop over a recursive value cases on its parameter, reads a recursive field of it and calls
itself on that field in tail position. At the restart the new parameter must hold a constructor
value again, so the fact of such a body carries, for a list of locals each with a list of
positions, that each of these locals holds a spine value at its positions (`SpineConstructors`).
This module states that fact and its steps.

* `LocalsSpines spines source`: for every pair `(x, indices)` of `spines`, the value of `x` in
  `source` is a spine value at `indices`.
* `LocalsSpines.objectTag`: the value of a local of `spines` is a constructor value, as the
  discriminant of an object `cases` must be.
* `LocalsSpines.mono`: fewer locals.
* `LocalsSpines.write`, `LocalsSpines.write_spine`, `LocalsSpines.projection`: the write of a local
  outside the list keeps the fact, and the write of a spine value, such as the object field that a
  projection reads at a position of a local of the list, adds the written local to it.
* `LocalsSpines.write_of_spines`: the same for a list fixed for a whole body, which may name locals
  that the body writes later: the write of a value that is a spine value at every list of positions
  of the written local in the list.
* `LocalsSpines.increment`, `LocalsSpines.release`: increments keep the fact, and so does the release
  of an owned local when the locals of the list are the other owned locals.

All results hold for every state, every list of locals and every list of positions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean

/-- `LocalsSpines spines source`: for every pair `(x, indices)` of `spines`, every value of `x` in
`source` is a spine value at `indices` (`SpineConstructors`). It reads the locals and the heap
only. -/
def LocalsSpines (spines : List (FVarId × List Nat)) (source : CertiLean.Runtime.State) : Prop :=
  ∀ x indices, (x, indices) ∈ spines → ∀ value, source.read x = some value →
    SpineConstructors indices source value

/-- No local, no value: `LocalsSpines []` holds at every state. -/
theorem LocalsSpines.nil {source : CertiLean.Runtime.State} : LocalsSpines [] source :=
  fun _ _ member => nomatch member

/-- `LocalsSpines` holds for every sublist of locals. -/
theorem LocalsSpines.mono {spines spines' : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} (sub : spines' ⊆ spines)
    (holds : LocalsSpines spines source) : LocalsSpines spines' source :=
  fun x indices member => holds x indices (sub member)

/-- The value of a local of `spines` is a constructor value (`ObjectTagDiscriminant`). -/
theorem LocalsSpines.objectTag {spines : List (FVarId × List Nat)}
    {source : CertiLean.Runtime.State} {x : FVarId} {indices : List Nat}
    {value : CertiLean.Runtime.Value} (holds : LocalsSpines spines source)
    (member : (x, indices) ∈ spines) (read : source.read x = some value) :
    ObjectTagDiscriminant source value :=
  (holds x indices member value read).objectTag

/-- The write of a local whose name is none of those of `spines` keeps `LocalsSpines spines`. -/
theorem LocalsSpines.write {spines : List (FVarId × List Nat)}
    {state : CertiLean.Runtime.State} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (outside : ∀ x indices, (x, indices) ∈ spines → x.name ≠ fvarId.name)
    (holds : LocalsSpines spines state) : LocalsSpines spines (state.write fvarId value) := by
  intro x indices member written read
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (outside x indices member)] at read
  exact (holds x indices member written read).of_heap_eq (by rfl)

/-- The write of a spine value at `indices` to a local whose name is none of those of `spines`
gives `LocalsSpines` of the written local with `indices`, followed by `spines`. -/
theorem LocalsSpines.write_spine {spines : List (FVarId × List Nat)} {indices : List Nat}
    {state : CertiLean.Runtime.State} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (outside : ∀ x indices', (x, indices') ∈ spines → x.name ≠ fvarId.name)
    (holds : LocalsSpines spines state) (spine : SpineConstructors indices state value) :
    LocalsSpines ((fvarId, indices) :: spines) (state.write fvarId value) := by
  intro x indices' member written read
  rw [CertiLean.Runtime.State.read_write] at read
  rcases List.mem_cons.mp member with same | inSpines
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [ite_eq_left rfl] at read
    cases read
    exact spine.of_heap_eq (by rfl)
  · rw [ite_eq_right (outside x indices' inSpines)] at read
    exact (holds x indices' inSpines written read).of_heap_eq (by rfl)

/-- **The projection of a recursive field.** The write of the object field that a projection
reads, at a position among `indices`, from the value of a local `objectId` with `indices` in
`spines`, to a local whose name is none of those of `spines`, gives `LocalsSpines` of the written
local with `indices`, followed by `spines`. -/
theorem LocalsSpines.projection {spines : List (FVarId × List Nat)} {indices : List Nat}
    {index : Nat} {objectId fvarId : FVarId} {state later : CertiLean.Runtime.State}
    {value result : CertiLean.Runtime.Value} (holds : LocalsSpines spines state)
    (member : (objectId, indices) ∈ spines) (read : state.read objectId = some value)
    (position : index ∈ indices)
    (projection : CertiLean.Runtime.ObjectProjection index value state later result)
    (outside : ∀ x indices', (x, indices') ∈ spines → x.name ≠ fvarId.name) :
    LocalsSpines ((fvarId, indices) :: spines) (later.write fvarId result) := by
  have spine := (holds objectId indices member value read).projection position projection
  cases projection
  exact holds.write_spine outside spine

/-- The write of a value that is a spine value at every list of positions that `spines` gives the
written local keeps `LocalsSpines spines`; for a local whose name is none of those of `spines` this
asks nothing. -/
theorem LocalsSpines.write_of_spines {spines : List (FVarId × List Nat)}
    {state : CertiLean.Runtime.State} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (spine : ∀ indices, (fvarId, indices) ∈ spines → SpineConstructors indices state value)
    (holds : LocalsSpines spines state) : LocalsSpines spines (state.write fvarId value) := by
  intro x indices member written read
  rw [CertiLean.Runtime.State.read_write] at read
  by_cases same : x.name = fvarId.name
  · obtain rfl : x = fvarId := congrArg FVarId.mk same
    rw [ite_eq_left rfl] at read
    rw [← Option.some.inj read]
    exact (spine indices member).of_heap_eq (by rfl)
  · rw [ite_eq_right same] at read
    exact (holds x indices member written read).of_heap_eq (by rfl)

/-- A nonpersistent increment keeps `LocalsSpines`. -/
theorem LocalsSpines.increment {spines : List (FVarId × List Nat)}
    {value : CertiLean.Runtime.Value} {count : Nat} {check : Bool}
    {state later : CertiLean.Runtime.State}
    (step : CertiLean.Runtime.Increment value count check false state later)
    (holds : LocalsSpines spines state) : LocalsSpines spines later :=
  fun x indices member tag read =>
    (holds x indices member tag
      ((CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step x).symm.trans
        read)).increment step

/-- **The release of an owned local.** A synchronous release of the value of an owned local
`objectId` of `OwnedLocalsReady` locals keeps `LocalsSpines spines` when every local of `spines` is
another owned local (`SpineConstructors.release`). -/
theorem LocalsSpines.release {spines : List (FVarId × List Nat)} {closures : Bool}
    {owned borrowed : List FVarId} {objectId : FVarId} {value : CertiLean.Runtime.Value}
    {rest : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state closures)
    (member : objectId ∈ owned) (read : state.read objectId = some value)
    (release : CertiLean.Runtime.SynchronousRelease [value] state rest later)
    (others : ∀ x indices, (x, indices) ∈ spines → x ∈ owned.erase objectId)
    (holds : LocalsSpines spines state) : LocalsSpines spines later := by
  intro x indices inSpines tag laterRead
  have otherRead := (release.preserves_read x).symm.trans laterRead
  exact SpineConstructors.release ready member read release (others x indices inSpines) otherRead
    (holds x indices inSpines tag otherRead)

end CertiLean.CompCert.V318.Concrete.Runtime
