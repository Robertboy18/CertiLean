/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ReleaseShapes
import CertiLeanTest.Ownership.Reuse

/-!
# Instances of the shapes after a release

On `slowMiddle` (`tests/CertiLeanTest/Ownership/Reuse.lean`): `outerCell` at address 0 with the
field `.heap 1` and count 1, and `cell` at address 1 with count 2. The decrement of `.heap 0`
frees cell 0 and releases its field, leaving cell 1 with count 1 (`slowFinal`).

* `slowMiddle_decrement`: the decrement keeps the shapes of the heap restricted to the cells it
  leaves (`ReferenceDecrement.shapesKept`).
* `slowMiddle_exclusive`, `slowMiddle_exclusiveKept`: the same decrement as a known exclusive
  constructor (`lean_dec` of a known layout): it releases the field, clears the slot and frees
  cell 0, and keeps the shapes the same way.
* `slowMiddle_covers`: `slowMiddle` covers the root `.heap 1` and the worklist `[.heap 0]`.
* `slowFinal_constructor`: `.heap 1` keeps the shape `.constructor [emptyLayout]` through the
  final decrement (`SynchronousRelease.constructorKept`).
* `slowMiddle_liveRestricted`: `.heap 1` keeps the shape `.live` in the heap restricted to the
  cells the decrement leaves (`ObjectShape.Holds.restrictOwnCell`).
* `heldMiddle_invariant`, `heldFinal_invariant`, `heldExclusive_invariant`: with a local
  `_uniq.2` holding `.heap 1` and the claimed shape `.constructor [emptyLayout]`, the heap
  invariant holds before and after the release of `.heap 0` (`HeapInvariant.releaseCovered`, from
  the covering of `slowMiddle_covers`) and after its known exclusive decrement
  (`HeapInvariant.decrement`, `LocalsShaped.restrictOwnCell`).
* `slowFinal_freed`: `.heap 0` has no shape after it: the frame is needed, the decrement is not a
  shape step.
* `bothMiddle_invariant`, `bothFinal_invariant`, `bothExclusive_invariant`: with `_uniq.1` also
  claimed at `.constructor [outerLayout]` (it holds `.heap 0`), the invariant holds before the
  decrement of `.heap 0` and, without that claim, after it, generic or as a known exclusive
  constructor (`HeapInvariant.decrementCovered`).
* `treeShapes`, `treeShapes_notOwnCell`, `treeMiddle_invariant`, `treeFinal_invariant`,
  `treeExclusive_invariant`: the same with `_uniq.2` claimed at the tree shape
  `.tree [emptyLayout] [0]`, which is not an own-cell shape, through the release of `.heap 0` and
  through its known exclusive decrement (`HeapInvariant.releaseCovered` and
  `HeapInvariant.decrementCovered` for every claimed shape).
* `heldMiddle_values`, `heldMiddle_owned`, `treeOwned_exclusive`: `heldMiddle` covers its owned
  locals `_uniq.1` and `_uniq.2`, and the known exclusive `dec` of `_uniq.1` keeps the invariant
  under `treeShapes` without its claim and the covering of `_uniq.2`
  (`HeapInvariant.decrementOwnedCovered`).
* `treeOwned_rule`: the same `dec` under the ownership rule, which keeps the claims at the other
  owned locals with no premise on the other locals (`HeapInvariant.decrementOwned`).
* `heldExclusive_covers`: after the known exclusive decrement, the state covers the root
  `.heap 1` (`ReferenceDecrement.coversRoots`).
-/

namespace CertiLeanTest.Ownership.ReleaseShapes

open CertiLean CertiLean.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Reuse

/-- The layout of `cell`: tag 0 and no fields. -/
def emptyLayout : ConstructorLayout := ⟨0, 0, 0, 0⟩

/-- The layout of `outerCell`: tag 0 and one object field. -/
def outerLayout : ConstructorLayout := ⟨0, 1, 0, 0⟩

/-- The release of `.heap 0` from `slowMiddle` to `slowFinal`: it frees cell 0 and lowers the
count of its field, cell 1. -/
theorem slowMiddle_release : SynchronousRelease [.heap 0] slowMiddle [] slowFinal :=
  .tail (SynchronousReleaseStep.final rfl .singleThreaded rfl)
    (.tail (SynchronousReleaseStep.nonfinal rfl rfl) (.refl _ _))

/-- The decrement of `.heap 0` keeps the shapes of `slowMiddle`'s heap restricted to the cells of
`slowFinal`. -/
theorem slowMiddle_decrement :
    ShapesKept (slowMiddle.heap.restrict slowFinal.heap) slowFinal.heap :=
  (ReferenceDecrement.genericHeap (check := false) rfl slowMiddle_release).shapesKept

/-- The decrement of `.heap 0` as a known exclusive constructor with one object field: it releases
the field `.heap 1` (count 2 to 1), clears the slot and frees cell 0. -/
theorem slowMiddle_exclusive :
    ReferenceDecrement (.heap 0) 1 false false (some 1) slowMiddle
      (((slowMiddle.replaceObject 1 (cell.withReferences (.singleThreaded 1))).replaceObject 0
        (outerCell.withObjectField 0 Value.erased)).eraseObject 0) :=
  .knownExclusive rfl rfl rfl rfl (by decide)
    (.succ (.intro rfl rfl rfl (.tail (SynchronousReleaseStep.nonfinal rfl rfl) (.refl _ _))
      rfl rfl rfl) (.zero _ _ _))

/-- The known exclusive decrement of `.heap 0` keeps the shapes of the heap restricted to the cells
it leaves. -/
theorem slowMiddle_exclusiveKept :
    ShapesKept (slowMiddle.heap.restrict
      (((slowMiddle.replaceObject 1 (cell.withReferences (.singleThreaded 1))).replaceObject 0
        (outerCell.withObjectField 0 Value.erased)).eraseObject 0).heap)
      (((slowMiddle.replaceObject 1 (cell.withReferences (.singleThreaded 1))).replaceObject 0
        (outerCell.withObjectField 0 Value.erased)).eraseObject 0).heap :=
  slowMiddle_exclusive.shapesKept

/-- `slowMiddle`'s objects lie below `next`. -/
theorem slowMiddle_below : slowMiddle.HeapBelowNext :=
  State.replaceObject_heapBelowNext _ _ _ _ twoCell_entry.below rfl

/-- `slowMiddle` covers the root `.heap 1` (the count of cell 1 after its increment) and the
worklist `[.heap 0]` of the decrement. -/
theorem slowMiddle_covers : slowMiddle.Covers [.heap 1] [.heap 0] := by
  intro address object references hlookup hreferences
  by_cases h0 : address = 0
  · subst h0
    simp [slowMiddle, twoCell, State.replaceObject, Heap.insert] at hlookup
    subst hlookup
    cases hreferences
    decide
  · by_cases h1 : address = 1
    · subst h1
      simp [slowMiddle, State.replaceObject, Heap.insert] at hlookup
      subst hlookup
      cases hreferences
      decide
    · simp [slowMiddle, twoCell, State.replaceObject, Heap.insert, h0, h1] at hlookup

/-- `.heap 1` has the shape `.constructor [emptyLayout]` after the final decrement of `.heap 0`:
the release frees no root (`SynchronousRelease.constructorKept`). -/
theorem slowFinal_constructor :
    (ObjectShape.constructor [emptyLayout]).Holds slowFinal.heap (.heap 1) :=
  slowMiddle_release.constructorKept slowMiddle_below slowMiddle_covers
    (List.mem_singleton_self _)
    (.constructorHeap _ 1 (cell.withReferences (.singleThreaded 2)) rfl emptyLayout
      (List.mem_singleton_self _) ⟨rfl, [], [], [], rfl, rfl, rfl, rfl⟩)

/-- `.heap 1` keeps the shape `.live` in the heap of `slowMiddle` restricted to the cells of
`slowFinal` (`ObjectShape.Holds.restrictOwnCell` at `.live`). -/
theorem slowMiddle_liveRestricted :
    ObjectShape.live.Holds (slowMiddle.heap.restrict slowFinal.heap) (.heap 1) :=
  (ObjectShape.Holds.liveHeap 1 _ rfl).restrictOwnCell rfl fun _ same => by
    cases same
    rfl

/-- `.heap 0` has no constructor shape after the decrement: its cell is freed. -/
theorem slowFinal_freed :
    ¬ (ObjectShape.constructor [emptyLayout]).Holds slowFinal.heap (.heap 0) := by
  intro holds
  cases holds with
  | constructorHeap _ _ _ lookup => cases lookup

/-- `slowMiddle` with the local `_uniq.2` holding `.heap 1`. -/
def heldMiddle : Runtime.State := slowMiddle.write (uniqFVarId 2) (.heap 1)

/-- `heldMiddle` after the decrement of `.heap 0`: cell 0 is freed and cell 1 has count 1. -/
def heldFinal : Runtime.State :=
  (heldMiddle.eraseObject 0).replaceObject 1 (cell.withReferences (.singleThreaded 1))

/-- The shape `.constructor [emptyLayout]` claimed for `_uniq.2`, no shape for other locals. -/
def heldShapes : ShapeContext := fun localId =>
  if localId.name = (uniqFVarId 2).name then some (.constructor [emptyLayout]) else none

/-- The release of `.heap 0` from `heldMiddle`: cell 0 is freed, cell 1 stays. -/
theorem heldMiddle_release : SynchronousRelease [.heap 0] heldMiddle [] heldFinal :=
  .tail (SynchronousReleaseStep.final rfl .singleThreaded rfl)
    (.tail (SynchronousReleaseStep.nonfinal rfl rfl) (.refl _ _))

/-- Every shape that `heldShapes` claims is an own-cell shape. -/
theorem heldShapes_ownCell (localId : Lean.FVarId) (shape : ObjectShape)
    (claimed : heldShapes localId = some shape) : shape.ownCell = true := by
  simp only [heldShapes] at claimed
  by_cases held : localId.name = (uniqFVarId 2).name
  · rw [ite_eq_left_of_eq_true _ _ (eq_true held), Option.some.injEq] at claimed
    subst claimed
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false held)] at claimed
    simp at claimed

/-- `heldMiddle` has the invariant under `heldShapes`. -/
theorem heldMiddle_invariant : HeapInvariant heldShapes heldMiddle := by
  refine ⟨slowMiddle_below, ?_⟩
  intro localId value read required claimed
  by_cases held : localId.name = (uniqFVarId 2).name
  · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true held)] at read
    cases read
    simp only [heldShapes] at claimed
    rw [ite_eq_left_of_eq_true _ _ (eq_true held), Option.some.injEq] at claimed
    subst claimed
    exact .constructorHeap _ 1 (cell.withReferences (.singleThreaded 2)) rfl emptyLayout
      (List.mem_singleton_self _) ⟨rfl, [], [], [], rfl, rfl, rfl, rfl⟩
  · simp only [heldShapes] at claimed
    rw [ite_eq_right_of_eq_false _ _ (eq_false held)] at claimed
    simp at claimed

/-- The invariant under `heldShapes` holds after the release of `.heap 0`
(`HeapInvariant.releaseCovered`): `heldMiddle` covers the root `.heap 1` that `_uniq.2` holds. -/
theorem heldFinal_invariant : HeapInvariant heldShapes heldFinal :=
  heldMiddle_invariant.releaseCovered heldMiddle_release slowMiddle_covers
    fun localId address read claimed => by
      simp only [heldShapes] at claimed
      by_cases held : localId.name = (uniqFVarId 2).name
      · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true held)] at read
        cases read
        exact List.mem_singleton_self _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false held)] at claimed
        simp at claimed

/-- `heldMiddle` after the known exclusive decrement of `.heap 0`: the field of cell 0 is released
(cell 1 has count 1), its slot cleared, and cell 0 freed. -/
def heldExclusive : Runtime.State :=
  ((heldMiddle.replaceObject 1 (cell.withReferences (.singleThreaded 1))).replaceObject 0
    (outerCell.withObjectField 0 Value.erased)).eraseObject 0

/-- The known exclusive decrement of `.heap 0` from `heldMiddle`. -/
theorem heldMiddle_exclusive :
    ReferenceDecrement (.heap 0) 1 false false (some 1) heldMiddle heldExclusive :=
  .knownExclusive rfl rfl rfl rfl (by decide)
    (.succ (.intro rfl rfl rfl (.tail (SynchronousReleaseStep.nonfinal rfl rfl) (.refl _ _))
      rfl rfl rfl) (.zero _ _ _))

/-- The invariant under `heldShapes` holds after the known exclusive decrement of `.heap 0`
(`HeapInvariant.decrement`, `LocalsShaped.restrictOwnCell`): the decrement leaves cell 1. -/
theorem heldExclusive_invariant : HeapInvariant heldShapes heldExclusive :=
  heldMiddle_invariant.decrement heldMiddle_exclusive
    (heldMiddle_invariant.localsShaped.restrictOwnCell heldShapes_ownCell
      fun localId address read claimed => by
        simp only [heldShapes] at claimed
        by_cases held : localId.name = (uniqFVarId 2).name
        · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true held)] at read
          cases read
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false held)] at claimed
          simp at claimed)

/-- `heldShapes` with the shape `.constructor [outerLayout]` also claimed for `_uniq.1`, which
holds `.heap 0`. -/
def bothShapes : ShapeContext := fun localId =>
  if localId.name = (uniqFVarId 1).name then some (.constructor [outerLayout])
  else heldShapes localId

/-- `heldMiddle` has the invariant under `bothShapes`: `_uniq.1` holds `outerCell` at address 0. -/
theorem bothMiddle_invariant : HeapInvariant bothShapes heldMiddle := by
  refine ⟨slowMiddle_below, ?_⟩
  intro localId value read required claimed
  by_cases outer : localId.name = (uniqFVarId 1).name
  · have other : ¬ localId.name = (uniqFVarId 2).name := by rw [outer]; simp
    rw [heldMiddle, State.read_write, ite_eq_right_of_eq_false _ _ (eq_false other)] at read
    have locals : (if localId.name = (uniqFVarId 1).name then some (Value.heap 0) else none) =
        some value := read
    rw [ite_eq_left_of_eq_true _ _ (eq_true outer), Option.some.injEq] at locals
    subst locals
    simp only [bothShapes] at claimed
    rw [ite_eq_left_of_eq_true _ _ (eq_true outer), Option.some.injEq] at claimed
    subst claimed
    exact .constructorHeap _ 0 outerCell rfl outerLayout (List.mem_singleton_self _)
      ⟨rfl, [.heap 1], [], [], rfl, rfl, rfl, rfl⟩
  · simp only [bothShapes] at claimed
    rw [ite_eq_right_of_eq_false _ _ (eq_false outer)] at claimed
    exact heldMiddle_invariant.localsShaped read required claimed

/-- Every local other than `_uniq.1` that `bothShapes` claims and that holds a cell in
`heldMiddle` holds the root `.heap 1`. -/
theorem bothShapes_rooted (localId : Lean.FVarId) (held : Address)
    (other : localId.name ≠ (uniqFVarId 1).name)
    (read : heldMiddle.read localId = some (.heap held)) (claimed : (bothShapes localId).isSome) :
    Value.heap held ∈ [Value.heap 1] := by
  simp only [bothShapes] at claimed
  rw [ite_eq_right_of_eq_false _ _ (eq_false other)] at claimed
  simp only [heldShapes] at claimed
  by_cases inner : localId.name = (uniqFVarId 2).name
  · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true inner)] at read
    cases read
    exact List.mem_singleton_self _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false inner)] at claimed
    simp at claimed

/-- The invariant under `bothShapes` without the claim of `_uniq.1` holds after the decrement of
`.heap 0` (`HeapInvariant.decrementCovered`); the claim itself fails there (`slowFinal_freed`). -/
theorem bothFinal_invariant : HeapInvariant (bothShapes.drop (uniqFVarId 1)) heldFinal :=
  bothMiddle_invariant.decrementCovered (check := false) (.genericHeap rfl heldMiddle_release)
    slowMiddle_covers bothShapes_rooted

/-- The invariant under `bothShapes` without the claim of `_uniq.1` holds after the known
exclusive decrement of `.heap 0` (`HeapInvariant.decrementCovered` at `some 1`). -/
theorem bothExclusive_invariant :
    HeapInvariant (bothShapes.drop (uniqFVarId 1)) heldExclusive :=
  bothMiddle_invariant.decrementCovered heldMiddle_exclusive slowMiddle_covers bothShapes_rooted

/-- `bothShapes` with the tree shape `.tree [emptyLayout] [0]` claimed for `_uniq.2` instead: a
shape that also reads the cell of the object field at position 0 of its value's object, so not an
own-cell shape. -/
def treeShapes : ShapeContext := fun localId =>
  if localId.name = (uniqFVarId 1).name then some (.constructor [outerLayout])
  else if localId.name = (uniqFVarId 2).name then some (.tree [emptyLayout] [0]) else none

/-- The claim of `_uniq.2` under `treeShapes` is not an own-cell shape. -/
theorem treeShapes_notOwnCell : (treeShapes (uniqFVarId 2)).map ObjectShape.ownCell = some false :=
  by decide

/-- `heldMiddle` has the invariant under `treeShapes`: `_uniq.1` holds `outerCell` at address 0,
and `_uniq.2` holds `.heap 1`, an object without object fields. -/
theorem treeMiddle_invariant : HeapInvariant treeShapes heldMiddle := by
  refine ⟨slowMiddle_below, ?_⟩
  intro localId value read required claimed
  by_cases outer : localId.name = (uniqFVarId 1).name
  · have other : ¬ localId.name = (uniqFVarId 2).name := by rw [outer]; simp
    rw [heldMiddle, State.read_write, ite_eq_right_of_eq_false _ _ (eq_false other)] at read
    have locals : (if localId.name = (uniqFVarId 1).name then some (Value.heap 0) else none) =
        some value := read
    rw [ite_eq_left_of_eq_true _ _ (eq_true outer), Option.some.injEq] at locals
    subst locals
    simp only [treeShapes] at claimed
    rw [ite_eq_left_of_eq_true _ _ (eq_true outer), Option.some.injEq] at claimed
    subst claimed
    exact .constructorHeap _ 0 outerCell rfl outerLayout (List.mem_singleton_self _)
      ⟨rfl, [.heap 1], [], [], rfl, rfl, rfl, rfl⟩
  · simp only [treeShapes] at claimed
    rw [ite_eq_right_of_eq_false _ _ (eq_false outer)] at claimed
    by_cases held : localId.name = (uniqFVarId 2).name
    · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true held)] at read
      cases read
      rw [ite_eq_left_of_eq_true _ _ (eq_true held), Option.some.injEq] at claimed
      subst claimed
      exact .tree _ _ _ (.heap 1 (cell.withReferences (.singleThreaded 2)) rfl emptyLayout
        (List.mem_singleton_self _) ⟨rfl, [], [], [], rfl, rfl, rfl, rfl⟩
        fun _ _ _ payload _ _ _ found => by
          cases payload
          simp at found)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false held)] at claimed
      simp at claimed

/-- Every local other than `_uniq.1` that `treeShapes` claims and that holds a cell in
`heldMiddle` holds the root `.heap 1`. -/
theorem treeShapes_rooted (localId : Lean.FVarId) (held : Address)
    (other : localId.name ≠ (uniqFVarId 1).name)
    (read : heldMiddle.read localId = some (.heap held)) (claimed : (treeShapes localId).isSome) :
    Value.heap held ∈ [Value.heap 1] := by
  simp only [treeShapes] at claimed
  rw [ite_eq_right_of_eq_false _ _ (eq_false other)] at claimed
  by_cases inner : localId.name = (uniqFVarId 2).name
  · rw [heldMiddle, State.read_write, ite_eq_left_of_eq_true _ _ (eq_true inner)] at read
    cases read
    exact List.mem_singleton_self _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false inner)] at claimed
    simp at claimed

/-- The invariant under `treeShapes` without the claim of `_uniq.1` holds after the release of
`.heap 0` (`HeapInvariant.releaseCovered` at a tree claim). -/
theorem treeFinal_invariant : HeapInvariant (treeShapes.drop (uniqFVarId 1)) heldFinal :=
  HeapInvariant.releaseCovered
    ⟨treeMiddle_invariant.heapBelowNext, treeMiddle_invariant.localsShaped.drop _⟩
    heldMiddle_release slowMiddle_covers fun localId held read claimed => by
      obtain ⟨other, same⟩ := ShapeContext.drop_isSome claimed
      exact treeShapes_rooted localId held other read (by rw [← same]; exact claimed)

/-- The invariant under `treeShapes` without the claim of `_uniq.1` holds after the known
exclusive decrement of `.heap 0` (`HeapInvariant.decrementCovered` at a tree claim): the
decrement frees no root and no owned child of a cell it leaves. -/
theorem treeExclusive_invariant :
    HeapInvariant (treeShapes.drop (uniqFVarId 1)) heldExclusive :=
  treeMiddle_invariant.decrementCovered heldMiddle_exclusive slowMiddle_covers treeShapes_rooted

/-- The values of the locals `_uniq.1` and `_uniq.2` in `heldMiddle`. -/
theorem heldMiddle_values :
    [uniqFVarId 1, uniqFVarId 2].filterMap heldMiddle.read = [.heap 0, .heap 1] := by
  decide

/-- `heldMiddle` covers its owned locals `_uniq.1` (`outerCell` at address 0, count 1) and
`_uniq.2` (`cell` at address 1, count 2: the local and the field of `outerCell`). -/
theorem heldMiddle_owned : OwnedLocalsCovered [] [uniqFVarId 1, uniqFVarId 2] heldMiddle := by
  show Source.Ownership.Invariant.Entry (_ ++ []) _ _
  rw [heldMiddle_values]
  refine Source.Ownership.Invariant.Entry.refl slowMiddle_below
    (fun address object references lookup count => ?_) (fun address member => ?_)
  · have covers : heldMiddle.Covers [.heap 1] [.heap 0] := slowMiddle_covers
    have h := covers address object references lookup count
    simp only [List.append_nil, ownedAddressCount_cons, ownedAddressCount_nil] at h ⊢
    omega
  · simp only [List.append_nil, List.mem_cons, Value.heap.injEq, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> rfl

/-- The `dec` of the owned local `_uniq.1` as a known exclusive constructor keeps the invariant
under `treeShapes` without its claim and the covering of the other owned local `_uniq.2`
(`HeapInvariant.decrementOwnedCovered`). -/
theorem treeOwned_exclusive :
    HeapInvariant (treeShapes.drop (uniqFVarId 1)) heldExclusive ∧
      OwnedLocalsCovered [] [uniqFVarId 2] heldExclusive :=
  treeMiddle_invariant.decrementOwnedCovered heldMiddle_owned (by decide) heldMiddle_exclusive
    fun localId held other read claimed => by
      have values : [uniqFVarId 2].filterMap heldMiddle.read ++ [] = [Value.heap 1] := by
        decide
      rw [values]
      exact treeShapes_rooted localId held other read claimed

/-- The same `dec` under the ownership rule: the claims of `treeShapes` at the other owned local
`_uniq.2` survive, with no premise on the other locals (`HeapInvariant.decrementOwned`). -/
theorem treeOwned_rule :
    HeapInvariant ((treeShapes.restrictOwned [uniqFVarId 2]).drop (uniqFVarId 1)) heldExclusive ∧
      OwnedLocalsCovered [] [uniqFVarId 2] heldExclusive :=
  treeMiddle_invariant.decrementOwned heldMiddle_owned (by decide) heldMiddle_exclusive

/-- After the known exclusive decrement of `.heap 0`, `heldExclusive` covers the root `.heap 1`
(`ReferenceDecrement.coversRoots`). -/
theorem heldExclusive_covers : heldExclusive.Covers [.heap 1] [] :=
  (heldMiddle_exclusive.coversRoots slowMiddle_below slowMiddle_covers).1

end CertiLeanTest.Ownership.ReleaseShapes
