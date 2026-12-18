/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.HeapImageSize
import CertiLean.Tactic.Axioms

/-!
# The size of the unfolding on a heap with a shared child

The heap holds a constructor at address 0 whose two object fields both name the constructor without
fields at address 1. The unfolding of `.heap 0` counts the shared child twice: three objects.
`Heap.TreeSizeAtMost.children` splits the bound 3 into bounds of the two fields whose sum is at most
2, `Heap.TreeSizeAtMost.field` bounds a field below 3, and `Heap.TreeSizeAtMost.of_heap` keeps the
bound 3 after a count write to the child, an increment, a `lean_dec` from count 2 and after the
child is deleted; `ObjectProjection.treeSize` bounds the field a projection reads below 3, and
`SizeCost.field` lowers the size cost 7 of a call on the parent by at least 2 at a call on that
field after the `lean_dec`. On the heap `ordered`, whose parent at address 1 names its child at
address 0 twice, `Heap.Ordered.bounded` gives the parent a bound. `HeapImage.source_bounded` gives a
bound to the second object of a well-formed two-object image whose fields name the first, and
`SizeCost.of_bounded` a size cost to a call on it. A tagged value has the bound 0. These are single
examples; the theorems hold for every heap, image, value, bound and cost.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Runtime.TreeSize

/-- A constructor of count `count` with the object fields `fields`. -/
def object (count : Nat) (fields : List Value) : HeapObject where
  header := { references := .singleThreaded count, tag := 0, other := fields.length }
  payload := .constructor fields [] []

/-- The parent at address 0 names the child at address 1 in both of its fields. -/
def heap : Heap :=
  (Heap.empty.insert 0 (object 1 [.heap 1, .heap 1])).insert 1 (object 2 [])

/-- The unfolding of the parent to the depth 2 counts the child twice. -/
example : heap.treeSize 2 (.heap 0) = 3 := rfl

/-- The unfolding of the parent has at most three objects at every depth. -/
theorem parent_bounded : heap.TreeSizeAtMost (.heap 0) 3 := by
  intro fuel
  rcases fuel with _ | _ | fuel
  · exact Nat.zero_le _
  · decide
  · rcases fuel with _ | fuel
    · decide
    · simp [Heap.treeSize, heap, Heap.insert, object, Payload.synchronousChildren?]

/-- The two fields have bounds whose sum is at most 2. -/
example : ∃ bound : Value → Nat,
    (∀ child ∈ [.heap 1, .heap 1], heap.TreeSizeAtMost child (bound child)) ∧
    1 + ([.heap 1, .heap 1].map bound).sum ≤ 3 :=
  Heap.TreeSizeAtMost.children (object := object 1 [.heap 1, .heap 1]) rfl rfl parent_bounded

/-- A count write to the child keeps the bound. -/
example : (heap.insert 1 ((object 2 []).withReferences (.singleThreaded 5))).TreeSizeAtMost
    (.heap 0) 3 :=
  parent_bounded.of_heap (Heap.childrenWithin_withReferences rfl _)

/-- The state of the heap. -/
def start : State where
  locals := fun _ => none
  heap := heap
  next := 2

/-- Deleting the child keeps the bound. -/
example : (start.eraseObject 1).heap.TreeSizeAtMost (.heap 0) 3 :=
  parent_bounded.of_heap (DeleteObject.heap (state := start) (address := 1) rfl).childrenWithin

/-- An increment of the child keeps the bound. -/
example : ((start.replaceObject 1 ((object 2 []).withReferences
    ((object 2 []).header.references.increment 1))).heap).TreeSizeAtMost (.heap 0) 3 :=
  parent_bounded.of_heap
    (Increment.heap (state := start) (count := 1) (check := false) rfl).childrenWithin

/-- A `lean_dec` of the child from count 2, a synchronous release, keeps the bound. -/
example : ((start.replaceObject 1 ((object 2 []).withReferences (.singleThreaded 1))).heap
    ).TreeSizeAtMost (.heap 0) 3 :=
  parent_bounded.of_heap
    (ReferenceDecrement.genericHeap (count := 1) (check := false) rfl
      (SynchronousRelease.tail (.nonfinal (state := start) rfl rfl) (.refl [] _))).childrenWithin

/-- A field of the parent has a size below 3. -/
example : ∃ m, heap.TreeSizeAtMost (.heap 1) m ∧ m < 3 :=
  parent_bounded.field (object := object 1 [.heap 1, .heap 1]) rfl rfl (List.mem_cons_self ..)

/-- So has the field that a projection reads. -/
example : ∃ m, start.heap.TreeSizeAtMost (.heap 1) m ∧ m < 3 :=
  (ObjectProjection.constructor (state := start) (address := 0) (index := 0) rfl rfl
    rfl).treeSize parent_bounded

/-- The cost relation of a body spending 2 increments per object of its first argument and 1
besides holds at the cost 7 for the parent of size at most 3. -/
theorem parent_cost : SizeCost 2 1 0 [.heap 0, .tagged 3] start 7 :=
  ⟨_, 3, rfl, parent_bounded, Nat.le_refl _⟩

/-- A call on the field the projection reads, after a `lean_dec` of the child from count 2, has the
cost relation at a cost at least 2 below 7. -/
example : ∃ cost, SizeCost 2 1 0 [.heap 1, .tagged 3]
    (start.replaceObject 1 ((object 2 []).withReferences (.singleThreaded 1))) cost ∧
    cost + 2 ≤ 7 :=
  parent_cost.field rfl
    (ObjectProjection.constructor (state := start) (address := 0) (index := 0) rfl rfl rfl)
    (ReferenceDecrement.genericHeap (count := 1) (check := false) rfl
      (SynchronousRelease.tail (.nonfinal (state := start) rfl rfl) (.refl [] _))).childrenWithin
    rfl

/-- The child at address 0 and the parent naming it twice at address 1: allocated in order. -/
def ordered : Heap :=
  (Heap.empty.insert 0 (object 2 [])).insert 1 (object 1 [.heap 0, .heap 0])

/-- Every child reference names a smaller address. -/
theorem ordered_ordered : ordered.Ordered := by
  intro address object' lookup children children_eq child member address' child_eq
  subst child_eq
  match address, lookup with
  | 0, lookup =>
      cases (show some (object 2 []) = some object' from lookup)
      cases (show some [] = some children from children_eq)
      cases member
  | 1, lookup =>
      cases (show some (object 1 [.heap 0, .heap 0]) = some object' from lookup)
      cases (show some [.heap 0, .heap 0] = some children from children_eq)
      have zero : address' = 0 := by simpa using member
      subst zero
      exact Nat.zero_lt_one
  | _ + 2, lookup => simp [ordered, Heap.insert, Heap.empty] at lookup

/-- So the parent has a size bound. -/
example : ∃ n, ordered.TreeSizeAtMost (.heap 1) n :=
  ordered_ordered.bounded _

/-- An image of a constructor without fields and a constructor naming it twice. -/
def image : CertiLean.CompCert.V318.Concrete.Runtime.HeapImage :=
  [⟨0, [], [], []⟩, ⟨0, [.ref 0, .ref 0], [], []⟩]

/-- The image is well-formed: each reference names an earlier object. -/
theorem image_wellFormed : image.WellFormed := by
  simp [image, CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.WellFormed,
    CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.WellFormedFrom,
    CertiLean.CompCert.V318.Concrete.Runtime.ConstructorImage.WellFormed,
    CertiLean.CompCert.V318.Concrete.Runtime.ImageValue.WellFormed,
    CertiLean.RuntimeLimits.lean64]

/-- So the second object of its source state has a size bound. -/
example : ∃ n, image.source.heap.TreeSizeAtMost (.heap 1) n :=
  CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source_bounded image_wellFormed _

/-- So a call on it has a size cost. -/
example : ∃ cost, SizeCost 2 1 0 [.heap 1] image.source cost :=
  SizeCost.of_bounded rfl
    (CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source_bounded image_wellFormed _)

/-- A tagged value has no object. -/
example : heap.TreeSizeAtMost (.tagged 7) 0 := fun fuel => by
  cases fuel <;> exact Nat.le_refl 0

/-- info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Heap.treeSize_mono Heap.TreeSizeAtMost.field Heap.TreeSizeAtMost.of_heap
  SynchronousRelease.childrenWithin Increment.childrenWithin Heap.Ordered.bounded
  CertiLean.CompCert.V318.Concrete.Runtime.HeapImage.source_bounded
  ReferenceDecrement.childrenWithin ObjectProjection.treeSize SizeCost.field SizeCost.of_bounded

end CertiLeanTest.Runtime.TreeSize
