/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.TreeSize
public import CertiLean.Simulation.Concrete.HeapImage

/-!
# The size of the values of a heap image

* `HeapImage.sourceFrom_ordered`: allocating a well-formed image, whose every reference names an
  earlier object, from a state with an ordered heap (`Heap.Ordered`) whose next address is the
  number of objects before the image keeps the heap ordered.
* `HeapImage.source_bounded`: every value has a size bound (`Heap.TreeSizeAtMost`) in the source
  state of a well-formed image (`Heap.Ordered.bounded`).

Both hold for every image and state.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

namespace HeapImage

/-- **Allocating a well-formed image keeps the heap ordered, for every image.** From a state whose
heap is ordered and whose next address is `state.next`, an image well-formed after `state.next`
objects allocates each object at the next address with fields naming earlier addresses
(`Heap.Ordered.insert`). -/
theorem sourceFrom_ordered :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State), state.heap.Ordered →
      WellFormedFrom state.next image → (sourceFrom state image).heap.Ordered
  | [], _, ordered, _ => ordered
  | object :: rest, state, ordered, ⟨wellFormed, restFormed⟩ =>
      sourceFrom_ordered rest _
        (ordered.insert fun children children_eq child member address child_eq => by
          cases (show some (object.objectFields.map ImageValue.source) = some children from
            children_eq)
          obtain ⟨value, value_member, rfl⟩ := List.mem_map.mp member
          cases value with
          | tagged _ => cases child_eq
          | ref index =>
              cases child_eq
              exact wellFormed.2.2.1 _ value_member)
        restFormed

/-- **Every value has a size bound in the source state of a well-formed image, for every
image.** -/
theorem source_bounded {image : HeapImage} (wellFormed : image.WellFormed) :
    ∀ value, ∃ n, image.source.heap.TreeSizeAtMost value n :=
  (sourceFrom_ordered image CertiLean.Runtime.State.empty (fun _ _ lookup => by cases lookup)
    wellFormed).bounded

end HeapImage

end CertiLean.CompCert.V318.Concrete.Runtime
