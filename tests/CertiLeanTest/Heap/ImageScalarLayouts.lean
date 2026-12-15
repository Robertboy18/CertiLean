/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ScalarFreeRun
import CertiLean.Simulation.Concrete.HeapImage
import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# The source heap of an image holds no constructor with a scalar area

The heap inputs of the heap results are the objects that a `HeapImage` places:
`HeapImage.sourceFrom` allocates each one with the constructor info `ConstructorImage.info`, which
has no `size_t` field and no scalar byte. So every object of the source heap of an image is
`ScalarFree` (`source_scalarFree`), and at constructor layouts that each have a `size_t` field or
a scalar byte, the only values of the constructor shape in that heap are tagged payloads
(`constructor_tagged`), never a heap cell.

The covered claims `CoveredJoinsEntryRefines` of `markDone` and `clearSent`
(`CertiLeanTest.Heap.CoveredResetScalar`) ask their argument to have the constructor shape at
the layouts of `Reader` (two object fields and one scalar byte) and of `Writer` (one object
field and eight scalar bytes). The examples below show that such an argument is a tagged
payload: these claims cover no call on a cell of either structure. A claim about such cells
needs heap inputs beyond the images, as the claims from `ScalarHeapReady` of the member routes
take (every caller memory whose objects have their scalar areas).
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.ImageScalarLayouts

/-- Allocating the objects of an image keeps every object of the heap `ScalarFree`. -/
theorem sourceFrom_scalarFree : ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
    (∀ address object, state.heap address = some object → ScalarFree object) →
    ∀ address object, (HeapImage.sourceFrom state image).heap address = some object →
      ScalarFree object
  | [], _, free => free
  | object :: rest, state, free => by
      apply sourceFrom_scalarFree rest
      intro address found lookup objectFields usizeFields scalarBytes payload
      simp only [CertiLean.Runtime.State.allocateConstructor, CertiLean.Runtime.State.allocate,
        CertiLean.Runtime.Heap.insert] at lookup
      split at lookup
      · cases lookup
        simp only [CertiLean.Runtime.HeapObject.initialConstructor, ConstructorImage.info,
          List.replicate_zero, CertiLean.Runtime.Payload.constructor.injEq] at payload
        exact ⟨payload.2.1.symm, payload.2.2.symm⟩
      · exact free address found lookup _ _ _ payload

/-- Every object of the source heap of an image is `ScalarFree`. -/
theorem source_scalarFree (image : HeapImage) :
    ∀ address object, image.source.heap address = some object → ScalarFree object :=
  sourceFrom_scalarFree image _ fun _ _ lookup => by cases lookup

/-- At constructor layouts that each have a `size_t` field or a scalar byte, a value of the
constructor shape in the source heap of an image is a tagged payload. -/
theorem constructor_tagged {image : HeapImage} {layouts : List ConstructorLayout}
    {value : CertiLean.Runtime.Value}
    (scalar : ∀ layout ∈ layouts, layout.usizeFields ≠ 0 ∨ layout.scalarBytes ≠ 0)
    (holds : ObjectShape.Holds image.source.heap (.constructor layouts) value) :
    ∃ payload, value = .tagged payload := by
  cases holds with
  | constructorTagged _ payload _ => exact ⟨payload, rfl⟩
  | constructorHeap _ address object lookup layout member matched =>
      obtain ⟨_, objectFields, usizeFields, scalarBytes, payload, _, usizeLength, scalarLength⟩ :=
        matched
      obtain ⟨rfl, rfl⟩ := source_scalarFree image address object lookup _ _ _ payload
      rcases scalar layout member with nonzero | nonzero
      · exact absurd usizeLength.symm (by simpa using nonzero)
      · exact absurd scalarLength.symm (by simpa using nonzero)

/-- At the layouts of `Reader` (two object fields and one scalar byte) the argument of the claim
is a tagged payload. -/
example {image : HeapImage} {value : CertiLean.Runtime.Value}
    (holds : ObjectShape.Holds image.source.heap (.constructor [⟨0, 2, 0, 1⟩]) value) :
    ∃ payload, value = .tagged payload :=
  constructor_tagged (by decide) holds

/-- At the layouts of `Writer` (one object field and eight scalar bytes) the argument of the
claim is a tagged payload. -/
example {image : HeapImage} {value : CertiLean.Runtime.Value}
    (holds : ObjectShape.Holds image.source.heap (.constructor [⟨0, 1, 0, 8⟩]) value) :
    ∃ payload, value = .tagged payload :=
  constructor_tagged (by decide) holds

/-- A tagged payload has the constructor shape at every layouts, so the shape premise of the
claim is satisfiable. -/
example {image : HeapImage} :
    ObjectShape.Holds image.source.heap (.constructor [⟨0, 2, 0, 1⟩]) (.tagged 0) :=
  .constructorTagged _ 0 (by decide)

end CertiLeanTest.Heap.ImageScalarLayouts
