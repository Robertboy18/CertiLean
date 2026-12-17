/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.HeapImage
import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# The source heap of an image holds constructors with a scalar area

`HeapImage.sourceFrom` allocates each object of a `HeapImage` with its object fields, its `size_t`
fields and its scalar bytes (`ConstructorImage.sourceObject`). The claims
`CoveredScalarJoinsEntryRefines` of `markDone` and `clearSent`
(`CertiLeanTest.Heap.CoveredResetScalar`) ask their argument to have the constructor shape at the
layouts of `Reader` (two object fields and one scalar byte) and of `Writer` (one object field and
eight scalar bytes). The examples below show that a cell of an image has that shape, so these claims
cover calls on cells of either structure, not only on tagged payloads.
-/

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.ImageScalarLayouts

/-- An image with one cell of the layout of `Reader`: two boxed fields and the scalar byte 1. -/
def readerImage : HeapImage := [⟨0, [.tagged 0, .tagged 0], [], [1]⟩]

/-- The cell of `readerImage` has the constructor shape at the layout of `Reader`. -/
example : ObjectShape.Holds readerImage.source.heap (.constructor [⟨0, 2, 0, 1⟩]) (.heap 0) :=
  .constructorHeap _ 0 _ rfl ⟨0, 2, 0, 1⟩ (List.mem_singleton_self _)
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩

/-- An image with one cell of the layout of `Writer`: one boxed field and eight scalar bytes. -/
def writerImage : HeapImage := [⟨0, [.tagged 0], [], [1, 0, 0, 0, 0, 0, 0, 0]⟩]

/-- The cell of `writerImage` has the constructor shape at the layout of `Writer`. -/
example : ObjectShape.Holds writerImage.source.heap (.constructor [⟨0, 1, 0, 8⟩]) (.heap 0) :=
  .constructorHeap _ 0 _ rfl ⟨0, 1, 0, 8⟩ (List.mem_singleton_self _)
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩

/-- A tagged payload has the constructor shape at every layouts too. -/
example {image : HeapImage} :
    ObjectShape.Holds image.source.heap (.constructor [⟨0, 2, 0, 1⟩]) (.tagged 0) :=
  .constructorTagged _ 0 (by decide)

end CertiLeanTest.Heap.ImageScalarLayouts
