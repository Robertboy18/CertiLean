/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ImageEntryReady
import CertiLean.Simulation.Concrete.HeapImage
import CertiLean.Simulation.Concrete.Heap.Shape

section

/-!
# Tests: the release invariant at the entry of a heap image

One instance of `ImageArguments.argumentsReady`: a two-object image (a constructor with no field,
and a constructor whose fields are a reference to the first object and a boxed scalar), called with
a reference to the second object and a boxed scalar. The image shares no cell, so the source
arguments are `ArgumentsReady` on the source heap of the image. The theorem is proved for every
image; this is one example. The same image called with the second object twice shares a cell, and
`ImageUnshared` rejects it.

One instance of `ImageArguments.coveredFact`: a callee with two owned parameters `x` and `y` called
on the same arguments starts at the covered fact for `x` and `y`, with room for one increment.
-/

namespace CertiLeanTest.Heap.ImageEntryReady

open CertiLean.CompCert.V318.Concrete.Runtime
open Lean.Compiler.LCNF
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

/-- A constructor with no field, then a constructor naming it and a boxed scalar. -/
def image : HeapImage :=
  [{ tag := 0, objectFields := [] }, { tag := 1, objectFields := [.ref 0, .tagged 5] }]

/-- The arguments: the second object and a boxed scalar. -/
def inputs : ImageArguments where
  image := image
  values := [.ref 1, .tagged 3]
  wellFormed := by
    simp [image, HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  valuesWellFormed := by
    simp [image, ImageValue.WellFormed, CertiLean.Runtime.smallNatBound,
      CertiLean.RuntimeLimits.lean64]

/-- The image and the arguments share no cell. -/
theorem unshared : ImageUnshared inputs.image inputs.values := by
  unfold ImageUnshared
  decide

/-- The source arguments are `ArgumentsReady` on the source heap of the image. -/
theorem ready : CertiLean.Runtime.ArgumentsReady inputs.sources inputs.image.source :=
  inputs.argumentsReady unshared rfl rfl

/-- An owned parameter named `name`. -/
def ownedParam (name : Lean.Name) : Param .impure where
  fvarId := ⟨name⟩
  binderName := name
  type := default
  borrow := false

/-- A callee with the owned parameters `x` and `y`, called on the arguments of `inputs`, starts at
the covered fact for `x` and `y` with room for one increment. -/
theorem entry_fact {primitives : CertiLean.Runtime.Primitives} :
    ∃ entryState, CoveredFact [] [⟨`x⟩, ⟨`y⟩] entryState ∧ CountsFit 1 entryState :=
  ⟨_, inputs.coveredFact (primitives := primitives) (params := [ownedParam `x, ownedParam `y])
    unshared (by simp [ownedParam]) rfl (by decide)⟩

/-- The second object passed twice is shared. -/
theorem shared : ¬ ImageUnshared image [.ref 1, .ref 1] := by
  unfold ImageUnshared
  decide

end CertiLeanTest.Heap.ImageEntryReady

end

section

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

end
