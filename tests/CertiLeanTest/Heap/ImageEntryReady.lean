/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ImageEntryReady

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
