/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.ReleaseFootprint
import CertiLean.Simulation.Concrete.Body.ImageEntryReady

/-!
# Tests: the footprint of a release

One instance of `OwnedLocalsReady.decrementKeeping` and `ReleaseReady.freed_not_reaches`: a
three-object image (two constructors with no field, and a constructor whose field is the second
object), entered with the owned locals `x` (the first object) and `y` (the third object) and the
borrowed local `z` (the field of `y`, the second object). The `dec x` frees the first object; `y`
stays `OwnedLocalsReady` and keeps `z` borrowed, and the freed object is not reached by `y`. The
theorems are proved for every state and every run; this is one example.
-/

namespace CertiLeanTest.Runtime.ReleaseFootprint

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

/-- Two constructors with no field, then a constructor naming the second one. -/
def image : HeapImage :=
  [{ tag := 0, objectFields := [] }, { tag := 0, objectFields := [] },
    { tag := 1, objectFields := [.ref 1] }]

/-- The arguments: the first and the third object. -/
def inputs : ImageArguments where
  image := image
  values := [.ref 0, .ref 2]
  wellFormed := by
    simp [image, HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  valuesWellFormed := by
    simp [image, ImageValue.WellFormed]

/-- The image and the arguments share no cell. -/
theorem unshared : ImageUnshared inputs.image inputs.values := by
  unfold ImageUnshared
  decide

/-- The owned locals. -/
def x : Lean.FVarId := ⟨`x⟩
/-- The owned locals. -/
def y : Lean.FVarId := ⟨`y⟩
/-- The borrowed local. -/
def z : Lean.FVarId := ⟨`z⟩

/-- The entry state: `x` and `y` hold the arguments, `z` the field of `y`. -/
def entry : CertiLean.Runtime.State :=
  ((inputs.image.source.write x (.heap 0)).write y (.heap 2)).write z (.heap 1)

/-- The owned locals `x` and `y` are `OwnedLocalsReady` at the entry (`argumentsReady`). -/
theorem ready : CertiLean.Runtime.OwnedLocalsReady [x, y] [] entry :=
  .of_arguments (inputs.argumentsReady unshared rfl rfl)

/-- The `dec x`: the first object has count 1 and no field, and is freed. -/
theorem decrement :
    CertiLean.Runtime.ReferenceDecrement (.heap 0) 1 false false none entry
      (entry.eraseObject 0) :=
  .genericHeap rfl (.tail (.final rfl .singleThreaded rfl) (.refl _ _))

/-- After the `dec x`, `y` is `OwnedLocalsReady` with `z` borrowed. -/
theorem kept : CertiLean.Runtime.OwnedLocalsReady [y] [z] (entry.eraseObject 0) :=
  ready.decrementKeeping rfl decrement fun keptId member address read => by
    obtain rfl := List.mem_singleton.mp member
    obtain rfl : address = 1 := by
      simpa [entry, z, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write] using
        read.symm
    refine .field (holder := 2) (.root ?_) rfl (.inr ⟨_, rfl⟩) rfl ?_ <;> decide

/-- The freed object is not reached by `y`. -/
theorem freed : ¬ CertiLean.Runtime.Reaches entry [.heap 2] 0 :=
  CertiLean.Runtime.ReleaseReady.freed_not_reaches (worklist := [.heap 0]) ready.1 ready.2.1
    (.tail (.final rfl .singleThreaded rfl) (.refl _ _)) rfl

end CertiLeanTest.Runtime.ReleaseFootprint
