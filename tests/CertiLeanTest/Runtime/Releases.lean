/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.RefCount.OwnedRelease
import CertiLean.Tactic.Axioms
import CertiLean.Runtime.RefCount.ReleaseFootprint
import CertiLean.Simulation.Concrete.Body.ImageEntryReady
import CertiLean.Runtime.ReleaseOrder

section

/-!
# The release of an array is framed by its elements

The heap holds an array of count 1 at address 0 whose one element is a constructor of count 1
without fields at address 1, and an unrelated constructor at address 2. The worklist `[.heap 0]`
owns addresses 0 and 1 and not 2 (`OwnedReach.within`), although no `Reaches` step enters an
array. The release frees the array and then its element (`released`), and every run of the
release and every `lean_dec` of the array keep address 2 (`SynchronousRelease.keepsUnowned`,
`ReferenceDecrement.keepsUnowned`). The decrement of an exclusive constructor with a known object
field releases the field and keeps an unrelated address (`pair_kept`). These are examples; the
theorems hold for every state, worklist and object kind.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Runtime.OwnedRelease

/-- An array at address 0 holding the constructor at address 1, and a constructor at 2. -/
def start : State where
  locals := fun _ => none
  heap := fun address =>
    if address = 0 then
      some ⟨⟨.singleThreaded 1, SpecialTag.array.encode, 0⟩, .array 1 1 [.heap 1]⟩
    else if address = 1 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else if address = 2 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 3

/-- The array owns its element. -/
theorem element : OwnedReach start.heap [.heap 0] 1 :=
  .child (ReachesWith.ownedReach (state := start) (.root (List.mem_singleton_self _))) rfl rfl
    (List.mem_singleton_self _)

/-- The array does not own address 2. -/
theorem unowned : ¬ OwnedReach start.heap [.heap 0] 2 := by
  intro owns
  have held := owns.within (held := fun address => address = 0 ∨ address = 1)
    (fun address member => by simp at member; exact .inl member)
    (by
      intro holder address object values holds lookup children member
      rcases holds with rfl | rfl
      · rw [show start.heap 0 = some ⟨⟨.singleThreaded 1, SpecialTag.array.encode, 0⟩,
          .array 1 1 [.heap 1]⟩ from rfl] at lookup
        cases lookup
        cases children
        exact .inr (by simpa using member)
      · rw [show start.heap 1 = some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
          from rfl] at lookup
        cases lookup
        cases children
        cases member)
  simp at held

/-- The release frees the array, then its element. -/
theorem released :
    SynchronousRelease [.heap 0] start [] ((start.eraseObject 0).eraseObject 1) :=
  .tail (.final rfl .singleThreaded rfl) (.tail (.final rfl .singleThreaded rfl) (.refl _ _))

/-- Every run of the release keeps address 2. -/
theorem kept {final : State} (release : SynchronousRelease [.heap 0] start [] final) :
    final.heap 2 = start.heap 2 :=
  (release.keepsUnowned unowned).1

/-- The `lean_dec` of the array frees it and its element and keeps address 2. -/
theorem decremented :
    ((start.eraseObject 0).eraseObject 1).heap 2 = start.heap 2 :=
  (ReferenceDecrement.genericHeap (check := false) rfl released).keepsUnowned unowned

example : ((start.eraseObject 0).eraseObject 1).heap 1 = none := rfl

/-- A constructor at address 0 whose one field is the constructor at 1, and a constructor at 2. -/
def pair : State where
  locals := fun _ => none
  heap := fun address =>
    if address = 0 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [.heap 1] [] []⟩
    else if address = 1 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else if address = 2 then some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
    else none
  next := 3

/-- The constructor does not own address 2. -/
theorem pair_unowned : ¬ OwnedReach pair.heap [.heap 0] 2 := by
  intro owns
  have held := owns.within (held := fun address => address = 0 ∨ address = 1)
    (fun address member => by simp at member; exact .inl member)
    (by
      intro holder address object values holds lookup children member
      rcases holds with rfl | rfl
      · rw [show pair.heap 0 = some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [.heap 1] [] []⟩
          from rfl] at lookup
        cases lookup
        cases children
        exact .inr (by simpa using member)
      · rw [show pair.heap 1 = some ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
          from rfl] at lookup
        cases lookup
        cases children
        cases member)
  simp at held

/-- The decrement of the exclusive constructor with one known object field releases the field
(`ConstructorReleaseFields`), frees the constructor and keeps address 2. -/
theorem pair_kept {final : State}
    (step : ReferenceDecrement (.heap 0) 1 false false (some 1) pair final) :
    final.heap 2 = pair.heap 2 :=
  step.keepsUnowned pair_unowned

example : ReferenceDecrement (.heap 0) 1 false false (some 1) pair
    (((pair.eraseObject 1).replaceObject 0 (HeapObject.withObjectField
      ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [.heap 1] [] []⟩ 0 Value.erased)).eraseObject 0) :=
  .knownExclusive rfl rfl rfl rfl (Nat.le_refl 1)
    (.succ (.intro rfl rfl rfl (.tail (.final rfl .singleThreaded rfl) (.refl _ _)) rfl rfl rfl)
      (.zero _ _ _))

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms element unowned released kept decremented pair_unowned pair_kept

end CertiLeanTest.Runtime.OwnedRelease

end

section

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

end

section

/-!
# The deletion worklist in any order on a two-object heap

The heap holds a constructor of count 1 at address 0 whose one object field names a constructor
without fields at address 1. With the child at count 2 and the worklist `[.heap 0, .heap 1]`,
`anyOrder` decrements the child first, as `lean_del_core` does while it reads the fields of the
object it frees, then frees the parent and the child; `depthFirst` is the run of
`SynchronousRelease`, which frees the parent first. `SynchronousRelease.final_unique` and
`SynchronousReleaseAny.synchronousRelease` show that the two runs end in the same state. With the
child at count 1 and the worklist `[.tagged 7, .heap 0]`, `anyOrderTagged` frees the parent and
its child before the tagged item, and `SynchronousReleaseAny.synchronousRelease` gives the
depth-first run to the same state. These are single examples; the theorems hold for every
worklist and state.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Runtime.ReleaseOrder

/-- A constructor of count `count` with the object fields `fields`. -/
def object (count : Nat) (fields : List Value) : HeapObject where
  header := { references := .singleThreaded count, tag := 0, other := fields.length }
  payload := .constructor fields [] []

/-- The parent at address 0, of count 1, names the child at address 1, of count `count`. -/
def start (count : Nat) : State where
  locals := fun _ => none
  heap := (Heap.empty.insert 0 (object 1 [.heap 1])).insert 1 (object count [])
  next := 2

/-- The parent freed first, then the child decremented and freed. -/
theorem depthFirst :
    SynchronousRelease [.heap 0, .heap 1] (start 2) []
      ((((start 2).eraseObject 0).replaceObject 1 (object 1 [])).eraseObject 1) :=
  .tail (.final rfl .singleThreaded rfl) <|
    .tail (.nonfinal rfl rfl) <|
      .tail (.final rfl .singleThreaded rfl) (.refl _ _)

/-- The child decremented first, then the parent and the child freed. -/
theorem anyOrder :
    SynchronousReleaseAny [.heap 0, .heap 1] (start 2) []
      ((((start 2).replaceObject 1 (object 1 [])).eraseObject 0).eraseObject 1) :=
  .tail (.step (.swap _ _ _) (.nonfinal rfl rfl)) <|
    .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) <|
      .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) (.refl _ _)

/-- Both orders end in the same state. -/
example :
    (((start 2).eraseObject 0).replaceObject 1 (object 1 [])).eraseObject 1 =
      (((start 2).replaceObject 1 (object 1 [])).eraseObject 0).eraseObject 1 :=
  depthFirst.final_unique anyOrder.synchronousRelease

/-- The parent and its child freed before the tagged item that precedes them. -/
theorem anyOrderTagged :
    SynchronousReleaseAny [.tagged 7, .heap 0] (start 1) []
      (((start 1).eraseObject 0).eraseObject 1) :=
  .tail (.step (.swap _ _ _) (.final rfl .singleThreaded rfl)) <|
    .tail (.step (.refl _) (.final rfl .singleThreaded rfl)) <|
      .tail (.step (.refl _) (.tagged _ _ _)) (.refl _ _)

/-- The depth-first run to the same state exists. -/
example :
    SynchronousRelease [.tagged 7, .heap 0] (start 1) []
      (((start 1).eraseObject 0).eraseObject 1) :=
  anyOrderTagged.synchronousRelease

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms SynchronousReleaseAny.synchronousRelease SynchronousRelease.synchronousReleaseAny
  SynchronousReleaseAny.final_unique SynchronousRelease.final_unique SynchronousReleaseAny.perm
  SynchronousReleaseAnyStep.diamond

end CertiLeanTest.Runtime.ReleaseOrder

end
