/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.OwnedRelease
import CertiLean.Tactic.Axioms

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
