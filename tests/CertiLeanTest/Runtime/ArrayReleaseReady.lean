/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.ReleaseRun
import CertiLean.Tactic.Axioms

/-!
# An array is release-ready once arrays join the cascade

The heap holds an array of count 1 at address 0 whose one element is a constructor of count 1
without fields at address 1. With arrays in the cascade (`arrays = true`) the worklist
`[.heap 0]` reaches both objects (`reached`, through `ReachesWith.arrayElement`) and is
`ReleaseReady` (`ready`): the array's count covers the worklist, and the element's count covers
the array's one reference to it. After the final release of the array its element alone is the
worklist, still `ReleaseReady` (`afterArray`, by `ReleaseReady.final` at an array). Without
arrays in the cascade the same worklist is not `ReleaseReady` (`not_ready`). These are
examples; the lemmas they use hold for every state, worklist and value of the flags.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Runtime.ArrayReleaseReady

/-- An array of count 1 holding a reference to address 1. -/
def array : HeapObject := ⟨⟨.singleThreaded 1, SpecialTag.array.encode, 0⟩, .array 1 1 [.heap 1]⟩

/-- A constructor of count 1 without fields. -/
def leaf : HeapObject := ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩

/-- The array at address 0 and the constructor at address 1. -/
def start : State where
  locals := fun _ => none
  heap := fun address => if address = 0 then some array else if address = 1 then some leaf else none
  next := 2

/-- Address 0 holds the array. -/
theorem heap_zero : start.heap 0 = some array := rfl

/-- Address 1 holds the constructor. -/
theorem heap_one : start.heap 1 = some leaf := rfl

/-- The worklist `[.heap 0]` reaches address 0 and, through the array element, address 1. -/
theorem reached {address : Address} (reaches : ReachesWith true start [.heap 0] address) :
    address = 0 ∨ address = 1 := by
  induction reaches with
  | root member => exact .inl (by simpa using member)
  | field _ lookup _ payload member holder =>
    rcases holder with rfl | rfl
    · rw [heap_zero] at lookup
      cases lookup
      cases payload
    · rw [heap_one] at lookup
      cases lookup
      cases payload
      cases member
  | closureField _ lookup _ payload _ holder =>
    rcases holder with rfl | rfl
    · rw [heap_zero] at lookup
      cases lookup
      cases payload
    · rw [heap_one] at lookup
      cases lookup
      cases payload
  | arrayElement _ _ lookup _ payload member holder =>
    rcases holder with rfl | rfl
    · rw [heap_zero] at lookup
      cases lookup
      cases payload
      exact .inr (by simpa using member)
    · rw [heap_one] at lookup
      cases lookup
      cases payload

/-- With arrays in the cascade the worklist `[.heap 0]` is `ReleaseReady`. -/
theorem ready : ReleaseReady start [.heap 0] false false false true := by
  intro address reaches
  rcases reached reaches with rfl | rfl
  · exact ⟨_, rfl, .inr (.inr ⟨1, rfl,
      .inr (.inr (.inr (.inr ⟨rfl, 1, 1, [.heap 1], rfl, by decide⟩))), by decide⟩)⟩
  · exact ⟨_, rfl, .inr (.inr ⟨1, rfl, .inl ⟨[], [], [], rfl⟩, by decide⟩)⟩

/-- After the final release of the array, the worklist of its element is `ReleaseReady`. -/
theorem afterArray : ReleaseReady (start.eraseObject 0) ([.heap 1] ++ []) false false false true :=
  ready.final heap_zero (fun address object lookup => by
      show address < 2
      by_cases zero : address = 0
      · subst zero
        decide
      · by_cases one : address = 1
        · subst one
          decide
        · simp [start, zero, one] at lookup)
    .singleThreaded rfl

/-- Without arrays in the cascade the worklist `[.heap 0]` is not `ReleaseReady`. -/
theorem not_ready : ¬ ReleaseReady start [.heap 0] := by
  intro ready
  obtain ⟨object, lookup, counted⟩ := ready 0 (.root (List.mem_singleton_self _))
  rw [heap_zero] at lookup
  cases lookup
  rcases counted with uncounted | stuck |
      ⟨_, _, ⟨_, _, _, payload⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩, _⟩
  · cases uncounted
  · cases stuck
  · cases payload

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms reached ready afterArray not_ready

end CertiLeanTest.Runtime.ArrayReleaseReady
