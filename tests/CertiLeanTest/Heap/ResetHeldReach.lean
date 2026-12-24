/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Reset.HeldSteps

/-!
# A field of an owned local before the reuse switch

`HeldReach`, the premise of `LocatedEntryRelation.countedHeldIncRecursive`, holds at a state in
which the owned local `m` reads a constructor object with one object field and `y` reads that
field, as after `let y := oproj[0] m` (`field_reach`), and it holds for an owned local at every
state (`owned_reach`).
-/

open Lean
open CertiLean.Runtime

namespace CertiLeanTest.Heap.ResetHeldReach

/-- The owned local `m`. -/
def m : FVarId := ⟨`m⟩

/-- The projected local `y`. -/
def y : FVarId := ⟨`y⟩

/-- A constructor object of count 1 with the single object field `.heap 1`. -/
def pair : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 1] [] []

/-- The heap with `pair` at address 0 and no local bound. -/
def base : State where
  locals := fun _ => none
  heap := Heap.empty.insert 0 pair
  next := 2

/-- `base` after `m` is bound to address 0 and `y` to the field of `pair`. -/
def state : State :=
  (base.write m (.heap 0)).write y (.heap 1)

/-- `y` reads the field of the object that the owned local `m` reads. -/
theorem field_reach : CertiLean.CompCert.V318.Concrete.Runtime.HeldReach [m] y state :=
  Or.inr ⟨m, List.mem_singleton_self m, 0, pair, [.heap 1], .heap 1, rfl, rfl, rfl, rfl,
    List.mem_singleton_self _⟩

/-- An owned local reaches itself at every state. -/
theorem owned_reach (held : List FVarId) (objectId : FVarId) (member : objectId ∈ held)
    (state : State) : CertiLean.CompCert.V318.Concrete.Runtime.HeldReach held objectId state :=
  Or.inl member

end CertiLeanTest.Heap.ResetHeldReach
