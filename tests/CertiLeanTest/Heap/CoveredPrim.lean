/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.Prim

/-!
# Tests for the modeled externs on the covered fact with big-number leaves

Instances of the premises of `Source.Model.Prim.leafCovered`:

* `leafCovered_empty`: the empty state is `LeafCovered` with no tokens.
* `natAdd_big`: from every `LeafCovered` state, `Nat.add` of two tagged numbers whose sum is not
  small is a `Prim` step that allocates a big number; the state after it is not
  `State.CascadeHeap` (the heap condition of the covered fact), and it is `LeafCovered` with the
  result in front of the tokens (`Source.Model.Prim.leafCovered`, whose room premise holds since
  no argument is a heap value).
* `natAdd_big_empty`: its instance at the empty state.
* `natAdd_big_write`: `Source.Model.Prim.leafCovered_write` at that instance, with the result
  bound to an owned local.
* `move_tagged`: `LeafCovered.move` from a local `x` holding a tagged value to a local `y`.
-/
namespace CertiLeanTest.Heap.CoveredPrim

open CertiLean CertiLean.Runtime CertiLean.Source.Model

/-- The empty state is `LeafCovered` with no tokens. -/
theorem leafCovered_empty : LeafCovered [] State.empty :=
  ⟨⟨Source.Ownership.Invariant.Rel.refl _, fun _ _ h => by simp [State.empty, Heap.empty] at h,
      fun _ _ _ h => by simp [State.empty, Heap.empty] at h, fun _ h => by simp at h⟩,
    fun _ _ h => by simp [State.empty, Heap.empty] at h,
    fun _ _ h => by simp [State.empty, Heap.empty] at h⟩

/-- From every `LeafCovered` state, `Nat.add (2 ^ 62) (2 ^ 62)` on tagged arguments allocates a big
number: the state after it is not `State.CascadeHeap`, and it is `LeafCovered` with the result in
front of the tokens. -/
theorem natAdd_big {tokens : List Value} {s : State} (holds : LeafCovered tokens s) :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] s s' r ∧ ¬ s'.CascadeHeap ∧
      LeafCovered (r :: tokens) s' := by
  have step : Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] s
      (s.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).1
      (s.allocate (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62))).2 :=
    .natAdd (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.natMPZ (by decide))
  refine ⟨_, _, step, fun cascade => ?_, ?_⟩
  · rcases cascade s.next (HeapObject.initialMPZ (2 ^ 62 + 2 ^ 62)) (by simp [State.allocate]) with
      uncounted | ⟨_, _, _, _, _, payload⟩
    · simp [HeapObject.initialMPZ] at uncounted
    · simp [HeapObject.initialMPZ] at payload
  · rcases step.leafCovered holds (fun _ _ _ h => by simp at h) with done | ⟨_, h⟩
    · exact done
    · simp at h

/-- `natAdd_big` at the empty state. -/
theorem natAdd_big_empty :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] State.empty s' r ∧
      ¬ s'.CascadeHeap ∧ LeafCovered [r] s' :=
  natAdd_big leafCovered_empty

/-- `Source.Model.Prim.leafCovered_write` at `natAdd_big_empty`: binding the big sum to a local
`x` gives `LeafCovered` for the owned local `x`. -/
theorem natAdd_big_write :
    ∃ s' r, Prim ``Nat.add [.tagged (2 ^ 62), .tagged (2 ^ 62)] State.empty s' r ∧
      LeafCovered ((⟨`x⟩ :: ([] : List Lean.FVarId)).filterMap (s'.write ⟨`x⟩ r).read ++ [])
        (s'.write ⟨`x⟩ r) := by
  obtain ⟨s', r, step, -, -⟩ := natAdd_big_empty
  rcases step.leafCovered_write (frame := []) (owned := []) (resultId := ⟨`x⟩) leafCovered_empty
      (fun _ _ _ h => by simp at h) (fun _ h => by simp at h) with done | ⟨_, h⟩
  · exact ⟨s', r, step, done⟩
  · simp at h

/-- `LeafCovered.move` from a local `x` holding a tagged value to a new local `y`. -/
theorem move_tagged :
    LeafCovered (([⟨`y⟩] : List Lean.FVarId).filterMap
        ((State.empty.write ⟨`x⟩ (.tagged 0)).write ⟨`y⟩ (.tagged 0)).read ++ [])
      ((State.empty.write ⟨`x⟩ (.tagged 0)).write ⟨`y⟩ (.tagged 0)) := by
  have base : LeafCovered [.tagged 0] State.empty := leafCovered_empty.cons_persistent fun _ => nofun
  have values : ([⟨`x⟩] : List Lean.FVarId).filterMap (State.empty.write ⟨`x⟩ (.tagged 0)).read =
      [.tagged 0] := by
    simp [State.read_write]
  have holds : LeafCovered (([⟨`x⟩] : List Lean.FVarId).filterMap
      (State.empty.write ⟨`x⟩ (.tagged 0)).read ++ []) (State.empty.write ⟨`x⟩ (.tagged 0)) := by
    rw [values]
    exact ⟨base.1.write _ _, base.2.1.write _ _, base.2.2⟩
  exact holds.move (by simp [State.read_write]) (fun _ h => by simp at h)

end CertiLeanTest.Heap.CoveredPrim
