/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.ReleaseReady

/-!
# Keeping the fields of a constructor alive

Three facts about `KeptFields state fields`, the premise that each heap object named in `fields` is
uncounted, stuck, or single-threaded with a count above the number of times `fields` names it:

* `KeptFields.of_heap_eq`: it holds in every state with the same heap.
* `KeptFields.retain`: a non-persistent increment by one of `v` (`Increment v 1 check false s t`)
  takes `KeptFields s fields` to `KeptFields t (fields ++ [v])`, when the object of `v`, if `v` is a
  heap value, is uncounted, stuck, or single-threaded with a positive count. `v` may equal earlier
  fields. A count that reaches `2 ^ 31` becomes stuck. Multi-threaded objects are not covered.
* `ReleaseReady.keptFields`: if `ReleaseReady s roots` holds, the address `parent < s.next` holds a
  constructor with the fields `fields`, and every heap value among `fields` is in `roots`, then
  `KeptFields s fields`, also when fields alias.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A local write between projections leaves the retained multiplicities unchanged. -/
theorem KeptFields.of_heap_eq {s t : State} {fields : List Value}
    (kept : KeptFields s fields) (same : t.heap = s.heap) : KeptFields t fields := by
  unfold KeptFields
  rw [same]
  exact kept

/-- Each nonpersistent increment protects one more occurrence in the release list.
The new field can alias any earlier field. A single-threaded object must be live; an increment
without room saturates it, and uncounted or saturated objects stay as they are. -/
theorem KeptFields.retain {s t : State} {fields : List Value} {v : Value} {check : Bool}
    (kept : KeptFields s fields) (step : Increment v 1 check false s t)
    (live : ∀ a obj, v = .heap a → s.heap a = some obj →
      obj.header.references = .uncounted ∨ obj.header.references = .stuck ∨
        ∃ n, obj.header.references = .singleThreaded n ∧ 0 < n) :
    KeptFields t (fields ++ [v]) := by
  intro a mem
  rw [List.mem_append, List.mem_singleton] at mem
  by_cases hit : Value.heap a = v
  · subst v
    cases step with
    | heap lookup =>
      rename_i obj
      refine ⟨obj.withReferences (obj.header.references.increment 1),
        by simp [State.replaceObject, Heap.insert], ?_⟩
      rcases live a obj rfl lookup with h | h | ⟨n, h, pos⟩
      · exact Or.inl (by simp [HeapObject.withReferences, h, RefCount.increment])
      · exact Or.inr (Or.inl (by simp [HeapObject.withReferences, h, RefCount.increment]))
      by_cases fit : n + 1 < 2 ^ 31
      · have below : fields.countP (fun x => decide (x = .heap a)) < n := by
          by_cases member : Value.heap a ∈ fields
          · obtain ⟨_, found, count⟩ := kept a member
            cases Option.some.inj (found.symm.trans lookup)
            simpa [h] using count
          · have zero : fields.countP (fun x => decide (x = .heap a)) = 0 := by
              apply List.countP_eq_zero.mpr
              intro x hx
              simp only [decide_eq_true_eq]
              exact fun e => member (e ▸ hx)
            simpa only [zero] using pos
        exact Or.inr (Or.inr ⟨n+1, by simp [HeapObject.withReferences, h, RefCount.increment, fit],
          by simpa [List.countP_append] using below⟩)
      · exact Or.inr (Or.inl (by simp [HeapObject.withReferences, h, RefCount.increment, fit]))
  · have same : t.heap a = s.heap a := by
      cases step with
      | taggedChecked => rfl
      | heap =>
        simp only [Value.heap.injEq] at hit
        simp [State.replaceObject, Heap.insert, hit]
    simpa [same, List.countP_append, Ne.symm hit] using kept a (mem.resolve_right hit)

/-- The constructor already accounts for every occurrence of each child in
the heap. One extra root per distinct child therefore suffices to keep them
all alive when releasing the parent, even if several fields alias. -/
theorem ReleaseReady.keptFields {s : State} {roots fields : List Value}
    {closures bigs scalars arrays : Bool} {parent : Address} {obj : HeapObject}
    {words : List UInt64} {bytes : List UInt8}
    (ready : ReleaseReady s roots closures bigs scalars arrays)
    (lookup : s.heap parent = some obj) (below : parent < s.next)
    (payload : obj.payload = .constructor fields words bytes)
    (held : ∀ a, Value.heap a ∈ fields → Value.heap a ∈ roots) :
    KeptFields s fields := by
  intro a member
  have root := held a member
  obtain ⟨child, found, count⟩ := ready a (.root root)
  refine ⟨child, found, count.imp id <| Or.imp id ?_⟩
  rintro ⟨n, single, _, bound⟩
  refine ⟨n, single, ?_⟩
  have parentRefs := State.refsTo_le_heapRefs (arrays := arrays) (thunks := false) (address := a)
    lookup below
  rw [payload] at parentRefs
  change fields.count (.heap a) ≤ s.heapRefs a arrays at parentRefs
  have extra := List.count_pos_iff.mpr root
  have eq : (fun x : Value => decide (x = .heap a)) = (· == Value.heap a) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rw [eq, ← List.count_eq_countP]
  omega

end CertiLean.Runtime
