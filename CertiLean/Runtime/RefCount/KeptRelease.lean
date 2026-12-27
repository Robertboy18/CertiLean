/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.KeptFields

/-!
# The release of an object whose fields are kept

`KeptFields state fields` says that the release of the worklist `fields` from `state` frees
none of the heap objects it names. This module proves that such a release runs to the empty
worklist, and that the release of an object of final count whose children are kept does too:

* `KeptFields.eraseObject`: no kept field names an object of final count, so erasing such an
  object keeps the fields;
* `KeptFields.exists_release`: a worklist of object values whose heap objects are kept is
  released to the empty worklist;
* `SynchronousRelease.exists_of_keptFields`: an object of final count whose children are kept
  object values is released to the empty worklist;
* `PairCell.exists_increment` and `PairCell.exists_release`: at a `PairCell`, the field has a
  checked non-persistent increment, and, when the field count is above 1, the release of the
  pair from `[.heap address]` to the empty worklist exists.
-/

@[expose] public section

namespace CertiLean.Runtime

/--
Erasing an object of final count keeps the fields that are kept at `state`: no kept field
names an object of final count.
-/
theorem KeptFields.eraseObject {state : State} {fields : List Value} {address : Address}
    {object : HeapObject} (kept : KeptFields state fields)
    (lookup : state.heap address = some object) (final : object.header.references.Final) :
    KeptFields (state.eraseObject address) fields := by
  intro candidate member
  obtain ⟨found, foundLookup, counted⟩ := kept candidate member
  have distinct : candidate ≠ address := by
    rintro rfl
    obtain rfl := Option.some.inj (foundLookup.symm.trans lookup)
    have named : 0 < fields.countP (fun value => decide (value = .heap candidate)) :=
      List.countP_pos_iff.mpr ⟨_, member, by simp⟩
    rcases counted with uncounted | stuck | ⟨references, single, below⟩
    · rw [uncounted] at final
      cases final
    · rw [stuck] at final
      cases final
    · rw [single] at final
      cases final
      omega
  exact ⟨found, by simp [State.eraseObject, Heap.erase, distinct, foundLookup], counted⟩

/--
A worklist of object values whose heap objects are kept at `state` is released to the empty
worklist: each step is `SynchronousReleaseStep.tagged`, `uncounted` or `nonfinal`.
-/
theorem KeptFields.exists_release :
    ∀ {fields : List Value} {state : State}, KeptFields state fields →
      allObjectValues fields → ∃ final, SynchronousRelease fields state [] final
  | [], state, _, _ => ⟨state, .refl [] state⟩
  | .tagged payload :: rest, state, kept, objects => by
      obtain ⟨final, release⟩ :=
        KeptFields.exists_release kept.tail (allObjectValues_of_cons _ _ objects)
      exact ⟨final, .tail (.tagged payload rest state) release⟩
  | .heap address :: rest, state, kept, objects => by
      obtain ⟨object, lookup, counted⟩ := kept address List.mem_cons_self
      rcases counted with uncounted | stuck | ⟨references, single, below⟩
      · obtain ⟨final, release⟩ :=
          KeptFields.exists_release kept.tail (allObjectValues_of_cons _ _ objects)
        exact ⟨final, .tail (.uncounted lookup uncounted) release⟩
      · obtain ⟨final, release⟩ :=
          KeptFields.exists_release kept.tail (allObjectValues_of_cons _ _ objects)
        exact ⟨final, .tail (.stuck lookup stuck) release⟩
      · rw [List.countP_cons] at below
        simp only [↓reduceIte, decide_true] at below
        obtain ⟨smaller, rfl⟩ : ∃ smaller, references = smaller + 2 :=
          ⟨references - 2, by omega⟩
        have decrement :
            object.header.references.decrementNonfinal =
              some (.singleThreaded (smaller + 1)) := by
          rw [single]
          rfl
        obtain ⟨final, release⟩ :=
          KeptFields.exists_release (kept.decrementNonfinal lookup decrement)
            (allObjectValues_of_cons _ _ objects)
        exact ⟨final, .tail (.nonfinal lookup decrement) release⟩
  | .scalar _ :: _, _, _, objects => False.elim (objects _ List.mem_cons_self)

/--
An object of final count whose synchronous children are object values kept at `state` is
released from `[.heap address]` to the empty worklist: `SynchronousReleaseStep.final` frees it
and pushes its children, whose release `KeptFields.exists_release` gives.
-/
theorem SynchronousRelease.exists_of_keptFields {state : State} {address : Address}
    {object : HeapObject} {children : List Value}
    (lookup : state.heap address = some object) (final : object.header.references.Final)
    (synchronous : object.payload.synchronousChildren? = some children)
    (kept : KeptFields state children) (objects : allObjectValues children) :
    ∃ released, SynchronousRelease [.heap address] state [] released := by
  obtain ⟨released, release⟩ := (kept.eraseObject lookup final).exists_release objects
  have step := SynchronousReleaseStep.final (rest := []) lookup final synchronous
  rw [List.append_nil] at step
  exact ⟨released, .tail step release⟩

/--
At a `PairCell`, the value that `fieldId` reads has a checked non-persistent increment by one:
it is tagged (`Increment.taggedChecked`) or names an object of the heap (`Increment.heap`).
-/
theorem PairCell.exists_increment {objectId fieldId : Lean.FVarId} {fieldCount : Nat}
    {state : State} {value : Value}
    (cell : PairCell objectId fieldId fieldCount state)
    (read : state.read fieldId = some value) :
    ∃ later, Increment value 1 true false state later := by
  obtain ⟨field, fieldRead, _, _, _, _, _, _, _, _, _, kind⟩ := cell
  obtain rfl : value = field := Option.some.inj (read.symm.trans fieldRead)
  rcases kind with ⟨payload, rfl⟩ | ⟨_, _, rfl, _, fieldLookup, _⟩
  · exact ⟨_, .taggedChecked payload 1 state⟩
  · exact ⟨_, .heap fieldLookup⟩

/--
At a `PairCell` whose field count is above 1, `objectId` reads a heap address `address` with a
release from `[.heap address]` to the empty worklist: the pair, of count 1, is freed and its
fields are kept.
-/
theorem PairCell.exists_release {objectId fieldId : Lean.FVarId} {fieldCount : Nat}
    {state : State}
    (cell : PairCell objectId fieldId fieldCount state)
    (fieldCount_gt : 1 < fieldCount) :
    ∃ address released, state.read objectId = some (.heap address) ∧
      SynchronousRelease [.heap address] state [] released := by
  obtain ⟨field, _, address, object, tag, _, _, objectRead, lookup, single, payload, kind⟩ :=
    id cell
  obtain ⟨found, objectFields, _, _, foundLookup, _, foundPayload, kept, _⟩ :=
    cell.keptFields fieldCount_gt address objectRead
  obtain rfl := Option.some.inj (lookup.symm.trans foundLookup)
  rw [payload] at foundPayload
  cases foundPayload
  have final : object.header.references.Final := by
    rw [single]
    exact .singleThreaded
  have synchronous : object.payload.synchronousChildren? = some [field, .tagged tag] := by
    rw [payload]
    rfl
  have objects : allObjectValues [field, .tagged tag] := by
    intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> trivial
    · trivial
  obtain ⟨released, release⟩ :=
    SynchronousRelease.exists_of_keptFields lookup final synchronous kept objects
  exact ⟨address, released, objectRead, release⟩

end CertiLean.Runtime
