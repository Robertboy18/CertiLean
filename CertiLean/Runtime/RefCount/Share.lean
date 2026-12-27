/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# Sharing an object with other threads

A value that another thread can read gets thread-shared counts first: `lean_mark_mt` (Lean 4.37.0
object.cpp:680-742) goes through every object that it reaches from the value over objects of one
thread, and negates their counts. `ShareRun` is this loop on the logical heap, and `Shares` is the
loop from one value.

The loop has no step at an object whose count overflowed (`RefCount.stuck`). The C code treats the
two kinds of such counts differently (a frozen thread-shared count ends the search, an overflowed
count of one thread does not), and the logical count does not tell them apart. So no statement here
is about a run that shares such an object.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The count that `lean_mark_mt` gives an object with a count of one thread: the same number of
references, thread-shared. From `0x60000000` references on it is frozen (`LEAN_RC_STICKY_DROP`, lean.h:672;
object.cpp:697). The other counts stay. -/
def RefCount.share : RefCount → RefCount
  | .singleThreaded n => if n < 0x60000000 then .multiThreaded n else .stuck
  | references => references

theorem RefCount.Live.share {references : RefCount} (live : references.Live) :
    references.share.Live := by
  cases references with
  | singleThreaded n =>
    rw [RefCount.share]
    split
    · exact live
    · trivial
  | uncounted | multiThreaded | stuck => exact live

/-- Only a persistent object has the persistent count after it. -/
theorem RefCount.of_share_uncounted {references : RefCount} (shared : references.share = .uncounted) :
    references = .uncounted := by
  cases references with
  | uncounted => rfl
  | singleThreaded n =>
    rw [RefCount.share] at shared
    split at shared <;> cases shared
  | multiThreaded | stuck => exact shared

/-- An object with the count that `lean_mark_mt` gives it. -/
def HeapObject.share (object : HeapObject) : HeapObject :=
  object.withReferences object.header.references.share

/-- The values that `lean_mark_mt` visits after an object (object.cpp:698-740): the ones that a release
drops (for a thunk the closure before the value), the value of a finished task, and the task of a
promise. An unfinished task never has a count of one thread (`alloc_task`, object.cpp:1190), and the
kinds without an entry have none here. -/
def Payload.sharedChildren? : Payload → Option (List Value)
  | .task (.finished value) => some [value]
  | .promise address => some [.heap address]
  | .thunk value function => some (function.toList ++ value.toList)
  | payload => payload.synchronousChildren?

/-- **The loop of `lean_mark_mt`** from the state `state` with the values of the list still to visit, the
next one first. A child is visited before the values that wait, and the last child of an object
first, as the C code takes the last entry of its buffer. -/
inductive ShareRun : State → List Value → State → Prop
  | done {state : State} : ShareRun state [] state
  /-- A tagged value has no count. -/
  | tagged {state later : State} {payload : Nat} {rest : List Value}
      (next : ShareRun state rest later) : ShareRun state (.tagged payload :: rest) later
  /-- A persistent object and a thread-shared one stay as they are, and so does all below them. -/
  | skip {state later : State} {address : Address} {object : HeapObject} {rest : List Value}
      (found : state.heap address = some object)
      (shared : object.header.references = .uncounted ∨
        ∃ n, object.header.references = .multiThreaded n)
      (next : ShareRun state rest later) : ShareRun state (.heap address :: rest) later
  /-- An object of one thread gets its shared count, and its children are visited. -/
  | mark {state later : State} {address : Address} {object : HeapObject} {n : Nat}
      {children rest : List Value} (found : state.heap address = some object)
      (single : object.header.references = .singleThreaded n)
      (held : object.payload.sharedChildren? = some children)
      (next : ShareRun
        (state.replaceObject address object.share)
        (children.reverse ++ rest) later) :
      ShareRun state (.heap address :: rest) later

/-- `later` is `state` after `lean_mark_mt` on `value`. -/
def Shares (value : Value) (state later : State) : Prop := ShareRun state [value] later

/-- The loop has one result. -/
theorem ShareRun.unique {state later later' : State} {values : List Value}
    (left : ShareRun state values later) (right : ShareRun state values later') : later = later' := by
  induction left generalizing later' with
  | done => cases right; rfl
  | tagged _ ih => cases right with | tagged next => exact ih next
  | skip found shared _ ih =>
    cases right with
    | skip _ _ next => exact ih next
    | mark found' single =>
      cases Option.some.inj (found.symm.trans found')
      rw [single] at shared
      exact absurd shared (by simp)
  | mark found single held _ ih =>
    cases right with
    | skip found' shared =>
      cases Option.some.inj (found.symm.trans found')
      rw [single] at shared
      exact absurd shared (by simp)
    | mark found' _ held' next =>
      cases Option.some.inj (found.symm.trans found')
      cases Option.some.inj (held.symm.trans held')
      exact ih next

/-- A shared count is not one of one thread, so an object is marked at most once. -/
theorem RefCount.share_ne_singleThreaded (references : RefCount) (n : Nat) :
    references.share ≠ .singleThreaded n := by
  cases references <;> simp only [RefCount.share] <;> first | (split <;> nofun) | nofun

/-- The loop changes counts only: every address keeps its object up to the count, and the locals and
the next free address stay. -/
theorem ShareRun.keeps {state later : State} {values : List Value} (run : ShareRun state values later) :
    later.next = state.next ∧ (∀ x, later.read x = state.read x) ∧ ∀ address,
      later.heap address = state.heap address ∨ ∃ object n, state.heap address = some object ∧
        object.header.references = .singleThreaded n ∧ later.heap address = some object.share := by
  induction run with
  | done => exact ⟨rfl, fun _ => rfl, fun _ => .inl rfl⟩
  | tagged _ ih | skip _ _ _ ih => exact ih
  | @mark state later address object n children rest found single held next ih =>
    refine ⟨ih.1, ih.2.1, fun other => ?_⟩
    by_cases same : other = address
    · subst same
      rcases ih.2.2 other with kept | ⟨marked, count, there, one, _⟩
      · exact .inr ⟨object, n, found, single, kept.trans (Heap.insert_self ..)⟩
      · cases Option.some.inj ((Heap.insert_self ..).symm.trans there)
        exact absurd one (RefCount.share_ne_singleThreaded _ _)
    · have before : (state.replaceObject address object.share).heap other = state.heap other :=
        Heap.insert_other _ _ _ _ same
      rcases ih.2.2 other with kept | ⟨object', count, there, one, marked⟩
      · exact .inl (kept.trans before)
      · exact .inr ⟨object', count, before.symm.trans there, one, marked⟩

/-- A tagged value is shared without a change. -/
theorem Shares.tagged (payload : Nat) (state : State) : Shares (.tagged payload) state state :=
  ShareRun.tagged .done

end CertiLean.Runtime
