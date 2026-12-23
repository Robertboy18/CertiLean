/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.ReleaseOrder
import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Tactic.Axioms

/-!
# The callee sees the closure already released

Lean 4.37's `lean_apply_n` releases the closure before it calls the function of the closure. A
callee can observe this with `isShared`. In the state `start`, the closure at address 1 has the
count 2 and captures the object at address 0 of count 1. It is applied to itself: one of its two
references is the closure being applied, the other one is the argument. The callee `probe` drops the
argument and then tests `isShared` on the captured object.

* `start_applies`: the application has an execution, and the test answers `0` (exclusive). The
  release before the call leaves the closure with the count 1, so the drop in the callee frees it
  and gives back its reference to the captured object.
* `start_exclusive`: `0` is the only answer of `MatchedApplyClosure` there.
* `callFirst_shared`: the steps in the other order, the call before the release, answer `1`
  (shared): the drop in the callee only lowers the count of the closure from 2 to 1.
* `lastThreadShared_open`: an application of a thread-shared closure with one reference left is not
  in `MatchedApplyClosure`. This is the count that the claims leave out.

These are examples at one state, not facts about every program.
-/

namespace CertiLeanTest.Closure.ReleaseOrder

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The callee: it takes the captured object and the argument, releases the argument, and returns
the `isShared` test of the captured object. -/
def probe (_ : Name) (arguments : List Value) (state later : State) (result : Value) : Prop :=
  ∃ captured argument, arguments = [captured, argument] ∧
    SynchronousRelease [argument] state [] later ∧ IsShared captured later later result

/-- The captured object, without fields, of the count `count`. -/
abbrev captured (count : Nat) : HeapObject :=
  ⟨⟨.singleThreaded count, 0, 0⟩, .constructor [] [] []⟩

/-- The closure of `probe` that captures the object at address 0. -/
abbrev closure (references : RefCount) : HeapObject :=
  (HeapObject.initialClosure `probe 2 [.heap 0]).withReferences references

/-- The captured object at address 0 and the closure at address 1. -/
abbrev holding (count : Nat) (references : RefCount) : State where
  locals := fun _ => none
  heap := (Heap.empty.insert 0 (captured count)).insert 1 (closure references)
  next := 2

/-- The closure has two references, the captured object one. -/
abbrev start : State := holding 1 (.singleThreaded 2)

/-- The state from which the callee runs: the captured object has gained a reference, the closure
has lost one. -/
abbrev entered : State :=
  (start.replaceObject 0 ((captured 1).withReferences (.singleThreaded 2))).replaceObject 1
    ((closure (.singleThreaded 2)).withReferences (.singleThreaded 1))

/-- The release in the callee frees the closure, which releases the captured object. -/
abbrev dropped : State :=
  (entered.eraseObject 1).replaceObject 0
    (((captured 1).withReferences (.singleThreaded 2)).withReferences (.singleThreaded 1))

/-- The increment of the captured object. -/
theorem increments :
    Increments [.heap 0] start
      (start.replaceObject 0 ((captured 1).withReferences (.singleThreaded 2))) :=
  .cons (.heap rfl) (.nil _)

/-- The release of the closure before the call lowers its count. -/
theorem released :
    SynchronousRelease [.heap 1]
      (start.replaceObject 0 ((captured 1).withReferences (.singleThreaded 2))) [] entered :=
  .tail (.nonfinal rfl rfl) (.refl _ _)

/-- The release of the argument in the callee frees the closure. -/
theorem argumentReleased : SynchronousRelease [.heap 1] entered [] dropped :=
  .tail (.final rfl .singleThreaded rfl) (.tail (.nonfinal rfl rfl) (.refl _ _))

/-- The captured object has one reference after the drop. -/
theorem droppedFlag : IsShared (.heap 0) dropped dropped (.scalar (.uint8 0)) :=
  .heap (object := ((captured 1).withReferences (.singleThreaded 2)).withReferences
    (.singleThreaded 1)) rfl

/-- The captured object has two references while the closure is allocated. -/
theorem enteredFlag : IsShared (.heap 0) entered entered (.scalar (.uint8 1)) :=
  .heap (object := (captured 1).withReferences (.singleThreaded 2)) rfl

/-- **The captured object is exclusive in the callee after its drop.** -/
theorem start_applies :
    MatchedApplyClosure probe (.heap 1) [.heap 1] start dropped (.scalar (.uint8 0)) :=
  .inr ⟨⟨1, _, `probe, [.heap 0], _, entered, rfl, rfl, nofun, rfl, by decide, by decide,
      increments, released, _, _, rfl, argumentReleased, droppedFlag⟩,
    fun _ _ same found => by cases same; cases found; rfl⟩

/-- **`0` is the only answer.** -/
theorem start_exclusive {later : State} {result : Value}
    (applied : MatchedApplyClosure probe (.heap 1) [.heap 1] start later result) :
    result = .scalar (.uint8 0) := by
  rcases applied with ⟨_, _, _, _, same, found, one, -⟩ |
    ⟨⟨_, _, _, _, _, _, same, found, -, payload, -, -, steps, release, call⟩, -⟩
  · cases same
    cases found
    cases one
  · cases same
    cases found
    obtain ⟨rfl, -, rfl⟩ := Payload.closure.inj
      (show Payload.closure `probe 2 [.heap 0] = _ from payload)
    cases steps with
    | cons first rest =>
      cases rest
      cases first with
      | heap held =>
        cases held
        cases release.final_unique released
        obtain ⟨_, _, same, drop, shared⟩ := call
        cases same
        cases drop.final_unique argumentReleased
        cases shared with
        | heap found => cases found; rfl

/-- **The other order answers differently.** When the callee runs before the release of the closure,
its drop of the argument leaves the closure allocated, so the captured object keeps two references
and `isShared` answers `1`. -/
theorem callFirst_shared :
    probe `probe [.heap 0, .heap 1]
      (start.replaceObject 0 ((captured 1).withReferences (.singleThreaded 2))) entered
      (.scalar (.uint8 1)) :=
  ⟨_, _, rfl, released, enteredFlag⟩

/-- **The count that the claims leave out.** No application of a thread-shared closure with one
reference left is matched, for every call relation. -/
theorem lastThreadShared_open {call : Name → List Value → State → State → Value → Prop}
    {arguments : List Value} {later : State} {result : Value} :
    ¬ MatchedApplyClosure call (.heap 1) arguments (holding 1 (.multiThreaded 1)) later result := by
  rintro (⟨_, _, _, _, same, found, one, -⟩ | ⟨-, nonfinal⟩)
  · cases same
    cases found
    cases one
  · exact absurd (nonfinal 1 _ rfl rfl) (by decide)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms start_applies start_exclusive callFirst_shared lastThreadShared_open

end CertiLeanTest.Closure.ReleaseOrder
