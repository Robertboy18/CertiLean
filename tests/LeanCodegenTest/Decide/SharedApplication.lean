/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.ClosureApplication.Shared
import LeanCodegen.Source.Model

/-!
# The saturating closure application of the source model

The tests use one closure: the closure `pap f #[lean_box(3)]` of arity two, allocated in the
empty state (`State.allocateClosure`, count one). It is applied under the call relation
`boxZero`, which returns `lean_box(0)` and leaves the state as it is.

* `exclusive_of_alloc`: with the count one, `saturatingApplyClosure` takes the exclusive rule
  and erases the closure.
* `not_shared_of_alloc`: with the count one, the shared rule has no transition.
* `shared_of_inc`: after one `inc` of the closure, the shared rule holds. This is the order in
  `Bool.instDecidableForallOfDecidablePred._redArg`, where `inc inst` comes before
  `inst _x.2`. The count is two at the application. The increment of the tagged fixed argument
  changes nothing. After the release, the count is one again.
* `overApplication_open`: the missing witness. The application to two arguments over-saturates
  the closure, and `saturatingApplyClosure` has no transition for it (`lean_apply_2` past the
  arity is not modeled).
* `applyLet_runs`: in the source model of `EndToEnd.EntryCountedRefinesWith` at the closure
  applications `saturatingApplyClosure boxZero` (`Primitives.withApplyClosure`), at every arity
  table, the body `let y := f a; return y` runs through the application of the closure, so the
  claim at these applications is not the vacuous `EndToEnd.EntryCountedRefines`, whose source
  model has no run through a closure application.

These are examples of the definitions, not facts about every program.
-/

namespace LeanCodegen.Tactic.DecideTests.SharedApplication

open Lean LeanCodegen.Runtime

/-- The call relation of the tests: every call returns `lean_box(0)` and leaves the state as it
is. -/
def boxZero (_ : Name) (_ : List Value) (state state' : State) (result : Value) : Prop :=
  state' = state ∧ result = .tagged 0

/-- The empty state after the allocation of the closure `pap f #[lean_box(3)]` of arity two at
address 0. -/
abbrev allocated : State := (State.empty.allocateClosure `f 2 [.tagged 3]).1

/-- The closure object at address 0 of `allocated`. -/
theorem allocated_lookup :
    allocated.heap 0 = some (HeapObject.initialClosure `f 2 [.tagged 3]) :=
  State.allocateClosure_lookup _ _ _ _

/-- With the count one, the saturating application of the closure to `lean_box(1)` takes the
exclusive rule: the callee runs and the closure is erased. -/
theorem exclusive_of_alloc :
    saturatingApplyClosure boxZero (.heap 0) [.tagged 1] allocated (allocated.eraseObject 0)
      (.tagged 0) :=
  .inl ⟨0, _, `f, [.tagged 3], allocated, rfl, allocated_lookup, rfl, rfl, by decide, by decide,
    ⟨rfl, rfl⟩, rfl⟩

/--
info: 'LeanCodegen.Tactic.DecideTests.SharedApplication.exclusive_of_alloc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms exclusive_of_alloc

/-- With the count one, the shared rule has no transition. -/
theorem not_shared_of_alloc {state' : State} {result : Value} :
    ¬ sharedApplyClosure boxZero (.heap 0) [.tagged 1] allocated state' result := by
  rintro ⟨address, object, _, _, _, _, haddress, hlookup, hcount, -⟩
  cases haddress
  rw [allocated_lookup] at hlookup
  cases hlookup
  exact hcount rfl

/--
info: 'LeanCodegen.Tactic.DecideTests.SharedApplication.not_shared_of_alloc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms not_shared_of_alloc

/-- After one `inc` of the closure (count two), its application to `lean_box(1)` is shared: the
increment of the fixed argument `lean_box(3)` changes nothing, the callee runs, and the release
leaves the closure with the count one. -/
theorem shared_of_inc :
    ∃ counted final,
      Increment (.heap 0) 1 true false allocated counted ∧
        sharedApplyClosure boxZero (.heap 0) [.tagged 1] counted final (.tagged 0) ∧
          final.heap 0 = some (HeapObject.initialClosure `f 2 [.tagged 3]) := by
  let closure := HeapObject.initialClosure `f 2 [.tagged 3]
  let counted := allocated.replaceObject 0 (closure.withReferences (.singleThreaded 2))
  have lookup : counted.heap 0 = some (closure.withReferences (.singleThreaded 2)) := rfl
  refine ⟨counted, counted.replaceObject 0
      ((closure.withReferences (.singleThreaded 2)).withReferences (.singleThreaded 1)),
    .heap allocated_lookup, ⟨0, _, `f, [.tagged 3], counted, counted, rfl, lookup, nofun, rfl,
      by decide, by decide, .cons (.taggedChecked 3 1 _) (.nil _), ⟨rfl, rfl⟩,
      ReferenceDecrement.nonfinal lookup rfl⟩, rfl⟩

/--
info: 'LeanCodegen.Tactic.DecideTests.SharedApplication.shared_of_inc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms shared_of_inc

/-- The missing witness: the application of the closure (arity two, one fixed argument) to two
arguments over-saturates it and has no transition. -/
theorem overApplication_open {state' : State} {result : Value} :
    ¬ saturatingApplyClosure boxZero (.heap 0) [.tagged 1, .tagged 1] allocated state' result := by
  rintro (⟨address, object, function, fixedArgs, _, haddress, hlookup, -, hpayload, -⟩ |
      ⟨address, object, function, fixedArgs, _, _, haddress, hlookup, -, hpayload, -⟩) <;>
  · cases haddress
    rw [allocated_lookup] at hlookup
    cases hlookup
    simp only [HeapObject.initialClosure, Payload.closure.injEq] at hpayload
    obtain ⟨-, hlength, rfl⟩ := hpayload
    simp at hlength

/--
info: 'LeanCodegen.Tactic.DecideTests.SharedApplication.overApplication_open' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms overApplication_open

/-- `allocated` with `f` bound to the closure at address 0 and `a` to `lean_box(1)`. -/
abbrev bound : State := (allocated.write ⟨`f⟩ (.heap 0)).write ⟨`a⟩ (.tagged 1)

open Lean.Compiler.LCNF in
/-- In the source model of `EndToEnd.EntryCountedRefinesWith` at the arities `globals` and the closure
applications `saturatingApplyClosure boxZero`, the body `let y := f a; return y` runs from
`bound`: the application takes the exclusive rule, erases the closure and binds `y` to
`lean_box(0)`, which the body returns. -/
theorem applyLet_runs (globals : GlobalInfo) :
    LeanCodegen.Exec
      (model ((Source.Model.prims.withPartialApply globals).withApplyClosure
        (saturatingApplyClosure boxZero)))
      .empty bound (.let ⟨⟨`y⟩, `y, .const ``Nat [], .fvar ⟨`f⟩ #[.fvar ⟨`a⟩]⟩ (.return ⟨`y⟩))
      (.returned (.tagged 0) ((bound.eraseObject 0).write ⟨`y⟩ (.tagged 0))) :=
  .letStep
    (.closureApply rfl (.cons (.fvar rfl) .nil)
      (.inl ⟨0, _, `f, [.tagged 3], bound, rfl, allocated_lookup, rfl, rfl, Nat.one_pos,
        Nat.le_of_ble_eq_true rfl, ⟨rfl, rfl⟩, rfl⟩))
    (.return rfl)

/--
info: 'LeanCodegen.Tactic.DecideTests.SharedApplication.applyLet_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms applyLet_runs

end LeanCodegen.Tactic.DecideTests.SharedApplication
