/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.Check
import CertiLean.Tactic.Axioms

/-!
# One object passed to two owned parameters of a covered call

A caller may pass one heap object to two owned parameters of a callee, after an increment that
gives it a second reference. The covered call outcome `CoveredCall` (`Heap/CoveredRun.lean`)
assumes `Entry (ownedArguments flags values ++ frame) state state`, whose `State.Covers` counts
the owned arguments with their multiplicity against the count of each object, so it admits this
call when the count is at least the number of owned roots at the object:

* `aliased_entry`: in the state `pairState 2`, whose heap holds one constructor object without
  fields at address 0 with count 2, the owned arguments of a call with two owned parameters on
  that object twice are at `Entry` (one example).
* `aliased_not_entry`: at count 1 they are not, since the two owned roots exceed the count.
* `aliasedCode_checked`: the body `inc p.1; let _x.2 := g p.1 p.1; return _x.2` passes
  `checkCoveredBody` on the owned local `p.1` within the budget 1, at a call check that gives the
  call two owned parameters on `p.1`: the `inc` adds a second copy of `p.1` to the owned locals and
  the call consumes both (`consumeOwned`), in every direct context, by one kernel evaluation.
  The call check is a stand-in, so this tests the bookkeeping of the check (one example);
  `checkCoveredBody_sound` gives `CoveredRunReady` only for call checks that are
  `CoveredCallsChecked`.
* `aliasedCall_rejected`: without the `inc`, the call consumes `p.1` twice from one copy, and
  the check fails.

The top-level placement of arguments by a heap image (`ImageArguments`) gives every object the
count 1, so the claim `CoveredModule.returning_of_imageArguments` asks the owned arguments to share
no object (`ImageUnshared`); the calls inside a covered module do not.
-/

namespace CertiLeanTest.Heap.AliasedCovered

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A constructor object without fields, with tag 0 and the single-threaded count `references`. -/
def cell (references : Nat) : HeapObject where
  header := { references := .singleThreaded references, tag := 0, other := 0 }
  payload := .constructor [] [] []

/-- The state without locals whose heap holds `cell references` at address 0 alone. -/
def pairState (references : Nat) : Runtime.State where
  locals := fun _ => none
  heap := Heap.empty.insert 0 (cell references)
  next := 1

/-- The owned arguments of a call of a callee with two owned parameters on the object at address
0 twice. -/
abbrev aliasedArguments : List Runtime.Value := ownedArguments [false, false] [.heap 0, .heap 0]

theorem aliasedArguments_eq : aliasedArguments = [.heap 0, .heap 0] := rfl

theorem pairState_heap_eq {references address : Nat} {object : HeapObject}
    (lookup : (pairState references).heap address = some object) :
    address = 0 ∧ object = cell references := by
  by_cases zero : address = 0
  · subst zero
    simp only [pairState, Heap.insert_self, Option.some.injEq] at lookup
    exact ⟨rfl, lookup.symm⟩
  · simp [pairState, Heap.insert, Heap.empty, zero] at lookup

/-- **One object at two owned roots is at `Entry` when its count is 2.** -/
theorem aliased_entry : Entry (aliasedArguments ++ []) (pairState 2) (pairState 2) := by
  refine Entry.refl ?_ ?_ ?_
  · intro address object lookup
    obtain ⟨rfl, -⟩ := pairState_heap_eq lookup
    decide
  · intro address object references lookup count
    obtain ⟨rfl, rfl⟩ := pairState_heap_eq lookup
    cases count
    decide
  · intro address member
    rw [aliasedArguments_eq, List.append_nil] at member
    have : address = 0 := by simpa using member
    subst this
    rfl

/-- At count 1 the two owned roots at the object exceed its count: no `Entry`. -/
theorem aliased_not_entry : ¬ Entry (aliasedArguments ++ []) (pairState 1) (pairState 1) := by
  intro entry
  have covers := entry.covers 0 (cell 1) 1 rfl rfl
  revert covers
  decide

/-- The local `p.1`. -/
abbrev pId : FVarId := uniqFVarId 1

/-- The call `let _x.2 := g p.1 p.1`. -/
abbrev callLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := .num `_x 2
  type := .const `obj []
  value := .fap `g #[.fvar pId, .fvar pId]

/-- A call check that gives every call two owned parameters on `p.1` and the cost 0. -/
abbrev aliasedCall : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat) :=
  fun _ _ => some ([false, false], [pId, pId], 0)

/-- The body `inc p.1; let _x.2 := g p.1 p.1; return _x.2`. -/
abbrev aliasedCode : Code .impure :=
  .inc pId 1 true false (.let callLet (.return callLet.fvarId))

/-- The `inc` gives `p.1` a second owned copy, and the call consumes both. -/
theorem aliasedCode_checked (context : EmitC.Direct.Context) :
    checkCoveredBody context aliasedCall 3 1 [pId] aliasedCode = true := by
  rfl

/-- Without the `inc`, one owned copy of `p.1` cannot pay for two owned parameters. -/
theorem aliasedCall_rejected (context : EmitC.Direct.Context) :
    checkCoveredBody context aliasedCall 2 0 [pId] (.let callLet (.return callLet.fvarId)) =
      false := by
  rfl

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms aliased_entry aliased_not_entry aliasedCode_checked aliasedCall_rejected

end CertiLeanTest.Heap.AliasedCovered
