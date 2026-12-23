/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.RefCount.RunKeeps
import CertiLean.Simulation.Concrete.Heap.DeleteReset
import CertiLeanTest.Ownership.ReuseBody
import CertiLeanTest.Ownership.ReuseRun

/-!
# Instances of the deletion facts at the entry of a `resetjp`

* `resetCode_deleteLive`: `Exec.resetSwitch_deleteLive` on `resetCode_exec`
  (`tests/CertiLeanTest/Ownership/ReuseRun.lean`), keeping the field `.heap 1`: the counted run
  of `resetCode` from `twoCell` enters `resetJoin` at a state where `DeleteLive t` holds, `t` naming
  `outerCell` (count 1, a constructor) at address 0.
* `entry_delete_relOutside`: `Exec.delete_relOutside` on the entry states of the reuse switch
  (`countedEntry`, `logicalEntry` and `entry_relOutside` of
  `tests/CertiLeanTest/Ownership/ReuseBody.lean`): the counted run of `del t; unreachable`
  erases `oldCell` at 0, the logical run keeps `logicalEntry`, and the states after the deletion
  are related outside the names of `t`, `f` and `a`.
* `entry_delete_withCall`: `Exec.keeps` at its first premise, that every deletion keeps the
  invariant, on that counted run of `del t; unreachable` from `countedEntry`, at the invariant and
  the relation that always hold: the run is a run under every call relation that contains the
  calls of the runtime model.
* `resetCode_fast_selection`: `resetSwitchOf?_fast_selection` on `resetSwitchOf?_resetCode`: the
  fast arm of `resetCode` parses with `releasedFields` and only the tag `0` selects it.
* `resetCode_shape`: `resetSwitchOf?_shape` on `resetSwitchOf?_resetCode`: `resetCode` is
  `let c := isShared x; cases c` with an optimized two-arm `cases`.
* `resetCode_fast_not_return`: `releasedFields_induction` on that fast arm: it is no `return`. The
  example after it is `maskedFields_induction` on the slow arm `dec x; jmp j ◾ c`.
* `fieldChain_decrementReady`: `DecrementReady.of_coversExcept` on `fieldChain`, the state after
  `let u := oproj[0] x` from the reuse cell `outerCell` at 0, whose field `middleCell` at 1 names
  `cell` at 2, all three at count 1: `u` is ready for its final `dec` outside the cell `0`.
  `fieldChain_not_decrementReady`: it is not `DecrementReady u` at no cells, since the field of
  `outerCell` and `u` both name `middleCell`, and `cell` is no kept field.
-/

namespace CertiLeanTest.Ownership.DeleteReset

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.ReuseRun

/-- `Exec.resetSwitch_deleteLive` on `resetCode_exec`: `resetJoin` is entered at a state where
`DeleteLive t` holds. -/
theorem resetCode_deleteLive (primitives : Primitives) (joins : JoinEnv) :
    ∃ atEntry : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        atEntry (.unreach (.const `obj [])) (.unreachable twoCellEntry) ∧
      DeleteLive tokenId atEntry :=
  Exec.resetSwitch_deleteLive (cells := []) (roots := []) (kept := [.heap 1]) (dropped := [])
    resetSwitchOf?_resetCode (resetCode_exec primitives joins) (fun _ h => nomatch h)
    twoCell_read_p (twoCell_entry.covers.coversExcept []) twoCell_entry.below
    (State.cellsOwnedBy_nil _ _) rfl rfl rfl (List.Perm.refl _) List.not_mem_nil

/-- `Exec.delete_relOutside` on `del t; unreachable` from the entry states of the reuse switch:
the counted run erases `oldCell` at 0 and the logical run keeps `logicalEntry`. -/
theorem entry_delete_relOutside (primitives logicalPrimitives : Primitives) (joins : JoinEnv) :
    ∃ counted' : Runtime.State,
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted'
        (.unreach (.const `obj [])) (.unreachable (ReuseBody.countedEntry.eraseObject 0)) ∧
      Exec (logicalModel logicalPrimitives) joins ReuseBody.logicalEntry
        (.unreach (.const `obj [])) (.unreachable ReuseBody.logicalEntry) ∧
      Source.Ownership.Invariant.RelOutside ReuseBody.dead ReuseBody.logicalEntry counted' :=
  Exec.delete_relOutside (x := ReuseBody.tId) ReuseBody.entry_relOutside
    (Exec.delete (rt := Runtime.model primitives.withConcreteReferenceEffects)
      (value := Runtime.Value.heap 0) rfl (DeleteObject.heap (object := ReuseBody.oldCell) rfl)
      .unreachable)
    (Exec.delete (rt := logicalModel logicalPrimitives) (value := Runtime.Value.erased) rfl rfl
      .unreachable)

/-- `Exec.keeps` at its first premise, that every deletion keeps the invariant, on the counted run
of `del t; unreachable` from `countedEntry`, at the invariant and the relation that always hold:
the run is a run under every call relation that contains the calls of the runtime model. -/
theorem entry_delete_withCall (primitives : Primitives) (joins : JoinEnv)
    (calls : Source.CallRel (Runtime.model primitives.withConcreteReferenceEffects))
    (contains : ∀ name values state after value,
      (Runtime.model primitives.withConcreteReferenceEffects).call name values state after value →
        calls name values state after value) :
    Exec (Source.withCall (Runtime.model primitives.withConcreteReferenceEffects) calls) joins
      ReuseBody.countedEntry (.del ReuseBody.tId (.unreach (.const `obj [])))
      (Source.ExecResult.withCall _ calls
        (.unreachable (ReuseBody.countedEntry.eraseObject 0))) :=
  have run : Exec (Runtime.model primitives.withConcreteReferenceEffects) joins
      ReuseBody.countedEntry (.del ReuseBody.tId (.unreach (.const `obj [])))
      (.unreachable (ReuseBody.countedEntry.eraseObject 0)) :=
    Exec.delete (rt := Runtime.model primitives.withConcreteReferenceEffects)
      (value := Runtime.Value.heap 0) rfl
      (DeleteObject.heap (object := ReuseBody.oldCell) rfl) .unreachable
  (Exec.keeps (fun _ => True) (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩) run
      (.inl fun _ _ => ⟨trivial, trivial⟩) trivial).2 calls
    fun name values later after value _ _ call => contains name values later after value call

/-- `resetSwitchOf?_fast_selection` on `resetSwitchOf?_resetCode`: only the tag `0` selects the
fast arm of `resetCode`. -/
theorem resetCode_fast_selection :
    ∃ (letDecl : LetDecl .impure) (cases : Cases .impure) (fast : Code .impure),
      resetCode = .let letDecl (.cases cases) ∧
      releasedFields resetJoin.fvarId resetSwitch.origin resetSwitch.check 1 fast =
        some resetSwitch.released ∧
      ∀ {tag : Nat}, selectAlt? tag cases.alts.toList = some fast → tag = 0 :=
  resetSwitchOf?_fast_selection resetSwitchOf?_resetCode

/-- `releasedFields_induction` on the fast arm of `resetCode`: it is no `return`. -/
theorem resetCode_fast_not_return :
    ∃ fast : Code .impure,
      releasedFields resetJoin.fvarId resetSwitch.origin resetSwitch.check 1 fast =
        some resetSwitch.released ∧ ∀ y, fast ≠ .return y := by
  obtain ⟨_, _, fast, _, released, _⟩ := resetCode_fast_selection
  exact ⟨fast, released, releasedFields_induction (motive := fun code => ∀ y, code ≠ .return y)
    (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h) released⟩

example (j x c : FVarId) :
    ∀ y, (Code.dec x 1 true false none (.jmp j #[.erased, .fvar c]) : Code .impure) ≠ .return y :=
  maskedFields_induction (j := j) (x := x) (c := c) (fuel := 1) (masked := [])
    (motive := fun code _ => ∀ y, code ≠ .return y)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (by simp [maskedFields])

/-- `resetSwitchOf?_shape` on `resetSwitchOf?_resetCode`. -/
theorem resetCode_shape :
    ∃ (declaration : LetDecl .impure) (typeName : Name) (resultType : Expr)
      (alternatives : List (Alt .impure)),
      resetCode =
        .let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩)) ∧
      declaration.fvarId = resetSwitch.check ∧ declaration.value = .isShared resetSwitch.origin ∧
      resetSwitch.origin ≠ resetSwitch.check ∧
      EmitC.SemanticBridge.caseAlternativesUseSwitch alternatives = false :=
  resetSwitchOf?_shape resetSwitchOf?_resetCode

/-- A constructor cell with tag 0, the object field `.heap 2` and count 1. -/
def middleCell : HeapObject where
  header := { references := .singleThreaded 1, tag := 0, other := 0 }
  payload := .constructor [.heap 2] [] []

/-- The state after `let u := oproj[0] x` in the fast arm of a reset switch on the reuse cell
`outerCell` at address 0: `u` names its field, `middleCell` at 1, whose field names `cell` at 2,
all three at count 1. -/
def fieldChain : Runtime.State :=
  ({ locals := fun _ => none
     heap := ((Heap.empty.insert 0 outerCell).insert 1 middleCell).insert 2 cell
     next := 3 } : Runtime.State).write ⟨`u⟩ (.heap 1)

theorem fieldChain_heap_zero : fieldChain.heap 0 = some outerCell := rfl

theorem fieldChain_heap_one : fieldChain.heap 1 = some middleCell := rfl

theorem fieldChain_heap_two : fieldChain.heap 2 = some cell := rfl

/-- The objects of `fieldChain` are at the addresses 0, 1 and 2. -/
theorem fieldChain_address {address : Address} {object : HeapObject}
    (lookup : fieldChain.heap address = some object) :
    address = 0 ∨ address = 1 ∨ address = 2 := by
  simp only [fieldChain, State.write, Heap.insert, Heap.empty] at lookup
  split at lookup
  · exact .inr (.inr ‹_›)
  · split at lookup
    · exact .inr (.inl ‹_›)
    · split at lookup
      · exact .inl ‹_›
      · cases lookup

/-- The objects of `fieldChain` lie below its frontier `3`. -/
theorem fieldChain_below : fieldChain.HeapBelowNext := by
  intro address object lookup
  show address < 3
  rcases fieldChain_address lookup with rfl | rfl | rfl <;> decide

/-- The roots `.heap 1` (the local `u`) and `.heap 0` (the reuse cell) cover `fieldChain` without
the field of the cell `0`. -/
theorem fieldChain_coversExcept : fieldChain.CoversExcept [0] [.heap 1, .heap 0] [] := by
  intro address object references lookup count
  rcases fieldChain_address lookup with rfl | rfl | rfl
  · rw [fieldChain_heap_zero] at lookup
    cases lookup
    have one : outerCell.header.references.count? = some 1 := rfl
    rw [one] at count
    cases count
    decide
  · rw [fieldChain_heap_one] at lookup
    cases lookup
    have one : middleCell.header.references.count? = some 1 := rfl
    rw [one] at count
    cases count
    decide
  · rw [fieldChain_heap_two] at lookup
    cases lookup
    have one : cell.header.references.count? = some 1 := rfl
    rw [one] at count
    cases count
    decide

/-- The root `.heap 0` owns the reuse cell of `fieldChain`. -/
theorem fieldChain_cellsOwnedBy : fieldChain.CellsOwnedBy [0] [.heap 0] := by
  intro address member
  rw [List.mem_singleton] at member
  subst member
  refine ⟨outerCell, fieldChain_heap_zero, fun references count => ?_⟩
  have one : outerCell.header.references.count? = some 1 := rfl
  rw [one] at count
  cases count
  decide

/-- The reuse cell of `fieldChain` is counted. -/
theorem fieldChain_counted : ∀ address ∈ [0], ∀ object, fieldChain.heap address = some object →
    object.header.references ≠ .uncounted := by
  intro address member object lookup
  rw [List.mem_singleton] at member
  subst member
  rw [fieldChain_heap_zero] at lookup
  cases lookup
  simp [outerCell]

/-- Every object of `fieldChain` is a single-threaded constructor. -/
theorem fieldChain_cascade : fieldChain.CascadeHeap := by
  intro address object lookup
  rcases fieldChain_address lookup with rfl | rfl | rfl
  · rw [fieldChain_heap_zero] at lookup
    cases lookup
    exact .inr ⟨1, [.heap 1], [], [], rfl, rfl⟩
  · rw [fieldChain_heap_one] at lookup
    cases lookup
    exact .inr ⟨1, [.heap 2], [], [], rfl, rfl⟩
  · rw [fieldChain_heap_two] at lookup
    cases lookup
    exact .inr ⟨1, [], [], [], rfl, rfl⟩

/-- The objects of `fieldChain` outside the cell `0` have present children. -/
theorem fieldChain_present : ∀ holder object, holder ∉ [0] → fieldChain.heap holder = some object →
    ∃ children, object.payload.synchronousChildren? = some children ∧
      ∀ value ∈ children, Source.Ownership.Invariant.PresentValue fieldChain value := by
  intro holder object outside lookup
  rcases fieldChain_address lookup with rfl | rfl | rfl
  · exact absurd (List.mem_singleton_self 0) outside
  · rw [fieldChain_heap_one] at lookup
    cases lookup
    refine ⟨[.heap 2], rfl, fun value member => ?_⟩
    rw [List.mem_singleton] at member
    subst member
    exact rfl
  · rw [fieldChain_heap_two] at lookup
    cases lookup
    exact ⟨[], rfl, fun _ member => nomatch member⟩

/-- **`DecrementReady.of_coversExcept` at a cascading field.** In `fieldChain`, `u` is ready for
its final `dec` outside the reuse cell `0`: the release of `middleCell` frees `cell`, whose count
1 covers the one field of `middleCell` that names it. -/
theorem fieldChain_decrementReady :
    CompCert.V318.Concrete.Runtime.DecrementReady ⟨`u⟩ fieldChain (cells := [0]) :=
  CompCert.V318.Concrete.Runtime.DecrementReady.of_coversExcept (roots := [.heap 0]) rfl
    fieldChain_coversExcept fieldChain_cellsOwnedBy fieldChain_counted fieldChain_below
    fieldChain_cascade fieldChain_present

/-- `fieldChain` is not `DecrementReady u` without reuse cells: `cell` is no kept field of
`middleCell` (its count 1 does not exceed the one field that names it), and the count 1 of
`middleCell` does not cover both `u` and the field of `outerCell`. -/
theorem fieldChain_not_decrementReady :
    ¬ CompCert.V318.Concrete.Runtime.DecrementReady ⟨`u⟩ fieldChain := by
  intro ready
  rcases ready (address := 1) (object := middleCell) rfl rfl .singleThreaded with
    ⟨fields, usizeFields, scalarBytes, payload, keptFields⟩ | ⟨_, release⟩
  · have middlePayload : middleCell.payload = .constructor [.heap 2] [] [] := rfl
    rw [middlePayload] at payload
    cases payload
    obtain ⟨object, lookup, kind⟩ := keptFields 2 (by simp)
    rw [fieldChain_heap_two] at lookup
    cases lookup
    rcases kind with uncounted | stuck | ⟨references, single, below⟩
    · simp [cell] at uncounted
    · simp [cell] at stuck
    · simp only [cell, RefCount.singleThreaded.injEq] at single
      subst single
      simp at below
  · obtain ⟨_, object, lookup, kind⟩ := release 1 (.root (List.mem_singleton_self _))
    rw [fieldChain_heap_one] at lookup
    cases lookup
    rcases kind with uncounted | stuck | ⟨references, single, _, bound⟩
    · simp [middleCell] at uncounted
    · simp [middleCell] at stuck
    · simp only [middleCell, RefCount.singleThreaded.injEq] at single
      subst single
      have edge := State.refsTo_le_heapRefsExcept (arrays := false) (thunks := false)
        (cells := []) (address := 1) fieldChain_heap_zero (show 0 < fieldChain.next by decide)
        List.not_mem_nil
      have named : outerCell.payload.refsTo 1 = 1 := by decide
      have root : [Value.heap 1].count (.heap 1) = 1 := by decide
      omega

end CertiLeanTest.Ownership.DeleteReset
