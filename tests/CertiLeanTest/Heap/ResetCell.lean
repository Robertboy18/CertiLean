/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Reset.Block
import CertiLeanTest.Ownership.Invariant
import CertiLeanTest.Ownership.ReuseRun

/-!
# Instances of the fast-arm fact at a reuse cell

The state is `twoCell` (`CertiLeanTest.Ownership.Invariant`): the local `p` reads `.heap 0`, the
object `outerCell` at 0 has count 1 and the one field `.heap 1`, and the object `cell` at 1 has
count 1 and no field. Along the fast arm `let z := oproj[0] p; dec z` of a reset switch on `p`,
then `del p`:

* `twoCell_coveredFact` and `twoCell_resetCellFact`: the covered fact `CoveredFact [] [p]` at
  `twoCell`, and from it (`ResetCellFact.ofCoveredFact`) the fast-arm fact at the reuse cell 0
  with the field `.heap 1` pending.
* `twoCellProjected_resetCellFact` and `twoCellProjected_decrementReady`: after
  `let z := oproj[0] p` (`ResetCellFact.write`), `z` is ready for its final `dec` outside the
  cell 0 (`ResetCellFact.decrementReady`): the edge from `outerCell`, the reuse cell, is not
  counted against the count 1 of `cell`.
* `twoCellProjected_release` and `twoCellReleased_resetCellFact`: `dec z` frees `cell`, and the
  fast-arm fact holds with no pending field (`ResetCellFact.referenceDecrement`), although the
  field of `outerCell` names the freed address 1.
* `twoCellReleased_coveredFact`: `del p` reaches the covered fact `CoveredFact [] []`
  (`ResetCellFact.deleteObject`).

The same run as the fast arm `fastArm`, `let z := oproj[0] p; dec z; jmp j p c`, into the join
point `j t f` of `CertiLeanTest.Ownership.ReuseRun`:

* `twoCell_resetArmFact`: the arm fact at its entry (`ResetArmFact.ofCoveredFact`), with the parse
  `[(z, 0)]` of the arm.
* `twoCell_armDecrementReady` and `twoCellReleased_resetArmFact`: `z` is ready for its final `dec`
  (`ResetArmFact.decrementReady`), and after `dec z` the arm fact holds at the jump
  (`ResetArmFact.referenceDecrement`).
* `twoCellJoined_bindJump` and `twoCellJoined_deleteLive`: binding `p` and `c` to `t` and `f` gives
  the fast-arm fact with the owned local `t` and keeps the constructor at the cell
  (`ResetArmFact.bindJump`), and `t` names a counted constructor (`ResetCellFact.deleteLive`).

The slow arm ends with the jump `jmp j ◾ c`:

* `slowJoined_bindErasedJump`: binding `◾` and `c` to `t` and `f` keeps the covered fact
  `CoveredFact [] []` of `slowChecked`, and `t` reads the erased value
  (`CoveredFact.bindErasedJump`).

Each instance is one state; the lemmas hold for every frame, list of owned locals, reuse cell,
list of pending fields and state.
-/

namespace CertiLeanTest.Heap.ResetCell

open Lean
open CertiLean CertiLean.Runtime
open CertiLeanTest.Ownership.Invariant
open CertiLeanTest.Ownership.ReuseRun (twoCell_read_p joinId checkId tokenId flagId tokenParam
  flagParam)

/-- Every object of `twoCell` is a single-threaded constructor. -/
theorem twoCell_cascadeHeap : twoCell.CascadeHeap := by
  intro address object lookup
  by_cases zero : address = 0
  · subst zero
    simp only [twoCell, ↓reduceIte, Option.some.injEq] at lookup
    subst lookup
    exact .inr ⟨1, [.heap 1], [], [], rfl, rfl⟩
  · by_cases one : address = 1
    · subst one
      simp only [twoCell, zero, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      exact .inr ⟨1, [], [], [], rfl, rfl⟩
    · simp [twoCell, zero, one] at lookup

/-- The covered fact at `twoCell` with the owned local `p`: `twoCell_entry`, `twoCell_children`
and `twoCell_cascadeHeap`. -/
theorem twoCell_coveredFact :
    CompCert.V318.Concrete.Runtime.CoveredFact [] [uniqFVarId 1] twoCell := by
  refine ⟨?_, twoCell_children, twoCell_cascadeHeap⟩
  have values : [uniqFVarId 1].filterMap twoCell.read ++ [] = [.heap 0] := by
    simp [twoCell, State.read]
  show Source.Ownership.Invariant.Entry ([uniqFVarId 1].filterMap twoCell.read ++ []) twoCell
    twoCell
  rw [values]
  exact twoCell_entry

theorem twoCell_heap_zero : twoCell.heap 0 = some outerCell := by
  simp [twoCell]

/-- **`ResetCellFact.ofCoveredFact` at `twoCell`.** The token `p` names the exclusive object at
0, whose one field `.heap 1` is pending. -/
theorem twoCell_resetCellFact :
    CompCert.V318.Concrete.Runtime.ResetCellFact [] [uniqFVarId 1] 0 [.heap 1] twoCell :=
  CompCert.V318.Concrete.Runtime.ResetCellFact.ofCoveredFact (kept := []) (cell := 0)
    (dropped := [.heap 1]) (fields := [.heap 1]) twoCell_coveredFact twoCell_read_p
    twoCell_heap_zero rfl rfl (List.Perm.refl _)

/-- `twoCell` after `let z := oproj[0] p`, with `z = _uniq.2`. -/
def twoCellProjected : State := twoCell.write (uniqFVarId 2) (.heap 1)

/-- **`ResetCellFact.write` at `twoCell`.** The projection to the fresh local `z` keeps the
fast-arm fact. -/
theorem twoCellProjected_resetCellFact :
    CompCert.V318.Concrete.Runtime.ResetCellFact [] [uniqFVarId 1] 0 [.heap 1]
      twoCellProjected :=
  twoCell_resetCellFact.write fun other member => by
    rw [List.mem_singleton.mp member]
    decide

/-- **`ResetCellFact.decrementReady` at `twoCellProjected`.** The field that `z` reads is ready
for its final `dec` outside the reuse cell `0`. -/
theorem twoCellProjected_decrementReady :
    CompCert.V318.Concrete.Runtime.DecrementReady (uniqFVarId 2) twoCellProjected
      (cells := [0]) :=
  twoCellProjected_resetCellFact.decrementReady (by rw [twoCellProjected, State.read_write]; simp)

theorem twoCellProjected_heap_one : twoCellProjected.heap 1 = some cell := by
  show twoCell.heap 1 = some cell
  simp [twoCell]

/-- `twoCellProjected` after `dec z` freed `cell`. -/
def twoCellReleased : State := twoCellProjected.eraseObject 1

/-- `dec z` frees `cell`, whose count is 1 and which has no field. -/
theorem twoCellProjected_release :
    ReferenceDecrement (.heap 1) 1 true false none twoCellProjected twoCellReleased :=
  .genericHeap rfl (.tail (.final (children := []) twoCellProjected_heap_one .singleThreaded rfl)
    (.refl [] _))

/-- **`ResetCellFact.referenceDecrement` at `twoCellProjected`.** After `dec z`, the fast-arm
fact holds with no pending field, although the field of `outerCell` names the freed address 1. -/
theorem twoCellReleased_resetCellFact :
    CompCert.V318.Concrete.Runtime.ResetCellFact [] [uniqFVarId 1] 0 [] twoCellReleased :=
  twoCellProjected_resetCellFact.referenceDecrement twoCellProjected_release

theorem twoCellReleased_read_p : twoCellReleased.read (uniqFVarId 1) = some (.heap 0) := by
  show twoCellProjected.read (uniqFVarId 1) = some (.heap 0)
  rw [twoCellProjected, State.read_write_of_name_ne _ _ _ _ (by decide)]
  exact twoCell_read_p

theorem twoCellReleased_heap_zero : twoCellReleased.heap 0 = some outerCell := by
  show (twoCellProjected.heap.erase 1) 0 = some outerCell
  rw [Heap.erase_other _ _ _ (by decide)]
  exact twoCell_heap_zero

/-- **`ResetCellFact.deleteObject` at `twoCellReleased`.** `del p` reaches the covered fact with
no owned local and no frame value. -/
theorem twoCellReleased_coveredFact :
    CompCert.V318.Concrete.Runtime.CoveredFact [] [] (twoCellReleased.eraseObject 0) :=
  twoCellReleased_resetCellFact.deleteObject twoCellReleased_read_p
    (.heap twoCellReleased_heap_zero)

/-- `jmp j p c`, the jump that ends the fast arm. -/
def fastJump : Lean.Compiler.LCNF.Code .impure :=
  .jmp joinId #[.fvar (uniqFVarId 1), .fvar checkId]

/-- The fast arm `let z := oproj[0] p; dec z; jmp j p c` of a reset switch on `p`. -/
def fastArm : Lean.Compiler.LCNF.Code .impure :=
  .let CertiLeanTest.Ownership.Invariant.projection
    (.dec (uniqFVarId 2) 1 true false none fastJump)

/-- **`ResetArmFact.ofCoveredFact` at `twoCell`.** At the entry of `fastArm`, which projects the
field 0 of `p` to `z`, the arm fact holds with that field pending. -/
theorem twoCell_resetArmFact :
    CompCert.V318.Concrete.Runtime.ResetArmFact [] [uniqFVarId 1] (uniqFVarId 1) 0 [.heap 1]
      joinId checkId fastArm twoCell :=
  CompCert.V318.Concrete.Runtime.ResetArmFact.ofCoveredFact (owned := []) (kept := []) (fuel := 2)
    (released := [(uniqFVarId 2, 0)]) twoCell_coveredFact twoCell_read_p twoCell_heap_zero rfl rfl
    rfl rfl (by decide) (List.Perm.refl _)

/-- At `twoCell`, `p` names only `outerCell`, a constructor of count `1`. -/
theorem twoCell_exclusiveLive : CertiLean.Runtime.ExclusiveLive (uniqFVarId 1) twoCell := by
  intro address object read lookup
  rw [twoCell_read_p] at read
  cases read
  rw [twoCell_heap_zero] at lookup
  cases lookup
  exact ⟨rfl, _, _, _, rfl⟩

/-- **`ResetArmFact.of_exclusiveLive` at `twoCell`.** The covered fact and `ExclusiveLive p` give
the fast-arm fact of `fastArm` at the cell `0`, the entry premise of
`countedResetFastArmRecursive`. -/
theorem twoCell_fastArmEntry :
    ∃ fields, CompCert.V318.Concrete.Runtime.ResetArmFact [] [uniqFVarId 1] (uniqFVarId 1) 0
      fields joinId checkId fastArm twoCell :=
  CompCert.V318.Concrete.Runtime.ResetArmFact.of_exclusiveLive (owned := []) (kept := [])
    (fuel := 2) (released := [(uniqFVarId 2, 0)]) twoCell_coveredFact twoCell_exclusiveLive
    twoCell_read_p twoCell_heap_zero rfl rfl (by decide) fun payload => by
      cases payload
      exact List.Perm.refl _

/-- `oproj[0] p` at `twoCell` reads the field `.heap 1` of `outerCell`. -/
theorem twoCell_projection : ObjectProjection 0 (.heap 0) twoCell twoCell (.heap 1) :=
  .constructor twoCell_heap_zero rfl rfl

/-- **`ResetArmFact.decrementReady` at `twoCell`.** After `let z := oproj[0] p`, `z` is ready for
its final `dec` outside the reuse cell `0`. -/
theorem twoCell_armDecrementReady :
    CompCert.V318.Concrete.Runtime.DecrementReady (uniqFVarId 2) twoCellProjected
      (cells := [0]) :=
  twoCell_resetArmFact.decrementReady
    (declaration := CertiLeanTest.Ownership.Invariant.projection) rfl twoCell_read_p
    twoCell_projection

/-- **`ResetArmFact.referenceDecrement` at `twoCell`.** After `dec z`, the arm fact holds at the
jump `jmp j p c` with no pending field. -/
theorem twoCellReleased_resetArmFact :
    CompCert.V318.Concrete.Runtime.ResetArmFact [] [uniqFVarId 1] (uniqFVarId 1) 0 [.heap 1]
      joinId checkId fastJump twoCellReleased :=
  twoCell_resetArmFact.referenceDecrement
    (declaration := CertiLeanTest.Ownership.Invariant.projection) rfl twoCell_read_p
    twoCell_projection twoCellProjected_release

/-- `twoCellReleased` with `c` bound to `.scalar (.uint8 0)`, the answer of `isShared p`. -/
def twoCellReleasedChecked : State := twoCellReleased.write checkId (.scalar (.uint8 0))

theorem twoCellReleasedChecked_read_p :
    twoCellReleasedChecked.read (uniqFVarId 1) = some (.heap 0) :=
  (State.read_write_of_name_ne _ _ _ _ (by decide)).trans twoCellReleased_read_p

theorem twoCellReleasedChecked_read_c :
    twoCellReleasedChecked.read checkId = some (.scalar (.uint8 0)) := by
  rw [twoCellReleasedChecked, State.read_write]
  simp

/-- The arm fact at the jump of `fastArm` after the write of the fresh local `c`. -/
theorem twoCellReleasedChecked_resetArmFact :
    CompCert.V318.Concrete.Runtime.ResetArmFact [] [uniqFVarId 1] (uniqFVarId 1) 0 [.heap 1]
      joinId checkId fastJump twoCellReleasedChecked :=
  ⟨1, [], rfl, rfl, twoCellReleasedChecked_read_p, ⟨outerCell, [], [], twoCellReleased_heap_zero,
    rfl⟩,
    fun _ member => absurd member List.not_mem_nil,
    twoCellReleased_resetCellFact.write fun other member => by
      rw [List.mem_singleton.mp member]
      decide⟩

/-- `twoCellReleasedChecked` after the jump bound `t` to `.heap 0` and `f` to
`.scalar (.uint8 0)`. -/
def twoCellJoined : State :=
  (twoCellReleasedChecked.write tokenId (.heap 0)).write flagId (.scalar (.uint8 0))

/-- **`ResetArmFact.bindJump` at `twoCellReleasedChecked`.** The jump `jmp j p c` into `j t f`
gives the fast-arm fact at the reuse cell `0` with the owned local `t` and no pending field, `t`
reads the cell, and the cell holds the constructor with the field `.heap 1`, under every
primitives. -/
theorem twoCellJoined_bindJump (primitives : Primitives) :
    CompCert.V318.Concrete.Runtime.ResetCellFact [] [tokenId] 0 [] twoCellJoined ∧
      twoCellJoined.read tokenId = some (.heap 0) ∧
      ∃ object usizeFields scalarBytes, twoCellJoined.heap 0 = some object ∧
        object.payload = .constructor [.heap 1] usizeFields scalarBytes :=
  CompCert.V318.Concrete.Runtime.ResetArmFact.bindJump (primitives := primitives) (owned := [])
    (kept := []) (x := uniqFVarId 1) (c := checkId) (state := twoCellReleasedChecked)
    (token := tokenParam) (flag := flagParam) twoCellReleasedChecked_resetArmFact
    (by decide) (by decide) (by decide)
    (.cons (.fvar twoCellReleasedChecked_read_p) (.cons (.fvar twoCellReleasedChecked_read_c) .nil))
    rfl

/-- **`ResetCellFact.deleteLive` at `twoCellJoined`.** The token `t` names a counted constructor,
the premise of `del t`, by the fast-arm fact of `twoCellJoined_bindJump` under any primitives. -/
theorem twoCellJoined_deleteLive (primitives : Primitives) : DeleteLive tokenId twoCellJoined :=
  (twoCellJoined_bindJump primitives).1.deleteLive (twoCellJoined_bindJump primitives).2.1

/-- The state of `twoCellReleased_coveredFact` with `c` bound to `.scalar (.uint8 1)`, an answer of
`isShared p` that selects the slow arm. -/
def slowChecked : State := (twoCellReleased.eraseObject 0).write checkId (.scalar (.uint8 1))

/-- The covered fact `CoveredFact [] []` at `slowChecked`: the write of `c` keeps it. -/
theorem slowChecked_coveredFact : CompCert.V318.Concrete.Runtime.CoveredFact [] [] slowChecked :=
  ⟨twoCellReleased_coveredFact.1.write fun _ member => absurd member List.not_mem_nil,
    twoCellReleased_coveredFact.2.1.write _ _, twoCellReleased_coveredFact.2.2.write _ _⟩

theorem slowChecked_read_c : slowChecked.read checkId = some (.scalar (.uint8 1)) := by
  rw [slowChecked, State.read_write]
  simp

/-- **`CoveredFact.bindErasedJump` at `slowChecked`.** The jump `jmp j ◾ c` into `j t f` keeps the
covered fact, and `t` reads the erased value, under every primitives. -/
theorem slowJoined_bindErasedJump (primitives : Primitives) :
    CompCert.V318.Concrete.Runtime.CoveredFact [] []
        ((slowChecked.write tokenId Value.erased).write flagId (.scalar (.uint8 1))) ∧
      ((slowChecked.write tokenId Value.erased).write flagId (.scalar (.uint8 1))).read tokenId =
        some Value.erased :=
  CompCert.V318.Concrete.Runtime.CoveredFact.bindErasedJump (primitives := primitives)
    (arguments := #[.erased, .fvar checkId]) (token := tokenParam) (flag := flagParam)
    slowChecked_coveredFact rfl (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil) (by decide)
    (.cons .erased (.cons (.fvar slowChecked_read_c) .nil)) rfl

end CertiLeanTest.Heap.ResetCell
