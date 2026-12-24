/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Call.Frame
import CertiLeanTest.Heap.CoveredRun

/-!
# The frame law of calls beside a reuse cell, at one call relation

ONE EXAMPLE each of the premises of `CertiLean.Runtime.CallContract.around` and of the frame law
of calls, at the call relation `keepCall` of the covered-run tests, whose runs keep the state and
return `box(0)`:

* `keepCall_frameKeep`: `CallFrameKeep keepCall keepCall`.
* `keepCall_frameOut`: `CallFrameOut keepCall`, from `CallFrameKeep.frameOut`.
* `keepCall_around`: the ownership contract beside every reuse cell at `keepCall`, from
  `CallContract.around`.
-/

open Lean
open CertiLean.Runtime
open CertiLeanTest.Heap.CoveredRun (keepCall keepCall_contract)

namespace CertiLeanTest.Heap.CallFrame

/-- `keepCall` keeps the frame law of calls: its runs keep the state and return `box(0)`. -/
theorem keepCall_frameKeep : CallFrameKeep keepCall keepCall := by
  intro callee arguments state state' result cell object out away run
  obtain ⟨kept, rfl⟩ := run
  rw [kept]
  refine ⟨state.eraseObject cell, ⟨rfl, rfl⟩, Heap.erase_self _ _, Nat.le_refl _,
    State.eraseObject_restore out.lookup, fun _ => rfl, ?_, out⟩
  intro equal
  cases equal

/-- `keepCall` has the frame law of `CallFrameOut`. -/
theorem keepCall_frameOut : CallFrameOut keepCall := keepCall_frameKeep.frameOut

/-- The ownership contract beside a reuse cell at `keepCall`, from `CallContract.around`. -/
theorem keepCall_around (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool) :
    CallContractAround signature objects keepCall :=
  (keepCall_contract signature objects).around keepCall_frameOut

end CertiLeanTest.Heap.CallFrame

#print axioms CertiLean.Runtime.Exec.frameKeep
#print axioms CertiLean.Runtime.closedCall_frameKeep
#print axioms CertiLeanTest.Heap.CallFrame.keepCall_around
