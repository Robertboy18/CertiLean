/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Ghost
import LeanCodegenTest.Heap.Run

/-!
# A counted run of `firstExport` as a run of its erasure

The body of `firstExport` is `let fst := p.0; inc fst; dec p; return fst`. It is count-erasable
(`firstExport_countErasable`). Its counted run `callerExecution` (`Heap/Run.lean`) from
`calleeEntry` returns the cell `.heap 0`; `firstExport_eraseRC` gives from it a run of the erased
body `let fst := p.0; return fst` in the same model from the same state that returns the cell.

The body is the one Lean's default pipeline produces for
`LeanCodegen.EndToEnd.FirstExport.firstExport` (`check_bridge` in
`LeanCodegen/EndToEnd/FirstExport/Source.lean`). `certify` rejects it at its first reference-count
instruction ("inc _uniq.2 is not a let, a cases block on a byte or a return"); its projection is
accepted. `tests/LeanCodegenTest/Heap/Run.lean` gives its counted run
(`firstExport_countedRunReady`) and its counted call from a mixed heap.
-/

namespace LeanCodegenTest.Heap.Ghost

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Runtime
open LeanCodegen.Simulation.Concrete.Heap
open LeanCodegen.EndToEnd.FirstExport
open LeanCodegenTest.Heap.Run (calleeEntry releasedState callerExecution)

/-- The body of `firstExport` is a projection, an increment, a decrement and a return. -/
theorem firstExport_countErasable : CountErasable internalCode :=
  .oproj rfl (.inc (.dec (.ret _)))

/-- The erasure of the body of `firstExport` is `let fst := p.0; return fst`. -/
theorem firstExport_eraseRC_code :
    Source.eraseRC internalCode = .let (projectionDecl (.num `fst 2)) (.return (uniqFVarId 2)) := by
  simp [Source.eraseRC]

/--
For every primitive set with the concrete reference effects, the erased body of `firstExport`
returns the cell `.heap 0` from `calleeEntry`, in a state that agrees with `releasedState` up to
counts.
-/
theorem firstExport_eraseRC (primitives : Primitives) :
    ∃ erasedFinal,
      Exec (model primitives.withConcreteReferenceEffects) JoinEnv.empty calleeEntry
          (.let (projectionDecl (.num `fst 2)) (.return (uniqFVarId 2)))
          (.returned (.heap 0) erasedFinal) ∧
        releasedState.CountErasure erasedFinal := by
  have erased := firstExport_countErasable.eraseRC (callerExecution primitives)
  rwa [Source.eraseRCJoins_empty, firstExport_eraseRC_code] at erased

end LeanCodegenTest.Heap.Ghost
