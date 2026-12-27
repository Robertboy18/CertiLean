/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.WarmLet
public import CertiLean.Simulation.Concrete.Heap.Covered.ReadCall

/-!
# Covered calls of callees that run from caller worlds with a premise

A callee whose body reads placed statics or warm once cells runs only from caller worlds where
the tables are placed (`CountedClightCallReturnAt premise`, `Heap/StaticsCall.lean`). This module
gives the runs of such callees that the covered call `let`
(`LocatedEntryRelation.coveredCallLetRecursiveAbove`, `Heap/CoveredRun.lean`) takes, for every
program:

* `CountedClightCallReturnAt.callRunAbove`: the counted call to the caller of a callee with a
  `CountedClightCallReturnAt premise` runs from the caller worlds of every `above` that gives
  `premise` at valid reserved blocks (`CountedClightCallRunAbove`, `Heap/Call/Let.lean`), at every
  caller frame; `CountedClightCallReturnAt.callRunAboveTo`, also from the caller states of every
  `good` that, with `above`, gives `premise`;
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- The counted call of a callee with a `CountedClightCallReturnAt premise` steps back to every
caller frame with the result in the temporary, from the caller worlds of every `above` and the
caller states of every `good` that give `premise` when the reserved blocks are valid (`of`). -/
theorem CountedClightCallReturnAt.callRunAboveTo
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {premise above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (of :
      ∀ reserved allocation memory, above reserved allocation memory →
        (∀ block, reserved block → memory.validBlock block) → good allocation state memory →
          premise reserved allocation memory)
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAboveTo above good (fun _ _ _ => True) program runtime projectionIds
      function resultTyped headroom finalHeadroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary holds relation counts goodHolds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, finalCounts, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues relation counts valid
      (of reserved allocation memory holds valid goodHolds) related casted
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
    frame, finalRelation, finalCounts, trivial, valueRelated, typed⟩

/-- The counted call of a callee with a `CountedClightCallReturnAt premise` steps back to every
caller frame with the result in the temporary, from the caller worlds of every `above` that gives
`premise` when the reserved blocks are valid (`of`): `CountedClightCallReturnAt.callRunAboveTo`
at the `good` that always holds. -/
theorem CountedClightCallReturnAt.callRunAbove
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {premise above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (of :
      ∀ reserved allocation memory, above reserved allocation memory →
        (∀ block, reserved block → memory.validBlock block) → premise reserved allocation memory)
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result) :
    CountedClightCallRunAbove above (fun _ _ _ => True) program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result :=
  CountedClightCallReturnAt.callRunAboveTo
    (fun reserved allocation memory holds valid _ => of reserved allocation memory holds valid) run

end CertiLean.CompCert.V318.Concrete.Runtime
