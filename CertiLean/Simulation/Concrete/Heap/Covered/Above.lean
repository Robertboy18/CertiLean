/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.WarmLet
import CertiLean.Simulation.Concrete.Heap.Covered.ReadCall

/-!
# Covered calls of callees that run from caller worlds with a premise

A callee whose body reads placed statics or warm once cells runs only from caller worlds where
the tables are placed (`CountedClightCallReturnAt premise`, `Heap/StaticsCall.lean`). This module
gives the runs of such callees that the covered call `let`
(`LocatedEntryRelation.coveredCallLetRecursiveAbove`, `Heap/CoveredRun.lean`) takes, for every
program:

* `CountedClightCallReturnAt.callRunAbove`: the counted call to the caller of a callee with a
  `CountedClightCallReturnAt premise` runs from the caller worlds of every `above` that gives
  `premise` at valid reserved blocks (`CountedClightCallRunAbove`, `Heap/CallLet.lean`), at every
  caller frame; `CountedClightCallReturnAt.callRunAboveTo`, also from the caller states of every
  `good` that, with `above`, gives `premise`;
* `CoveredTablesWarm.warmRoot`, `CoveredTablesWarm.of_valid`: the placed statics and warm once
  cells of `CoveredTablesWarm` have a `WarmRoot` when they hold at the root, and give
  `CoveredTablesWarm` at valid reserved blocks.
-/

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

/-- The placed statics and warm once cells of `CoveredTablesWarm` have a `WarmRoot` when they hold
at the root (`StaticValues.PlacedAt.warmTransport`, `OnceStatics.Warm.warmTransport` and their
`warmMono`). -/
theorem CoveredTablesWarm.warmRoot {context : Direct.Context} {input : Clight.ProgramInput}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} {rootAllocation : BlockAllocation} {rootMemory : Memory.State}
    (placed :
      (StaticValues.mk pointers value).PlacedAt context input reserved rootAllocation rootMemory)
    (warm :
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm input reserved
        rootAllocation rootMemory) :
    WarmRoot
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt context input reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm input reserved
            allocation memory)
      reserved rootAllocation rootMemory :=
  ⟨(StaticValues.PlacedAt.warmTransport _ _ _).and (OnceStatics.Warm.warmTransport _ _),
    (StaticValues.PlacedAt.warmMono _ _ _).and (OnceStatics.Warm.warmMono _ _), placed, warm⟩

/-- Placed statics and warm once cells at valid reserved blocks are `CoveredTablesWarm`. -/
theorem CoveredTablesWarm.of_valid {context : Direct.Context} {input : Clight.ProgramInput}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue} :
    ∀ reserved allocation memory,
      ((StaticValues.mk pointers value).PlacedAt context input reserved allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm input reserved
            allocation memory) →
        (∀ block, reserved block → memory.validBlock block) →
          CoveredTablesWarm context input pointers cells value reserved allocation memory :=
  fun _ _ _ holds valid => ⟨holds.1, holds.2, valid⟩

end CertiLean.CompCert.V318.Concrete.Runtime
