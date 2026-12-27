/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.ResetCalls

/-!
# The release of an owned local before the reuse switch

In the body `let y := g m; dec m; jp reusejp z := body; cases f ...` of a `resetjp` join point, a
local `m` that holds a field of the reset cell (or any other owned local) is released after its
last use, before the reuse switch. The fact at the reuse switch, `ResetReuseEntryHeld`, then owns
the other locals and keeps the reads of the field locals.

* `ResetReuseEntryHeldCells.decrement`: a counted `dec` of an owned local that names no open cell
  of an enclosing reset block keeps `ResetReuseEntryHeldCells` on both arms, with the other owned
  locals. On the fast arm the value moves to the pending values of the reuse cell
  (`ResetCellsFact.pend`), on the slow arm out of the owned locals (`ResetCellsFact.unown`); its
  release keeps the fact and the cell (`ResetCellsFact.referenceDecrement`,
  `ResetCellsFact.heap_cell_of_referenceDecrement`). `ResetReuseEntryHeld.decrement` is its case
  of no open cell.
* `ResetReuseEntryHeldCells.away`: when the frame names every open enclosing cell, no owned
  local names one (`ResetCellsFact.away_frame`).
* `LocatedEntryRelation.countedHeldDecCellsRecursive`: a `dec` of an owned local extends a counted
  simulation of the code after it at `ResetReuseEntryHeldCells` of the other owned locals to one
  of the `dec` at `ResetReuseEntryHeldCells`, when the frame names every open enclosing cell. It
  is `LocatedEntryRelation.countedDecCallRecursive` on each arm: with the held-out cells
  `cell :: cells` on the fast arm, whose release keeps the cells out
  (`ResetCellsFact.decrementReady`), and with the held-out cells `cells` on the slow arm.
  `LocatedEntryRelation.countedHeldDecRecursive` is its case of no open enclosing cell.
* `ResetReuseEntryHeldCells.heap_cell_of_decrement`: that release changes no open enclosing cell.
  `LocatedEntryRelation.countedHeldDecCellsKeptRecursive` keeps a further fact beside
  `ResetReuseEntryHeldCells` that every step keeping the reads of all locals and the objects at the
  open cells keeps; `LocatedEntryRelation.countedHeldDecCellsRecursive` is its case of the fact
  `True`.

It holds for every program, runtime, context, frame, list of locals, list of indices, size, token,
flag, cell and state.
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

/-- When the frame names every open cell of the enclosing reset blocks (`named`), the value of an
owned local `objectId` names none of them, for every context, frame, lists of locals and indices,
size, token, flag, list of cells, state and value: `ResetCellsFact.away_frame` on both arms. -/
theorem ResetReuseEntryHeldCells.away {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag objectId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (member : objectId ∈ held) (read : state.read objectId = some value) :
    ∀ other ∈ cells, value ≠ .heap other := by
  intro other otherMember
  rcases holds with ⟨cell, fields, flagRead, cellFact, rest⟩ | ⟨flagRead, covered, boxed⟩
  · exact cellFact.away_frame (List.mem_cons_of_mem _ otherMember) (named other otherMember)
      value (List.mem_filterMap.mpr ⟨objectId, List.mem_cons_of_mem _ member, read⟩)
  · exact covered.away_frame otherMember (named other otherMember) value
      (List.mem_filterMap.mpr ⟨objectId, member, read⟩)

/-- **A release keeps the entry fact of the reuse switch, with open enclosing cells.** A counted
`dec` (count `1`, not persistent, no known object count) of the value of an owned local `objectId`,
with `held` the locals `objectId :: kept` up to order, whose value names no open cell of an
enclosing reset block (`away`), ends at `ResetReuseEntryHeldCells` of the owned locals `kept`, with
the same masked locals, indices, size, token, flag and open cells, for every context, frame, lists
of locals and indices, size, list of cells, pair of states and value. On the fast arm the value of
`objectId` moves to the pending values of the reuse cell (`ResetCellsFact.pend`); on the slow arm
it leaves the owned locals for the pending values (`ResetCellsFact.unown`). Its release keeps the
fact (`ResetCellsFact.referenceDecrement`) and the reuse cell
(`ResetCellsFact.heap_cell_of_referenceDecrement`). The `dec` keeps the value of every local
(`ReferenceDecrement.preserves_read`), so the reads of the masked locals, the token and the flag
stay. -/
theorem ResetReuseEntryHeldCells.decrement {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag objectId : FVarId}
    {cells : List CertiLean.Runtime.Address} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {check : Bool}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (reorder : held.Perm (objectId :: kept))
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (away : ∀ other ∈ cells, value ≠ .heap other) :
    ResetReuseEntryHeldCells context frame kept masked indices size token flag cells later := by
  have reads : ∀ id, later.read id = state.read id := fun id => step.preserves_read id
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead,
      ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar, length⟩ |
    ⟨flagRead, covered, boxed⟩
  · have pended : ResetCellsFact frame (token :: kept) (cell :: cells) [value] state :=
      (cellFact.perm ((reorder.cons token).filterMap _)).pend tokenRead read away
    refine Or.inl ⟨cell, fields, (reads flag).trans flagRead, pended.referenceDecrement step,
      (reads token).trans tokenRead, ⟨object, usizeFields, scalarBytes,
        (pended.heap_cell_of_referenceDecrement step List.mem_cons_self).trans lookup, payload⟩,
      ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other _ => reads other).trans maskedReads
  · refine Or.inr ⟨(reads flag).trans flagRead,
      (((covered.perm (reorder.filterMap _)).unown read away).referenceDecrement step), ?_⟩
    exact (boxed.of_read reads).subset fun _ member =>
      reorder.symm.subset (List.mem_cons_of_mem _ member)

/-- A counted `dec` (count `1`, not persistent, no known object count) of the value of an owned
local `objectId` that names no open cell (`away`) leaves the object at every open cell `other` of
`cells` as it was, for every context, frame, lists of locals and indices, size, token, flag, list of
cells, pair of states and value: on the fast arm the value is pending at the reuse cell
(`ResetCellsFact.pend`), on the slow arm it leaves the owned locals (`ResetCellsFact.unown`), and
the release keeps the cells (`ResetCellsFact.heap_cell_of_referenceDecrement`). -/
theorem ResetReuseEntryHeldCells.heap_cell_of_decrement {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag objectId : FVarId}
    {cells : List CertiLean.Runtime.Address} {state later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} {check : Bool} {other : CertiLean.Runtime.Address}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (reorder : held.Perm (objectId :: kept))
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later)
    (away : ∀ other ∈ cells, value ≠ .heap other) (member : other ∈ cells) :
    later.heap other = state.heap other := by
  rcases holds with ⟨cell, -, -, cellFact, tokenRead, -⟩ | ⟨-, covered, -⟩
  · exact ((cellFact.perm ((reorder.cons token).filterMap _)).pend tokenRead read
      away).heap_cell_of_referenceDecrement step (List.mem_cons_of_mem _ member)
  · exact ((covered.perm (reorder.filterMap _)).unown read away).heap_cell_of_referenceDecrement
      step member

/-- **A release keeps the entry fact of the reuse switch.** A counted `dec` (count `1`, not
persistent, no known object count) of the value of an owned local `objectId`, with `held` the
locals `objectId :: kept` up to order, ends at `ResetReuseEntryHeld` of the owned locals `kept`,
with the same masked locals, indices, size, token and flag, for every context, frame, lists of
locals and indices, size, pair of states and value: the case of no open cell of
`ResetReuseEntryHeldCells.decrement`. -/
theorem ResetReuseEntryHeld.decrement {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag objectId : FVarId}
    {state later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value} {check : Bool}
    (holds : ResetReuseEntryHeld context frame held masked indices size token flag state)
    (reorder : held.Perm (objectId :: kept))
    (read : state.read objectId = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none state later) :
    ResetReuseEntryHeld context frame kept masked indices size token flag later :=
  ResetReuseEntryHeldCells.decrement (holds := holds) reorder read step
    (fun _ member => absurd member List.not_mem_nil)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- **A release before the reuse switch of a reset block, with open enclosing cells, keeping a
fact and an entry premise.** A nonpersistent `dec x 1 check false none` of an owned local
`x`, with `held` the locals
`x :: kept` up to order, extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of `kept` and a fact `keep` to one of the `dec` from `headroom` at
`ResetReuseEntryHeldCells` of `held` and `keep`, with the same frame, masked locals, indices, size,
token, flag and open cells `cells` of the enclosing reset blocks, each named by a frame value
(`named`), at the same result relation, execution continuation, lexical root `root` and Clight
tail `clightTail`, for every program, runtime, context, frame, list of locals, list of indices,
list of cells, headroom and fact `keep` that a step keeping the reads of all locals and the
objects at the open cells keeps (`keepHeap`). The value of `x` names no open cell
(`ResetReuseEntryHeldCells.away`). The fact splits on the flag: on the fast arm (`flag` reads `0`,
the token reads the reuse cell `cell`) it is `LocatedEntryRelation.countedDecCallRecursiveWith` with
the held-out cells `cell :: cells` (`ResetCellsFact.decrementReady` after `ResetCellsFact.pend`);
on the slow arm (`flag` reads `1`) it is the one with the held-out cells `cells` (after
`ResetCellsFact.unown`). Both reach `ResetReuseEntryHeldCells` of `kept`
(`ResetReuseEntryHeldCells.decrement`); the release keeps the reads
(`ReferenceDecrement.preserves_read`) and the objects at the open cells
(`ResetReuseEntryHeldCells.heap_cell_of_decrement`), so `keep` stays. The further entry premise
`extra` is kept by count writes (`KeepsDecrement`), releases (`KeepsRelease`) and target-only
activity that preserves every block (`KeepsPreserveTarget`), so both arms are
`LocatedEntryRelation.countedDecCallRecursiveWith` and carry it. -/
theorem LocatedEntryRelation.countedHeldDecCellsKeptRecursiveWith
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {keep : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (reorder : held.Perm (objectId :: kept))
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (extraDecrement : KeepsDecrement extra) (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            kept masked indices size token flag cells state ∧ keep state, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 check false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame held
          masked indices size token flag cells state ∧ keep state, extra]) := by
  have member : objectId ∈ held := reorder.symm.mem_iff.mp List.mem_cons_self
  have released : ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
          source ∧ keep source) → source.read objectId = some value →
        CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
          ResetReuseEntryHeldCells directContext frame kept masked indices size token flag cells
            later ∧ keep later :=
    fun facts read step =>
      ⟨facts.1.decrement reorder read step (facts.1.away named member read),
        keepHeap facts.2 (fun id => step.preserves_read id) (fun _ inside =>
          facts.1.heap_cell_of_decrement reorder read step (facts.1.away named member read)
            inside)⟩
  have fast : ∀ cell : CertiLean.Runtime.Address,
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (.dec objectId 1 check false none next) clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => (ResetReuseEntryHeldCells directContext frame
              held masked indices size token flag cells state ∧ keep state) ∧
            state.read token = some (.heap cell) ∧ state.read flag = some (.scalar (.uint8 0)),
            extra]) := fun cell =>
    LocatedEntryRelation.countedDecCallRecursiveWith (certified := certified)
      (closures := false) (cells := cell :: cells) includes decrementRefinement
      checkedProgramInput header functionNames
      (fun {source} facts => by
        obtain ⟨⟨holds, -⟩, tokenCell, flagZero⟩ := facts
        intro address object readHeap
        have away := holds.away named member readHeap
        rcases holds with ⟨cell', fields, -, cellFact, tokenRead, -⟩ | ⟨flagOne, -⟩
        · obtain rfl : cell' = cell :=
            CertiLean.Runtime.Value.heap.inj (Option.some.inj (tokenRead.symm.trans tokenCell))
          exact ((cellFact.perm ((reorder.cons token).filterMap _)).pend tokenRead readHeap
            away).decrementReady readHeap readHeap
        · exact absurd (flagZero.symm.trans flagOne) (by simp))
      (fun facts read step => released facts.1 read step)
      extraDecrement extraRelease extraPreserve (fun freed => nomatch freed) nextRecursive
  have slow :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (.dec objectId 1 check false none next) clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => (ResetReuseEntryHeldCells directContext frame
              held masked indices size token flag cells state ∧ keep state) ∧
            state.read flag = some (.scalar (.uint8 1)), extra]) :=
    LocatedEntryRelation.countedDecCallRecursiveWith (certified := certified)
      (closures := false) (cells := cells)
      includes decrementRefinement checkedProgramInput header functionNames
      (fun {source} facts => by
        obtain ⟨⟨holds, -⟩, flagOne⟩ := facts
        intro address object readHeap
        have away := holds.away named member readHeap
        rcases holds with ⟨-, -, flagZero, -⟩ | ⟨-, covered, -⟩
        · exact absurd (flagZero.symm.trans flagOne) (by simp)
        · exact ((covered.perm (reorder.filterMap _)).unown readHeap away).decrementReady readHeap
            readHeap)
      (fun facts read step => released facts.1 read step)
      extraDecrement extraRelease extraPreserve (fun freed => nomatch freed) nextRecursive
  intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHolds
  have arms := holds.1
  rcases arms with ⟨cell, -, flagZero, -, tokenRead, -⟩ | ⟨flagOne, -⟩
  · exact fast cell valid avoids below unreserved located counts ⟨holds, tokenRead, flagZero⟩
      extraHolds
  · exact slow valid avoids below unreserved located counts ⟨holds, flagOne⟩ extraHolds

/-- **A release before the reuse switch of a reset block, with open enclosing cells, keeping a
fact.** A nonpersistent `dec x 1 check false none` of an owned local `x`, with `held` the locals
`x :: kept` up to order, extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of `kept` and a fact `keep` to one of the `dec` from `headroom` at
`ResetReuseEntryHeldCells` of `held` and `keep`, for every fact `keep` that a step keeping the
reads of all locals and the objects at the open cells keeps (`keepHeap`). It is
`LocatedEntryRelation.countedHeldDecCellsKeptRecursiveWith` at the premise `True`. -/
theorem LocatedEntryRelation.countedHeldDecCellsKeptRecursive
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {keep : CertiLean.Runtime.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (reorder : held.Perm (objectId :: kept))
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame kept masked indices size token
          flag cells state ∧ keep state) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells state ∧ keep state)
      (.dec objectId 1 check false none next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldDecCellsKeptRecursiveWith (certified := certified)
      includes decrementRefinement checkedProgramInput header functionNames reorder named keepHeap
      (extra := fun _ _ _ => True) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

/-- **A release before the reuse switch of a reset block, with open enclosing cells.** A
nonpersistent `dec x 1 check false none` of an owned local `x`, with `held` the locals `x :: kept`
up to order, extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of `kept` to one of the `dec` from `headroom` at
`ResetReuseEntryHeldCells` of `held`, with the same frame, masked locals, indices, size, token, flag
and open cells `cells` of the enclosing reset blocks, each named by a frame value (`named`), at the
same result relation, execution continuation, lexical root `root` and Clight tail `clightTail`, for
every program, runtime, context, frame, list of locals, list of indices, list of cells and
headroom. The value of `x` names no open cell (`ResetReuseEntryHeldCells.away`). The fact splits on
the flag: on the fast arm (`flag` reads `0`, the token reads the reuse cell `cell`) it is
`LocatedEntryRelation.countedDecCallRecursive` with the held-out cells `cell :: cells`
(`ResetCellsFact.decrementReady` after `ResetCellsFact.pend`); on the slow arm (`flag` reads `1`)
it is the one with the held-out cells `cells` (after `ResetCellsFact.unown`). Both reach
`ResetReuseEntryHeldCells` of `kept` (`ResetReuseEntryHeldCells.decrement`). It is
`LocatedEntryRelation.countedHeldDecCellsKeptRecursive` at the fact `True`. -/
theorem LocatedEntryRelation.countedHeldDecCellsRecursive
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (reorder : held.Perm (objectId :: kept))
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame kept masked indices size token flag cells)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeldCells directContext frame held masked indices size token flag
        cells)
      (.dec objectId 1 check false none next) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldDecCellsKeptRecursive (certified := certified)
    (keep := fun _ => True) includes decrementRefinement checkedProgramInput header functionNames
    reorder named (fun _ _ _ => trivial) ?_ valid avoids below unreserved located counts
    ⟨holds, trivial⟩
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds.1

/-- **A release before the reuse switch of a reset block.** A nonpersistent `dec x 1 check false
none` of an owned local `x`, with `held` the locals `x :: kept` up to order, extends a counted
simulation of its continuation `next` from `headroom` at `ResetReuseEntryHeld` of `kept` to one of
the `dec` from `headroom` at `ResetReuseEntryHeld` of `held`, with the same frame, masked locals,
indices, size, token and flag, at the same result relation, execution continuation, lexical root
`root` and Clight tail `clightTail`, for every program, runtime, context, frame, list of locals,
list of indices and headroom: the case of no open enclosing cell of
`LocatedEntryRelation.countedHeldDecCellsRecursive`. -/
theorem LocatedEntryRelation.countedHeldDecRecursive
    {objectId : FVarId} {check : Bool} {next : Code .impure} {headroom : Nat}
    {frame : List CertiLean.Runtime.Value} {held kept masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (reorder : held.Perm (objectId :: kept))
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame kept masked indices size token flag) next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.dec objectId 1 check false none next) root clightTail := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  refine LocatedEntryRelation.countedHeldDecCellsRecursive (certified := certified) (cells := [])
    includes decrementRefinement checkedProgramInput header functionNames reorder
    (fun _ member => absurd member List.not_mem_nil) ?_ valid avoids below unreserved located
    counts holds
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact nextRecursive valid avoids below unreserved located counts holds

end CertiLean.CompCert.V318.Concrete.Runtime
