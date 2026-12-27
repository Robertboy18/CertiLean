/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Cell.Rename

/-!
# A counted C call beside a cell, from the compact state

A source call beside a cell at `State.CellOut` runs from the compact state
(`Source.Model.prims_closeCallsAt_compactCall`), where the address of the cell is out of the range
and the block of the cell can be reserved for the C run of the callee
(`AllocationStateRelation.compactCell`). This file carries a counted C run of the callee from the
compact state back to the state with the cell, for every program, runtime, function, headroom,
state, cell and memory:

* `skipAddress_lt_skipAddress`: `skipAddress cell` is strictly monotone.
* `EmbeddedValueRelation.rename`: a value related in one world is related, renamed, in another
  world that gives every renamed address the block of the address.
* `BlockAllocation.ArgumentsRelation.compactCell`: arguments other than `.heap cell` related in a
  world are related, renamed by `compactAddress cell`, in the compact world.
* `CountsReady.expandCell`: the counts of a later compact state, renamed back with the cell put
  back, are ready in the expanded world, when the later memory keeps the block of the cell.
* `GeneratedValueType.of_rename`: the generated type of a renamed value is that of the value.
* `CountedClightCallRun.expandCell`: a counted C run of the callee from the compact state, whose
  source outcome renamed back with the cell put back is the outcome of the call, is a counted C
  run from the state with the cell, from the same memory and the same argument values, to the
  same final memory and result value.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- `skipAddress cell` is strictly monotone. -/
theorem skipAddress_lt_skipAddress {cell left right : Nat} (below : left < right) :
    skipAddress cell left < skipAddress cell right := by
  unfold skipAddress
  split <;> split <;> omega

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Runtime (skipAddress compactAddress skipAddress_compactAddress
  compactAddress_lt skipAddress_lt_skipAddress)

/-- A value related by the world `embedding` is related by the world `embedding'` after the
renaming `rename`, when `embedding'` gives the renamed address of the value the block that
`embedding` gives the address and `rename` keeps the address below the source frontier, for
every pair of worlds, renaming and pair of values. -/
theorem EmbeddedValueRelation.rename {sourceNext sourceNext' : SourceAddress}
    {targetNext targetNext' : Block} {embedding : BlockEmbedding sourceNext targetNext}
    {embedding' : BlockEmbedding sourceNext' targetNext'} {rename : SourceAddress → SourceAddress}
    {source : SourceValue} {target : Value}
    (relation : EmbeddedValueRelation embedding source target)
    (agree : ∀ address, source = .heap address →
      embedding'.toBlock (rename address) = embedding.toBlock address)
    (below : ∀ address, source = .heap address → address < sourceNext →
      rename address < sourceNext') :
    EmbeddedValueRelation embedding' (source.rename rename) target where
  representation := relation.representation.rename agree
  allocated := relation.allocated.rename below

/-- Arguments other than `.heap cell` related in the world `allocation`, with `cell` below its
source frontier, are related in the compact world with their addresses renamed by
`compactAddress cell`, for every world, cell and pair of argument lists. -/
theorem BlockAllocation.ArgumentsRelation.compactCell {allocation : BlockAllocation}
    {cell : SourceAddress} {arguments : List SourceValue} {values : List Value}
    (related : allocation.ArgumentsRelation arguments values)
    (cellBelow : cell < allocation.sourceNext)
    (away : ∀ value ∈ arguments, value ≠ .heap cell) :
    (allocation.compactCell cell).ArgumentsRelation
      (arguments.map (CertiLean.Runtime.Value.rename (compactAddress cell))) values := by
  induction related with
  | nil => exact .nil
  | @cons source _ sources _ head _ tail =>
    refine .cons (EmbeddedValueRelation.rename head (fun address same => ?_)
      (fun address same below => ?_)) (tail fun value member => away value (.tail _ member))
    · have other : address ≠ cell := fun atCell =>
        away source (.head _) (by rw [same, atCell])
      show allocation.embedding.toBlock (skipAddress cell (compactAddress cell address)) = _
      rw [skipAddress_compactAddress other]
    · have other : address ≠ cell := fun atCell =>
        away source (.head _) (by rw [same, atCell])
      exact compactAddress_lt cellBelow other below

/-- **The counts with the cell put back.** Let the counts of `state` be ready in `allocation` and
`memory`, with the object `object` at `cell`, and the counts of a compact state `compact` be ready
in `world` and `memory'`; let `image` be `compact` renamed by `skipAddress cell`, and let the world
`expanded` give `cell` its block in `allocation` and every renamed address the block of the
address in `world`. When `memory'` keeps the block of the cell, the counts of `image` with the cell
put back are ready in `expanded` and `memory'` at every headroom up to that of `state`, for every
headroom, triple of worlds, pair of states, pair of memories and cell. -/
theorem CountsReady.expandCell {headroom headroom' : Nat}
    {allocation world expanded : BlockAllocation} {state compact image : CertiLean.Runtime.State}
    {memory memory' : Memory.State} {cell : SourceAddress}
    {object : CertiLean.Runtime.HeapObject}
    (counts : CountsReady headroom allocation state memory)
    (lookup : state.heap cell = some object)
    (later : CountsReady headroom' world compact memory')
    (renamed : CertiLean.Runtime.State.HeapRenamed (skipAddress cell) compact image)
    (cellBlock : expanded.embedding.toBlock cell = allocation.embedding.toBlock cell)
    (skip : ∀ address,
      expanded.embedding.toBlock (skipAddress cell address) = world.embedding.toBlock address)
    (agreement : memory.AgreesAt memory' (allocation.embedding cell))
    (room : headroom' ≤ headroom) :
    CountsReady headroom' expanded { image with heap := image.heap.insert cell object }
      memory' := by
  intro address found lookupI
  change image.heap.insert cell object address = some found at lookupI
  by_cases same : address = cell
  · rw [same, CertiLean.Runtime.Heap.insert_self] at lookupI
    cases lookupI
    obtain ⟨count, fits, writable⟩ := CountsReady.entry_of_agreesAt counts lookup agreement
    rw [same, show expanded.embedding cell = allocation.embedding cell from cellBlock]
    exact ⟨count, fits.mono room, writable⟩
  · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same, ← skipAddress_compactAddress same,
      renamed.heap] at lookupI
    obtain ⟨original, lookupC, rfl⟩ := Option.map_eq_some_iff.1 lookupI
    have block : expanded.embedding address = world.embedding (compactAddress cell address) := by
      rw [← skip, skipAddress_compactAddress same]
    rw [block]
    exact later _ original lookupC

/-- The generated type of a renamed value is the generated type of the value, for every renaming,
value and type. -/
theorem GeneratedValueType.of_rename {rename : SourceAddress → SourceAddress}
    {value : SourceValue} {type : Lean.Expr}
    (typed : GeneratedValueType (value.rename rename) type) : GeneratedValueType value type := by
  cases value with
  | heap address =>
    cases typed
    exact .heap _ _ ‹_›
  | tagged _ => exact typed
  | scalar _ => exact typed

/-- **A counted C run from the compact state is a counted C run beside the cell.** Let `state`
have the cell `cell` at `CellOut`, and let a call on `arguments`, none of them `.heap cell`, end in
`erased` (without the cell) with the result `result`, which is not `.heap cell`. When the compact
state renamed from `erased` is `compact` and the callee's C function `function` is a counted C run
from the compact state of `state` on the renamed arguments to `compact` and the renamed result,
then `function` is a counted C run from `state` on `arguments` to `erased` with the cell put back
and `result`, with less room after the return than at the call. The C run is the same: the same
memory, argument values, steps, final memory and result value; the block of the cell is reserved
for it and kept, and the world at the end is the world of the run with the cell put back. This
holds for every program, runtime, function, result type invariant under renaming, pair of
headrooms, arguments, pair of states, result and cell. -/
theorem CountedClightCallRun.expandCell {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : SourceValue → Prop} {headroom finalHeadroom : Nat}
    {arguments : List SourceValue} {state erased compact : CertiLean.Runtime.State}
    {result : SourceValue} {cell : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (out : state.CellOut cell object)
    (away : ∀ value ∈ arguments, value ≠ .heap cell)
    (renamed :
      CertiLean.Runtime.State.HeapRenamedOn (compactAddress cell) (· ≠ cell) erased compact)
    (grown : state.next ≤ erased.next) (resultAway : result ≠ .heap cell)
    (room : finalHeadroom ≤ headroom)
    (typed : resultTyped (result.rename (compactAddress cell)) → resultTyped result)
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom (arguments.map (CertiLean.Runtime.Value.rename (compactAddress cell)))
        ((state.eraseObject cell).compactCell cell) compact
        (result.rename (compactAddress cell))) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom finalHeadroom
      arguments state { erased with heap := erased.heap.insert cell object } result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts valid related casted
  have cellBelow : cell < allocation.sourceNext := relation.sourceNext_eq ▸ out.cell_lt
  obtain ⟨resultValue, finalMemory, world, traces, steps, extension, frame, finalRelation,
      finalCounts, valueRelated, resultTypedC⟩ :=
    run (fun block => reserved block ∨ block = allocation.embedding.toBlock cell)
      (allocation.compactCell cell) memory argumentValues caller callerLocals callerTemps
      continuation temporary (relation.compactCell out) counts.compactCell
      (fun block isReserved => by
        rcases isReserved with isReserved | rfl
        · exact valid block isReserved
        · show _ < _
          rw [relation.targetNext_eq]
          exact allocation.embedding.maps_below cellBelow)
      (related.compactCell cellBelow away) casted
  have heapRenamed := renamed.heapRenamed_skipAddress (Nat.lt_of_lt_of_le out.cell_lt grown)
  obtain ⟨expanded, extension', skip, expandedRelation⟩ :=
    AllocationStateRelation.expandCell relation out finalRelation extension heapRenamed
      (frame.mono fun _ same => .inr same)
  refine ⟨resultValue, finalMemory, expanded, traces, steps, extension',
    frame.mono fun _ isReserved => .inl isReserved, expandedRelation,
    CountsReady.expandCell counts out.lookup finalCounts heapRenamed
      (extension'.toBlock_eq cellBelow) skip (frame.agrees _ (.inr rfl)) room, ?_, typed resultTypedC⟩
  have back : (result.rename (compactAddress cell)).rename (skipAddress cell) = result := by
    rw [CertiLean.Runtime.Value.rename_rename]
    exact CertiLean.Runtime.Value.rename_eq_self fun address same =>
      skipAddress_compactAddress fun atCell => resultAway (by rw [same, atCell])
  have moved := EmbeddedValueRelation.rename (rename := skipAddress cell)
    (embedding' := expanded.embedding) valueRelated (fun address _ => skip address)
    (fun address _ below => by
      rw [← expandedRelation.sourceNext_eq]
      have next := heapRenamed.next 0
      simp only [Nat.add_zero] at next
      rw [finalRelation.sourceNext_eq] at next
      have lt := skipAddress_lt_skipAddress (cell := cell) below
      rw [next] at lt
      exact lt)
  rw [back] at moved
  exact moved

end CertiLean.CompCert.V318.Concrete.Runtime
