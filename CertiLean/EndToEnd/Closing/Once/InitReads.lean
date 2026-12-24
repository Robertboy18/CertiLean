/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Once.Cold

/-!
# Initializers that read once cells

The cold path of a once read runs the initializer of the cell (`OnceColdRuntimeLayer.InitRun`).
In `onceColdDispatcher program` that run is in `dispatcher program`, a runtime with no cold path,
so an initializer that reads a once cell itself has no run there. `onceColdDispatcherAt program
depth` runs the initializers at the depth below, and `OnceInitReadsRefines` is the premise of an
initializer that reads the once cells of a table `inner` from every world in which they are cold
or warm.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The runtime of the once reads whose initializers read once cells to the depth `depth`:
depth 0 is `dispatcher program`, depth `n + 1` extends depth `n` by the cold paths whose
initializers run at depth `n`, the shape `extend base input (InitRun program base)` of the cold
read step `LocatedRecursiveWith.onceColdReadLet` at `base` the runtime of depth `n`. -/
def onceColdDispatcherAt (program : CheckedProgram) : Nat → Runtime.Interface
  | 0 => dispatcher program
  | depth + 1 => OnceColdRuntimeLayer.extend (onceColdDispatcherAt program depth) program.input
      (OnceColdRuntimeLayer.InitRun program (onceColdDispatcherAt program depth))

/-- Depth 1 is the runtime of the cold claims, whose initializers read no once cell. -/
theorem onceColdDispatcherAt_one (program : CheckedProgram) :
    onceColdDispatcherAt program 1 = onceColdDispatcher program := rfl

/-- The premise of the cold claim on the initializer `initFunction` of a once cell that stores
`value`, when the initializer reads the once cells of `inner`: `initFunction` has no parameter,
and from every world that relates a source state to the memory and in which the cells of `inner`
are cold or warm against source cells that hold their stored values, its call in
`clightModel program (onceColdDispatcherAt program depth)` returns to the caller frame with a word
related to `value`, keeps the reserved blocks other than the slots and cells of `inner`, relates
the same source state to the final memory, and leaves those cells cold or warm in a world
extending the first one. The silence of the run is the separate premise `InitSilent`. -/
def OnceInitReadsRefines (program : CheckedProgram) (depth : Nat) (inner : OnceStatics)
    (initFunction : Clight.Function) (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ state (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (cells : Name → Option CertiLean.Runtime.Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcherAt program depth)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      inner.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name v, cells name = some v → v = inner.value name) →
      ∃ resultValue finalMemory finalAllocation finalCells traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
          (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
          (.calling (.internal initFunction) []
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (inner.OutsideCells program.input reserved) finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
        inner.ColdOrWarm program.input finalCells reserved finalAllocation finalMemory ∧
        (∀ name v, finalCells name = some v → v = inner.value name) ∧
        finalAllocation.ValueRelation value resultValue

/-- **Depth 0, no inner cell.** The premise `OnceInitRefines` of an initializer meets
`OnceInitReadsRefines` at depth 0 for a table with no cell: its run keeps every reserved block and
relates the source state to the final memory. -/
theorem OnceInitReadsRefines.of_initRefines {program : CheckedProgram} {inner : OnceStatics}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (empty : inner.cells = [])
    (initRefines : OnceInitRefines program initFunction value) :
    OnceInitReadsRefines program 0 inner initFunction value := by
  obtain ⟨parameters, run⟩ := initRefines
  refine ⟨parameters, fun state reserved allocation memory cells caller callerLocals callerTemps
    continuation temporary related valid _ filled => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    run state reserved allocation memory [] caller callerLocals callerTemps continuation temporary
      related valid .nil (by rw [parameters]; exact .nil)
  refine ⟨resultValue, finalMemory, finalAllocation, cells, traces, steps, extended,
    preserved.mono fun _ outside => outside.1, finalRelated, ?_, filled, valueRelated⟩
  intro entry member
  rw [empty] at member
  cases member

/-- The premise of a cold read on the initializer `initFunction` of a once cell that stores
`value`, when the initializer reads the once cells of `inner`, with the final fact `after`:
`initFunction` has no parameter, and from every world that relates a source state to the memory
and in which the cells of `inner` are cold or warm against source cells that hold their stored
values, its call in `clightModel program (onceColdDispatcherAt program depth)` returns to the
caller frame with a word related to `value`, keeps the reserved blocks other than the slots and
cells of `inner`, relates the same source state to the final memory, and meets `after` at the
reserved blocks, the final world and the final memory. -/
def OnceInitRunsWith (program : CheckedProgram) (depth : Nat) (inner : OnceStatics)
    (after : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (initFunction : Clight.Function) (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ state (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (cells : Name → Option CertiLean.Runtime.Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcherAt program depth)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      inner.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name v, cells name = some v → v = inner.value name) →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
          (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
          (.calling (.internal initFunction) []
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (inner.OutsideCells program.input reserved) finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
        after reserved finalAllocation finalMemory ∧
        finalAllocation.ValueRelation value resultValue

/-- **`OnceInitReadsRefines` with its final fact a parameter.** The premise
`OnceInitReadsRefines` is `OnceInitRunsWith` at the final fact that the cells of `inner` are cold
or warm against source cells holding their stored values. -/
theorem OnceInitReadsRefines.runsWith {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (reads : OnceInitReadsRefines program depth inner initFunction value) :
    OnceInitRunsWith program depth inner
      (fun reserved allocation memory => ∃ cells,
        inner.ColdOrWarm program.input cells reserved allocation memory ∧
          ∀ name v, cells name = some v → v = inner.value name)
      initFunction value := by
  refine ⟨reads.1, fun state reserved allocation memory cells caller callerLocals callerTemps
    continuation temporary related valid coldOrWarm filled => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, finalCells, traces, steps, extended,
      preserved, finalRelated, finalCold, finalFilled, valueRelated⟩ :=
    reads.2 state reserved allocation memory cells caller callerLocals callerTemps continuation
      temporary related valid coldOrWarm filled
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, ⟨finalCells, finalCold, finalFilled⟩, valueRelated⟩

/-- `OnceInitRunsWith` passes to every weaker final fact. -/
theorem OnceInitRunsWith.mono {program : CheckedProgram} {depth : Nat} {inner : OnceStatics}
    {after after' : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (reads : OnceInitRunsWith program depth inner after initFunction value)
    (weaker : ∀ reserved allocation memory, after reserved allocation memory →
      after' reserved allocation memory) :
    OnceInitRunsWith program depth inner after' initFunction value := by
  refine ⟨reads.1, fun state reserved allocation memory cells caller callerLocals callerTemps
    continuation temporary related valid coldOrWarm filled => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, final, valueRelated⟩ :=
    reads.2 state reserved allocation memory cells caller callerLocals callerTemps continuation
      temporary related valid coldOrWarm filled
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, weaker _ _ _ final, valueRelated⟩

/-- `ColdOrWarm` passes to an allocation that extends `allocation` and to a memory that agrees
with `memory` at the slot and the cell of every entry of the table. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.ColdOrWarm.transport_of_agrees
    {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells : Name → Option CertiLean.Runtime.Value} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {memory laterMemory : Memory.State}
    (related : statics.ColdOrWarm input cells reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (agrees : ∀ entry ∈ statics.cells, ∀ slot cell,
      (Global.ofProgram input).findSymbol entry.2.1 = some slot →
      (Global.ofProgram input).findSymbol entry.2.2 = some cell →
      memory.AgreesAt laterMemory slot ∧ memory.AgreesAt laterMemory cell) :
    statics.ColdOrWarm input cells reserved laterAllocation laterMemory := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, cold | warm⟩ :=
    related entry member
  · obtain ⟨empty, distinct, state, slotWritable, cellWritable⟩ := cold
    obtain ⟨slotAgrees, cellAgrees⟩ := agrees entry member slot cell slotSymbol cellSymbol
    exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved,
      unlocked.ofAgreesAt cellAgrees, .inl ⟨empty, distinct,
      by rw [← cellAgrees.load .int32 0, state],
      by rw [← slotAgrees.validAccess _ 0 .writable, slotWritable],
      by rw [← cellAgrees.validAccess .int32 0 .writable, cellWritable]⟩⟩
  · obtain ⟨value, target, filled, state, load, relation⟩ := warm
    obtain ⟨slotAgrees, cellAgrees⟩ := agrees entry member slot cell slotSymbol cellSymbol
    exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved,
      unlocked.ofAgreesAt cellAgrees, .inr ⟨value, target, filled,
      by rw [← cellAgrees.load .int32 0, state],
      by rw [← slotAgrees.load _ 0, load],
      relation.transport extends_⟩⟩

/-- **The run of a nested initializer after the lock store, with a final fact.** An initializer
that meets `OnceInitRunsWith program depth inner after initFunction value`, called from a world in
which the cells of `inner` are cold or warm, after the store of 1 into the lock word of a reserved
cell `cell` apart from the slots and cells of `inner`: the run that `Call.scalarCold_warm_of_run`
takes, at `kept := inner.OutsideCells program.input reserved`, with the final fact `after` at
`reserved`. -/
theorem OnceInitRunsWith.initRun {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Name → Option CertiLean.Runtime.Value} {cell : Block}
    (reads : OnceInitRunsWith program depth inner after initFunction value)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (coldOrWarm : inner.ColdOrWarm program.input cells reserved allocation memory)
    (filled : ∀ name v, cells name = some v → v = inner.value name)
    (cellReserved : reserved cell)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (locked : Memory.State) (acquire : memory.store .int32 cell 4 (.int 1) = some locked) :
    ∃ target initialized finalAllocation traces,
      ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
        (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
        (.calling (.internal initFunction) []
          (.call (some temporary) caller callerLocals callerTemps .stop) locked)
        traces
        (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
          initialized) ∧
      allocation.Extends finalAllocation ∧
      locked.PreservesReservedBlocks (inner.OutsideCells program.input reserved) initialized ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state initialized ∧
      finalAllocation.ValueRelation value target ∧ after reserved finalAllocation initialized := by
  have lockedValid : ∀ block, reserved block → locked.validBlock block :=
    fun block member => by
      unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store acquire]
      exact reservedValid block member
  have lockedCold : inner.ColdOrWarm program.input cells reserved allocation locked :=
    coldOrWarm.transport_of_agrees (BlockAllocation.Extends.refl _)
      fun entry member slot innerCell slotSymbol cellSymbol =>
        ⟨Memory.State.store_agreesAt_of_ne
            (fun same => (cellOutside.2 entry member).1 (by rw [← same]; exact slotSymbol))
            acquire,
          Memory.State.store_agreesAt_of_ne
            (fun same => (cellOutside.2 entry member).2 (by rw [← same]; exact cellSymbol))
            acquire⟩
  obtain ⟨_, run⟩ := reads
  obtain ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
      final, valueRelated⟩ :=
    run state reserved allocation locked cells caller callerLocals callerTemps .stop temporary
      (relation.storeReserved cellReserved acquire) lockedValid lockedCold filled
  exact ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
    valueRelated, final⟩

/-- **The run of a nested initializer after the lock store.** An initializer that meets
`OnceInitReadsRefines program depth inner initFunction value`, called from a world in which the
cells of `inner` are cold or warm, after the store of 1 into the lock word of a reserved cell
`cell` apart from the slots and cells of `inner`: the run that `Call.scalarCold_warm_of_run`
takes, at `kept := inner.OutsideCells program.input reserved`, with `after` the cells of `inner`
cold or warm in the final memory against cells holding their stored values. -/
theorem OnceInitReadsRefines.initRun {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Name → Option CertiLean.Runtime.Value} {cell : Block}
    (reads : OnceInitReadsRefines program depth inner initFunction value)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (coldOrWarm : inner.ColdOrWarm program.input cells reserved allocation memory)
    (filled : ∀ name v, cells name = some v → v = inner.value name)
    (cellReserved : reserved cell)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (locked : Memory.State) (acquire : memory.store .int32 cell 4 (.int 1) = some locked) :
    ∃ target initialized finalAllocation traces,
      ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
        (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
        (.calling (.internal initFunction) []
          (.call (some temporary) caller callerLocals callerTemps .stop) locked)
        traces
        (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
          initialized) ∧
      allocation.Extends finalAllocation ∧
      locked.PreservesReservedBlocks (inner.OutsideCells program.input reserved) initialized ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state initialized ∧
      finalAllocation.ValueRelation value target ∧
      ∃ finalCells, inner.ColdOrWarm program.input finalCells reserved finalAllocation initialized ∧
        ∀ name v, finalCells name = some v → v = inner.value name :=
  reads.runsWith.initRun relation reservedValid coldOrWarm filled cellReserved cellOutside caller
    temporary callerLocals callerTemps locked acquire

/-- **The cold path of a scalar cell whose initializer reads once cells.** The cold call of a
scalar once read `(name, slotIdent, cellIdent)` at the runtime of depth `depth`, whose slot and
cell lie apart from the slots and cells of the table `inner` (`OnceStatics.OutsideCells`), and
whose initializer meets `OnceInitReadsRefines program depth inner initFunction value`, from a
world in which the cells of `inner` are cold or warm against cells holding their stored values:
`OnceColdRuntimeLayer.Call.scalarCold_warm_of_run` with the run `OnceInitReadsRefines.initRun`.
The final memory keeps the reserved blocks other than the inner cells, the one-entry table is warm
in it, and the cells of `inner` are cold or warm in it again. -/
theorem OnceInitReadsRefines.scalarCold_warm {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {type : Expr} {surface : Surface.CType}
    {valueType : Clight.CType} {coldName : String} {external : Clight.ExternalFunction}
    {init : Value} {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Name → Option CertiLean.Runtime.Value}
    (reads : OnceInitReadsRefines program depth inner initFunction value)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (coldOrWarm : inner.ColdOrWarm program.input cells reserved allocation memory)
    (filled : ∀ name v, cells name = some v → v = inner.value name)
    (slotOutside : inner.OutsideCells program.input reserved slot)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
    (initSilent :
      OnceColdRuntimeLayer.InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (initFound : (clightModel program (onceColdDispatcherAt program depth)).findFunction init =
      some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ locked initialized target finalAllocation stored published final,
      memory.store .int32 cell 4 (.int 1) = some locked ∧
      OnceColdRuntimeLayer.InitRun program (onceColdDispatcherAt program depth) init locked
        initialized target ∧
      locked.PreservesReservedBlocks (inner.OutsideCells program.input reserved) initialized ∧
      allocation.Extends finalAllocation ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state initialized ∧
      finalAllocation.ValueRelation value target ∧
      initialized.store (OnceStatics.slotChunk value) slot 0 target = some stored ∧
      stored.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some final ∧
      OnceColdRuntimeLayer.Call (onceColdDispatcherAt program depth) program.input
        (OnceColdRuntimeLayer.InitRun program (onceColdDispatcherAt program depth)) external
        [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory
        (onceColdDispatcherAt program depth).emptyTrace target final ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation final ∧
      ∃ finalCells, inner.ColdOrWarm program.input finalCells reserved finalAllocation final ∧
        ∀ name v, finalCells name = some v → v = inner.value name := by
  obtain ⟨locked, initialized, target, finalAllocation, stored, published, final, acquire, run,
      frame, extension, related, valueRelated, storeSlot, storeState, release, call, warm,
      finalCells, finalCold, finalFilled⟩ :=
    OnceColdRuntimeLayer.Call.scalarCold_warm_of_run
      (after := fun memory allocation => ∃ finalCells,
        inner.ColdOrWarm program.input finalCells reserved allocation memory ∧
          ∀ name v, finalCells name = some v → v = inner.value name)
      caller temporary callerLocals callerTemps
      (reads.initRun relation reservedValid coldOrWarm filled cellOutside.1 cellOutside caller
        temporary callerLocals callerTemps)
      slotOutside cellOutside initSilent initFound valueTyped surfaceEmission slotLowering path
      named slotSymbol cellSymbol slotOutside.1 cellOutside.1 distinct unlocked cold slotWritable
      cellWritable
  refine ⟨locked, initialized, target, finalAllocation, stored, published, final, acquire, run,
    frame, extension, related, valueRelated, storeSlot, storeState, release, call, warm,
    finalCells, finalCold.transport_of_agrees (BlockAllocation.Extends.refl _)
      fun entry member innerSlot innerCell innerSlotSymbol innerCellSymbol => ?_, finalFilled⟩
  have slotSlot : innerSlot ≠ slot := fun same =>
    (slotOutside.2 entry member).1 (by rw [← same]; exact innerSlotSymbol)
  have slotCell : innerSlot ≠ cell := fun same =>
    (cellOutside.2 entry member).1 (by rw [← same]; exact innerSlotSymbol)
  have cellSlot : innerCell ≠ slot := fun same =>
    (slotOutside.2 entry member).2 (by rw [← same]; exact innerCellSymbol)
  have cellCell : innerCell ≠ cell := fun same =>
    (cellOutside.2 entry member).2 (by rw [← same]; exact innerCellSymbol)
  exact ⟨((Memory.State.store_agreesAt_of_ne slotSlot storeSlot).trans
      (Memory.State.store_agreesAt_of_ne slotCell storeState)).trans
      (Memory.State.store_agreesAt_of_ne slotCell release),
    ((Memory.State.store_agreesAt_of_ne cellSlot storeSlot).trans
      (Memory.State.store_agreesAt_of_ne cellCell storeState)).trans
      (Memory.State.store_agreesAt_of_ne cellCell release)⟩

end CertiLean.EndToEnd
