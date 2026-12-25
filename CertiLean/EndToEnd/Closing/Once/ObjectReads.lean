/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosedIntInit
import CertiLean.EndToEnd.Closing.ColdMark
import CertiLean.EndToEnd.Closing.Once.InitReadLet
import CertiLean.EndToEnd.Closing.Once.ObjectCold
import CertiLean.Simulation.Concrete.Body.Once.ColdRun
import CertiLean.Simulation.Concrete.Cases.Tree

/-!
# Object initializers that read once cells

The initializer `_init_c` of an object once cell runs a source closed term that allocates: its
run goes from a source state to another one with a new object. When the closed term reads once
cells itself, `_init_c` writes the slots and cells of those cells. This module states the premise
of such an initializer and the cold call of the object once read from it, for every program, cell
and initializer:

* `InitRunsWith program depth inner after initFunction initRun`: for every run of the source
  initializer `initRun` from `state` to `initialized` with the result `result`, from every world
  at reserved blocks holding every global symbol in which the cells of the table `inner` are cold
  or warm against source cells holding their stored values, the call of `initFunction` at the
  runtime of depth `depth` (`onceColdDispatcherAt`) returns a word related to `result`, keeps the
  reserved blocks other than the slots and cells of `inner`, relates `initialized` to the final
  memory and meets the final fact `after`.
* `InitRunsWith.of_onceInitRunsWith`: the scalar premise `OnceInitRunsWith` gives it at the run
  that keeps the state and returns the stored value.
* `InitRunsWith.of_callRefinesAt`: the initializer of a declaration without parameters whose
  claim `OnceColdCallRefinesAt` holds meets `InitRunsWith` at the source run of its body, which
  may allocate.
* `InitRunsWith.initRun`: such an initializer's run after the store of 1 into the lock word of a
  cell apart from the cells of `inner`.
* `InitRunsWith.objectCallReturn`: the call of the Clight1 `lean_obj_once(&c, &c_once, _init_c)`
  at the runtime of depth `depth + 1` on a cold cell whose initializer meets `InitRunsWith`: it
  returns the word of the value; after every run of the walk of `lean_mark_persistent` the cell is
  warm and unlocked, and when every block of a global symbol is reserved and the value reaches
  only constructors, the final memory is related to every source state that `MarkPersistent`
  reaches, keeps the reserved blocks other than the slot, the cell and the cells of `inner`, and
  meets `after` (`clight1OnceCold_callReturn_of_run`).
* `LocatedRecursiveWith.onceObjectInitReadLet`: the step lemma of the object once read
  `lean_obj_once` at the runtime of depth `depth + 1`, whose source call on an empty cell is the
  first read of the cell (`ClosedConstantRead initRun none`), from an initializer meeting
  `InitRunsWith` at depth `depth`, for every program, cell and initializer.
* `InitRunsWith.of_objectInitRefines`: an initializer meeting `ObjectInitRefines` (no once read)
  meets `InitRunsWith` at depth 0 on every table.
* `InitRunsWith.mono`: `InitRunsWith` at every smaller source run.
* `Closing.Input.ObjectColdRead.locatedRunsWith`: the object once read at the head of a body of a
  certify input, at the runtime of depth `depth + 1`, in the source model of the once cells and
  their initializers (`Primitives.withOnceCells`), from an initializer meeting `InitRunsWith` at
  depth `depth` on the cells `inner`, apart from the cell of the read.
* `Closing.Input.ObjectColdRead.chainRunsWith`: a chain of such reads, each initializer reading its
  own cells, at root frames that keep fewer blocks after each read.
* `OnceCellsCallRefinesAt`: the object cold claim `OnceCellsCallRefines` at the runtime of depth
  `depth`, from caller worlds in which, besides the cells `statics` of the body, a table `table`
  (the cells the body and the initializers write) is cold or warm against source cells holding
  its stored values, and keeping `table.OutsideCells`; at depth 1 over the cells of the body it
  is `OnceCellsCallRefines` (`OnceCellsCallRefinesAt.cells`).
* `InitRunsWith.of_cellsCallRefinesAt`: the initializer of a declaration without parameters whose
  claim `OnceCellsCallRefinesAt` holds meets `InitRunsWith` at the source runs of its body in the
  model of the once cells, which may read cells and allocate.
* `CellsRun.keepsReach`: those runs keep constructor values (`KeepsReach`) when the body is built
  from constructors and reads of cells whose initializers keep them; `KeepsReach.objectFacts`:
  the run facts of an object once read from `KeepsReach`, so object reads nest.
* `KeepsReach.of_intLiteral`: the source runs of a closed small `Int` literal satisfy `KeepsReach`.
* `Closing.Input.CalleeEntryReady.onceObjectInitRunsCallRefines`: the claim
  `OnceCellsCallRefinesAt` at depth `depth + 1` of a body that starts with object once reads of
  distinct cells, the initializer of each read meeting `InitRunsWith` at depth `depth` on the
  cells `inner read`, over the table of the reads followed by the cells of their initializers.
* `Closing.Input.CalleeEntryReady.ObjectReadsLeaf` and
  `Closing.Input.CalleeEntryReady.onceObjectCasesCallRefines`: the same claim for a body that is a
  tree of byte `cases` (`ByteCasesTree`) whose leaves start with object once reads of reads of the
  table, the reads of one leaf of distinct cells, as in `let x := c; return x` in each arm.
* `Closing.Input.CalleeEntryReady.onceObjectInitCasesCallRefinesAt` and
  `Closing.Input.CalleeEntryReady.onceObjectInitCasesCallRefines`: at depth 0, with initializers
  meeting `ObjectInitRefines`, the claim `OnceCellsCallRefinesAt` at depth 1 over the cells of the
  reads, and from it the claim of certify `OnceCellsCallRefines`, at such a tree.
* `Closing.Input.CalleeEntryReady.ScalarReadsLeaf` and
  `Closing.Input.CalleeEntryReady.onceColdCasesCallRefines`: the scalar cold claim
  `OnceColdCallRefines` at a tree of byte `cases` whose leaves start with scalar once reads.
* `Closing.Input.CalleeEntryReady.onceObjectNestedCallRefines`: the same claim when each
  initializer is a body of constructors and reads of its own cells whose object claim holds at
  depth `depth`: the claims of the initializers at one depth give the claim one depth up.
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
open OnceColdRuntimeLayer

/-- The premise of a cold read on the initializer `initFunction` of a once cell whose source
initializer is `initRun`, when the initializer reads the once cells of `inner`, with the final
fact `after`: `initFunction` has no parameter, and for every run of `initRun` from `state` to
`initialized` with the result `result`, from every world that relates `state` to the memory at
`reserved` blocks that hold every global symbol and in which the cells of `inner` are cold or warm
against source cells that hold their stored values,
its call in `clightModel program (onceColdDispatcherAt program depth)` returns to the caller frame
with a word related to `result`, keeps the reserved blocks other than the slots and cells of
`inner`, relates `initialized` to the final memory, and meets `after` at the reserved blocks, the
final world and the final memory. -/
def InitRunsWith (program : CheckedProgram) (depth : Nat) (inner : OnceStatics)
    (after : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (initFunction : Clight.Function)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    Prop :=
  initFunction.parameters = [] ∧
    ∀ {state initialized result}, initRun state initialized result →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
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
      (∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block) →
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
        AllocationStateRelation dispatcherIds reserved finalAllocation initialized finalMemory ∧
        after reserved finalAllocation finalMemory ∧
        finalAllocation.ValueRelation result resultValue

/-- **The scalar premise is an instance.** `OnceInitRunsWith program depth inner after
initFunction value` gives `InitRunsWith` at the source run that keeps the state and returns
`value`. -/
theorem InitRunsWith.of_onceInitRunsWith {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function} {value : CertiLean.Runtime.Value}
    (reads : OnceInitRunsWith program depth inner after initFunction value) :
    InitRunsWith program depth inner after initFunction
      (fun state initialized result => initialized = state ∧ result = value) :=
  ⟨reads.1, fun {_ _ _} run reserved allocation memory cells caller callerLocals callerTemps
      continuation temporary related valid _ => by
    obtain ⟨rfl, rfl⟩ := run
    exact reads.2 _ reserved allocation memory cells caller callerLocals callerTemps continuation
      temporary related valid⟩

/-- **The initializer from the claim of its body.** An initializer `initFunction` without
parameters that is the generated function of a declaration `declaration` without parameters,
whose claim `OnceColdCallRefinesAt program depth statics table` holds on its body `code`, meets
`InitRunsWith program depth table` with no final fact at the source run of the body: from
`state`, the body runs from `Source.Model.enter state` to a return of `result` in `bodyState`, and
`initialized` is `Source.Model.leave state bodyState`. The run may allocate: this is the premise
of an object initializer. -/
theorem InitRunsWith.of_callRefinesAt {program : CheckedProgram} {depth : Nat}
    {statics table : OnceStatics} {initFunction : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (parameters : initFunction.parameters = [])
    (noParams : declaration.params.toList = [])
    (refines : OnceColdCallRefinesAt program depth statics table initFunction declaration code) :
    InitRunsWith program depth table (fun _ _ _ => True) initFunction
      (fun state initialized result => ∃ bodyState,
        Exec (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
          .empty (Source.Model.enter state) code (.returned result bodyState) ∧
        Source.Model.leave state bodyState = initialized) := by
  refine ⟨parameters, fun {state initialized result} run reserved allocation memory cells caller
    callerLocals callerTemps continuation temporary related valid _ coldOrWarm filled => ?_⟩
  obtain ⟨bodyState, execution, left⟩ := run
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    refines [] state (Source.Model.enter state) result bodyState (by rw [noParams]; exact .nil)
      (by rw [noParams]; rfl) execution reserved allocation memory cells [] caller callerLocals
      callerTemps continuation temporary related valid coldOrWarm filled .nil
      (by rw [parameters]; exact .nil)
  rw [left] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, trivial, valueRelated⟩

/-- **Depth 0: the initializers that read no once cell.** An initializer meeting `ObjectInitRefines`
(its runs are runs of the call of `initFunction` at `dispatcher program` without parameters) meets
`InitRunsWith program 0 inner` with no final fact for every table `inner`: the kept blocks
`inner.OutsideCells` are among the `reserved` blocks that the call keeps. -/
theorem InitRunsWith.of_objectInitRefines {program : CheckedProgram} {inner : OnceStatics}
    {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {type : Lean.Expr} (refines : ObjectInitRefines program initFunction initRun type) :
    InitRunsWith program 0 inner (fun _ _ _ => True) initFunction initRun := by
  refine ⟨refines.1, fun {state initialized result} run reserved allocation memory _ caller
    callerLocals callerTemps continuation temporary related valid _ _ _ => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    (refines.2 run).1 reserved allocation memory [] caller callerLocals callerTemps continuation
      temporary related valid .nil (by rw [refines.1]; exact .nil)
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended,
    preserved.mono fun _ outside => outside.1, finalRelated, trivial, valueRelated⟩

/-- `InitRunsWith` holds at every source run `smaller` whose runs are runs of `initRun`. -/
theorem InitRunsWith.mono {program : CheckedProgram} {depth : Nat} {inner : OnceStatics}
    {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun smaller : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (reads : InitRunsWith program depth inner after initFunction initRun)
    (subset : ∀ {state initialized result}, smaller state initialized result →
      initRun state initialized result) :
    InitRunsWith program depth inner after initFunction smaller :=
  ⟨reads.1, fun run => reads.2 (subset run)⟩

/-- **The run of an object initializer after the lock store.** An initializer that meets
`InitRunsWith program depth inner after initFunction initRun`, for a run of `initRun` from `state`
to `initialized` with the result `result`, called from a world that relates `state` and in which
the cells of `inner` are cold or warm at `reserved` blocks that hold every global symbol, after the
store of 1 into the lock word of a reserved cell
`cell` apart from the slots and cells of `inner`: it keeps the blocks of
`inner.OutsideCells program.input reserved`, relates `initialized` to its final memory, and meets
`after` at `reserved`. -/
theorem InitRunsWith.initRun {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Name → Option CertiLean.Runtime.Value} {cell : Block}
    (reads : InitRunsWith program depth inner after initFunction initRun)
    (run : initRun state initialized result)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block)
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
    ∃ target final finalAllocation traces,
      ClightSemantics.Steps (clightModel program (onceColdDispatcherAt program depth))
        (Clight1FunctionEntry program (onceColdDispatcherAt program depth))
        (.calling (.internal initFunction) []
          (.call (some temporary) caller callerLocals callerTemps .stop) locked)
        traces
        (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
          final) ∧
      allocation.Extends finalAllocation ∧
      locked.PreservesReservedBlocks (inner.OutsideCells program.input reserved) final ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation initialized final ∧
      finalAllocation.ValueRelation result target ∧ after reserved finalAllocation final := by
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
  obtain ⟨target, final, finalAllocation, traces, steps, extension, frame, related,
      finalFact, valueRelated⟩ :=
    reads.2 run reserved allocation locked cells caller callerLocals callerTemps .stop temporary
      (relation.storeReserved cellReserved acquire) lockedValid globalsReserved lockedCold filled
  exact ⟨target, final, finalAllocation, traces, steps, extension, frame, related,
    valueRelated, finalFact⟩

/--
**The cold call of an object once read whose initializer reads once cells.** The statement of
`clight1OnceCold_callReturn` at the runtime `onceColdDispatcherAt program (depth + 1)` and the
identifiers `dispatcherIds`, with, in place of the refinement of the initializer at every world,
`InitRunsWith program depth inner after initFunction initRun` and a run of `initRun` from `state`
to `finalState` with the result `value`. When the `reserved` blocks hold every global symbol, the
cells of `inner` are cold or warm at `reserved`
in `allocation` and `memory` and the slot and the cell of the read lie apart from them
(`OnceStatics.OutsideCells`), the call of the once read returns a word related to `value`; for
every run of the walk of `lean_mark_persistent` the cell is warm and unlocked in the final memory,
and when every block of a global symbol is reserved and `value` reaches only constructors in the
heap of `finalState`, the final memory is related to every source state that `MarkPersistent
value` reaches from `finalState`, keeps every block of `inner.OutsideCells` other than the slot and
the cell, and meets `after` at `reserved`, when `after` passes from the reserved blocks of the
initializer's call (`reserved` and the blocks of the frame of the once read) down to `reserved`
(`afterRestrict`) and to every memory that agrees at the slots and cells of `inner`
(`afterAgrees`).
-/
theorem InitRunsWith.objectCallReturn {program : CheckedProgram} {depth : Nat}
    {inner : OnceStatics} {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {innerCells : Name → Option CertiLean.Runtime.Value}
    {ids : OnceHeaderClight.Identifiers} {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (reads : InitRunsWith program depth inner after initFunction initRun)
    (run : initRun state finalState value)
    (afterRestrict : ∀ larger finalAllocation finalMemory,
      (∀ block, reserved block → larger block) → after larger finalAllocation finalMemory →
        after reserved finalAllocation finalMemory)
    (afterAgrees : ∀ finalAllocation finalMemory laterMemory,
      after reserved finalAllocation finalMemory →
      (∀ entry ∈ inner.cells, ∀ slot cell,
        (Global.ofProgram program.input).findSymbol entry.2.1 = some slot →
        (Global.ofProgram program.input).findSymbol entry.2.2 = some cell →
        finalMemory.AgreesAt laterMemory slot ∧ finalMemory.AgreesAt laterMemory cell) →
      after reserved finalAllocation laterMemory)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block)
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved allocation memory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotOutside : inner.OutsideCells program.input reserved slot)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external (OnceHeaderClight.parameterTypes ids)
        (OnceHeaderClight.objectPointerType ids) Clight.defaultCallingConvention)) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess .int64 slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation stored,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      ((∀ identifier block,
          (Global.ofProgram program.input).findSymbol identifier = some block →
            reserved block) →
        ConstructorReach finalState.heap value →
        ∀ sourceMarked, CertiLean.Runtime.MarkPersistent value finalState sourceMarked →
          ∃ marked, MarkPersistentMemoryRun program.input [target] stored [] marked) ∧
      ∀ marked, MarkPersistentMemoryRun program.input [target] stored [] marked →
        ∃ finalMemory,
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
            reserved finalAllocation finalMemory ∧
          OnceCellUnlocked finalMemory cell ∧
          ((∀ identifier block,
              (Global.ofProgram program.input).findSymbol identifier = some block →
                reserved block) →
            ConstructorReach finalState.heap value →
            ∀ sourceMarked, CertiLean.Runtime.MarkPersistent value finalState sourceMarked →
              AllocationStateRelation dispatcherIds reserved finalAllocation sourceMarked
                finalMemory ∧
              memory.PreservesReservedBlocks
                (fun block => inner.OutsideCells program.input reserved block ∧ block ≠ slot ∧
                  block ≠ cell) finalMemory ∧
              after reserved finalAllocation finalMemory) ∧
          ∃ traces, ∀ (caller : Clight.Function) (result : Clight.Ident)
            (callerLocals : ClightSemantics.LocalEnvironment
              (clightModel program (onceColdDispatcherAt program (depth + 1))))
            (callerTemps : ClightSemantics.TempEnvironment
              (clightModel program (onceColdDispatcherAt program (depth + 1))))
            (continuation : ClightSemantics.Continuation
              (clightModel program (onceColdDispatcherAt program (depth + 1)))),
            ClightSemantics.Steps
              (clightModel program (onceColdDispatcherAt program (depth + 1)))
              (Clight1FunctionEntry program (onceColdDispatcherAt program (depth + 1)))
              (.calling (.internal (OnceHeaderClight.clight1Function ids))
                [.pointer slot Offset.zero, .pointer cell Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some result) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set result target) finalMemory) := by
  obtain ⟨target, finalAllocation, stored, extension, related, walkExists, filled⟩ :=
    clight1OnceCold_callReturn_of_run (name := name)
      (kept := inner.OutsideCells program.input reserved)
      (after := fun memory allocation => after reserved allocation memory)
      (fun locals temps bodyAllocation bodyMemory locked bodyExtension preservation fresh
          bodyRelation bodyValid acquire =>
        let ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
            valueRelated, final⟩ :=
          reads.initRun run bodyRelation bodyValid
            (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
            ((innerRelated.transport bodyExtension
              (preservation.preservesReservedBlocks reservedValid)).mono
                fun _ member => Or.inl member)
            innerFilled (Or.inl cellOutside.1) ⟨Or.inl cellOutside.1, cellOutside.2⟩ _ _ locals
            temps locked acquire
        ⟨target, initialized, finalAllocation, traces, steps, extension,
          frame.mono fun _ member => member.elim
            (fun outside => ⟨Or.inl outside.1, outside.2⟩)
            (fun isLocal => ⟨Or.inr isLocal, innerRelated.apart fun isReserved =>
              Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh isLocal))⟩),
          related, valueRelated,
          afterRestrict _ _ _ (fun _ member => Or.inl member) final⟩)
      (fun _ outside => outside.1) slotOutside cellOutside initSilent initFound isObject named
      namesNodup coldMember separated coldSeparated stateOffset slotSymbol cellSymbol distinct
      relation reservedValid unlocked cold slotWritable cellWritable
  refine ⟨target, finalAllocation, stored, extension, related, walkExists, fun marked mark => ?_⟩
  obtain ⟨finalMemory, warm, finalUnlocked, marking, steps⟩ := filled marked mark
  refine ⟨finalMemory, warm, finalUnlocked, fun globalsReserved reach sourceMarked sourceMark => ?_,
    _, steps⟩
  obtain ⟨stateRelation, outside, initialized, final, afterFrame⟩ :=
    marking globalsReserved reach sourceMarked sourceMark
  refine ⟨stateRelation, outside, afterAgrees _ _ _ final
      fun entry member innerSlot innerCell innerSlotSymbol innerCellSymbol => ?_⟩
  have inside : ∀ {block}, (Global.ofProgram program.input).findSymbol entry.2.1 = some block ∨
      (Global.ofProgram program.input).findSymbol entry.2.2 = some block →
      reserved block ∧ block ≠ slot ∧ block ≠ cell := fun {block} symbol =>
    ⟨Classical.byContradiction fun outsideReserved =>
        symbol.elim (innerRelated.apart outsideReserved entry member).1
          (innerRelated.apart outsideReserved entry member).2,
      fun same => symbol.elim (fun found => (slotOutside.2 entry member).1 (same ▸ found))
        (fun found => (slotOutside.2 entry member).2 (same ▸ found)),
      fun same => symbol.elim (fun found => (cellOutside.2 entry member).1 (same ▸ found))
        (fun found => (cellOutside.2 entry member).2 (same ▸ found))⟩
  exact ⟨afterFrame.agrees innerSlot (inside (.inl innerSlotSymbol)),
    afterFrame.agrees innerCell (inside (.inr innerCellSymbol))⟩

/--
**The object once read of a cold or warm cell whose initializer reads once cells.**
`LocatedRecursiveWith.onceObjectReadLet` at `base := onceColdDispatcherAt program depth` (the read
runs at the runtime of depth `depth + 1`) and `dispatcherIds`, with, in place of the refinement of
the initializer at every world, `InitRunsWith program depth inner (fun _ _ _ => True)
initFunction initRun`: the run of the initializer from every world in which the cells of `inner`
are cold or warm against source cells holding their stored values. The premises on `inner` are
those of `LocatedRecursiveWith.onceInitRunsReadLet`: `inner` is cold or warm at the root frame
`⟨reserved, rootMemory, returnType⟩`, and the slot and the cell of the read and every block of
`kept` lie apart from the slots and cells of `inner` (a cold read runs the initializer, which may
write them). The block of every global symbol is `reserved`, or lies below the target frontier of
`rootAllocation` and outside the image of its embedding: the root frame of a read after other reads
keeps fewer blocks than the globals.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.LocatedRecursiveWith.onceObjectInitReadLet
    {program : CheckedProgram} {depth : Nat}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (onceColdDispatcherAt program (depth + 1)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (onceColdDispatcherAt program (depth + 1))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {statics inner : OnceStatics} {cells innerCells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering :
      ToClight.ofType LP64ClightContext.context surface =
        .ok (OnceHeaderClight.objectPointerType ids))
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (coldMember :
      (ids.onceCold, .function (.external external (OnceHeaderClight.parameterTypes ids)
        (OnceHeaderClight.objectPointerType ids) Clight.defaultCallingConvention)) ∈
        program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program (onceColdDispatcherAt program depth)).findFunction
          (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initReads : InitRunsWith program depth inner (fun _ _ _ => True) initFunction initRun)
    (initSilent : InitSilent program (onceColdDispatcherAt program depth) initFunction)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (coldCalls :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        cells name = none →
        CertiLean.Runtime.ClosedConstantRead initRun none state (some result) state' result)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value name))
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier = some block →
        reserved block ∨
          block.toNat < rootAllocation.targetNext.toNat ∧
            rootAllocation.embedding.Avoids (· = block))
    (innerRelated : inner.ColdOrWarm program.input innerCells reserved rootAllocation rootMemory)
    (innerFilled : ∀ name v, innerCells name = some v → v = inner.value name)
    (slotApart :
      ∀ block, (Global.ofProgram program.input).findSymbol slot = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (cellApart :
      ∀ block, (Global.ofProgram program.input).findSymbol cell = some block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptApart :
      ∀ block, kept block →
        ∀ entry ∈ inner.cells, (Global.ofProgram program.input).findSymbol entry.2.1 ≠ some block ∧
          (Global.ofProgram program.input).findSymbol entry.2.2 ≠ some block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
          GeneratedValueType result declaration.type ∧
          ∀ filledValue, cells name = some filledValue → state' = state ∧ result = filledValue)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (onceColdDispatcherAt program (depth + 1)) primitives dispatcherIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  LocatedRecursiveWith.onceReadLet_of_call valueShape surfaceEmission slotLowering readName
    notCurrent infoRequired callMode referenceMode parameters onceResolution cellIdentifiers
    slotResolution cellResolution initResolution notLocal namesNodup onceMember separated
    stateOffset initSymbol
    (fun _ state _ _ allocation memory slotBlock cellBlock call empty extension preserved
        notReserved slotSymbol slotReserved cellSymbol cellReserved distinct relation valid
        unlocked cellLoad slotWritable cellWritable => by
      cases coldCalls call empty with
      | initial run mark =>
          have slotWord : memory.validAccess .int64 slotBlock 0 .writable = true := by
            rw [← OnceStatics.slotChunk_of_isObject storedObject]
            exact slotWritable
          have globals :
              ∀ identifier block,
                (Global.ofProgram program.input).findSymbol identifier = some block →
                  LocalBlock targetLocals block ∨ reserved block ∨
                    block.toNat < rootAllocation.targetNext.toNat ∧
                      rootAllocation.embedding.Avoids (· = block) :=
            fun identifier block symbol => Or.inr (globalsReserved identifier block symbol)
          obtain ⟨target, finalAllocation, stored, laterExtension, related, walkExists, filled⟩ :=
            initReads.objectCallReturn (name := name)
              (reserved := fun block => LocalBlock targetLocals block ∨ reserved block ∨
                block.toNat < rootAllocation.targetNext.toNat ∧
                  rootAllocation.embedding.Avoids (· = block))
              run (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) globals
              ((innerRelated.transport extension preserved).mono fun _ member =>
                Or.inr (Or.inl member))
              innerFilled ⟨Or.inr (Or.inl slotReserved), slotApart slotBlock slotSymbol⟩
              ⟨Or.inr (Or.inl cellReserved), cellApart cellBlock cellSymbol⟩ initSilent initFound
              (initObject run) named namesNodup coldMember separated coldSeparated stateOffset
              slotSymbol cellSymbol distinct
              ⟨relation.sourceNext_eq, relation.targetNext_eq, relation.sourceWellFormed,
                fun address lower member => by
                  rcases member with isLocal | isReserved | ⟨below, avoided⟩
                  · exact relation.avoidsReserved address lower (.inl isLocal)
                  · exact relation.avoidsReserved address lower (.inr isReserved)
                  · exact BlockAllocation.Extends.avoids extension avoided
                      (fun _ same => same ▸ below) address lower rfl,
                relation.constructors⟩
              (fun block member => by
                rcases member with isLocal | isReserved | ⟨below, -⟩
                · exact valid block (.inl isLocal)
                · exact valid block (.inr isReserved)
                · show block.toNat < memory.nextBlock.toNat
                  rw [relation.targetNext_eq]
                  exact Nat.lt_of_lt_of_le below (BlockEmbedding.Extends.targetBound extension))
              unlocked cellLoad slotWord cellWritable
          obtain ⟨walked, walk⟩ := walkExists globals (reach run) _ mark
          obtain ⟨finalMemory, -, -, stateFinal, traces, steps⟩ := filled walked walk
          obtain ⟨stateRelation, outside, -⟩ := stateFinal globals (reach run) _ mark
          exact ⟨target, finalAllocation, finalMemory, laterExtension, related,
            outside.mono fun block member => member.elim
              (fun isLocal => ⟨⟨Or.inl isLocal, innerRelated.apart (notReserved isLocal)⟩,
                fun equal => notReserved isLocal (equal ▸ slotReserved),
                fun equal => notReserved isLocal (equal ▸ cellReserved)⟩)
              (fun isKept => ⟨⟨Or.inr (Or.inl (keptReserved block isKept)), keptApart block isKept⟩,
                fun equal => (keptOutside block isKept).1 (equal ▸ slotSymbol),
                fun equal => (keptOutside block isKept).2 (equal ▸ cellSymbol)⟩),
            ⟨stateRelation.sourceNext_eq, stateRelation.targetNext_eq,
              stateRelation.sourceWellFormed,
              fun address lower member => stateRelation.avoidsReserved address lower
                (member.imp_right .inl),
              stateRelation.constructors⟩,
            traces, fun temps temporary continuation =>
              steps lowered.function temporary targetLocals temps continuation⟩)
    cellsRelated member keptReserved reads preserves nextRecursive

namespace Closing.Input

variable {input : Input}

/--
**An object once read from a cold or a warm cell whose initializer reads once cells.**
`ObjectColdRead.located` at the runtime of depth `depth + 1`
(`onceColdDispatcherAt input.program (depth + 1)`), with the initializer `initRun` of the read
meeting `InitRunsWith input.program depth ⟨inner, statics.value⟩ (fun _ _ _ => True)` in place of a
run of `read.initFunction` at `dispatcher input.program` at every world: a recursive simulation of
`next` at the root frame of the `reserved` blocks other than the slot and the cell of the read and
the slots and cells of `inner` extends to `let x := c; next` at the root frame `⟨reserved,
rootMemory, returnType⟩`, when the cells `inner` are cold or warm at `reserved` against source
cells holding their stored values and each is apart from the cell of the read, and the block of
every global symbol is `reserved` or lies below the target frontier of `rootAllocation` outside the
image of its embedding. The step is `LocatedRecursiveWith.onceObjectInitReadLet`.
-/
theorem ObjectColdRead.locatedRunsWith (read : ObjectColdRead input) {depth : Nat}
    {statics : OnceStatics} {cells innerCells : Name → Option SourceValue}
    {inner : List (Name × Clight.Ident × Clight.Ident)}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])) →
        ClightSemantics.State
          (clightModel input.program (onceColdDispatcherAt input.program (depth + 1))) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {next : Code .impure}
    (loweredFunction : lowered.function = input.function)
    (initFound : inits read.name = some initRun)
    (initReads :
      InitRunsWith input.program depth ⟨inner, statics.value⟩ (fun _ _ _ => True)
        read.initFunction initRun)
    (initKeeps :
      ∀ {state initialized result}, initRun state initialized result →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized result}, initRun state initialized result →
        GeneratedValueType result read.declaration.type)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (storedTyped :
      ∀ value, cells read.name = some value → GeneratedValueType value read.declaration.type)
    (member : (read.name, read.slot, read.cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value read.name))
    (related : statics.ColdOrWarm input.program.input cells reserved rootAllocation rootMemory)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram input.program.input).findSymbol identifier = some block →
          reserved block ∨
            block.toNat < rootAllocation.targetNext.toNat ∧
              rootAllocation.embedding.Avoids (· = block))
    (innerRelated :
      (OnceStatics.mk inner statics.value).ColdOrWarm input.program.input innerCells reserved
        rootAllocation rootMemory)
    (innerFilled : ∀ name v, innerCells name = some v → v = statics.value name)
    (ownApart :
      ∀ entry ∈ inner, ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (nextRecursive :
      LocatedRecursiveWith
        (some ⟨fun block => (reserved block ∧
          (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
            (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block) ∧
          ∀ entry ∈ inner,
            (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
              (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block,
          rootMemory, returnType⟩) none
        input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
      input.program (onceColdDispatcherAt input.program (depth + 1))
      ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
      dispatcherIds input.directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let read.declaration next) clightTail root := by
  have facts := of_onceReadCheck read.checked
  obtain ⟨info, required, callMode, referenceMode, parameters, slotResolution,
    cellResolution, initResolution⟩ := facts.info
  have namesNodup : (input.program.input.definitions.map Prod.fst).Nodup :=
    input.programCertificate.definitionNamesNodup
  obtain ⟨_, named, coldMember⟩ := input.objectOnceColdMember
  have coldSeparated :
      (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").onceCold ∉
        [(lp64OnceIds "lean_obj_once" "lean_obj_once_cold").slotParameter,
          (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").cellParameter,
          (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").initParameter] := by
    show LP64ClightContext.sourceIdentifier "lean_obj_once_cold" ∉
      [LP64ClightContext.sourceIdentifier "loc", LP64ClightContext.sourceIdentifier "tok",
        LP64ClightContext.sourceIdentifier "init"]
    decide +kernel
  let initTarget :=
    (Laws.globalEnvironment input.program (onceColdDispatcherAt input.program depth)
      rootMemory).resolveFunctionMemberWithoutLocals namesNodup
      (input.lowered_function_mem read.initDefined)
  exact LocatedRecursiveWith.onceObjectInitReadLet
    (ids := lp64OnceIds "lean_obj_once" "lean_obj_once_cold") (statics := statics)
    (inner := ⟨inner, statics.value⟩) (cells := cells) (innerCells := innerCells)
    facts.valueShape read.surfaceEmission read.slotLowering facts.readName facts.notCurrent
    required callMode referenceMode parameters rfl rfl slotResolution cellResolution
    initResolution (loweredFunction ▸ facts.notLocal) namesNodup
    (input.lowered_function_mem read.onceDefined)
    (lp64OnceIds_separated "lean_obj_once" "lean_obj_once_cold")
    (lp64OnceIds_stateOffset "lean_obj_once" "lean_obj_once_cold" input.inlineClosure)
    named coldMember coldSeparated initTarget.symbol initTarget.findFunction initReads
    (OnceColdRuntimeLayer.InitSilent.of_trace_eq (onceColdDispatcherAt_trace _ depth))
    initObject reach
    (fun call empty => by
      rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
      · rw [CertiLean.Runtime.Primitives.withOnceCells_call_cold empty initFound] at prim
        exact prim.2
      · rw [List.mem_singleton] at dMember
        subst dMember
        exact absurd named.symm facts.notOwn)
    related member storedObject globalsReserved innerRelated innerFilled
    (fun _ symbol entry member => (ownApart entry member).symm.blocks (.inl symbol))
    (fun _ symbol entry member => (ownApart entry member).symm.blocks (.inr symbol))
    (fun _ kept => kept.1.1) (fun _ kept => kept.2) (fun _ kept => kept.1.2)
    (fun call => by
      rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
      · exact CertiLean.Runtime.Primitives.withOnceCells_reads initFound initKeeps initTyped
          storedTyped prim
      · rw [List.mem_singleton] at dMember
        subst dMember
        exact absurd named.symm facts.notOwn)
    trivial nextRecursive

/--
**A chain of object once reads whose initializers read once cells.**
`ObjectColdRead.locatedRunsWith` for each read of `reads` in turn, the initializer of `read` meeting
`InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)` at the source run
`initRun read`: a recursive simulation of `next` at the root frame of the blocks of `reserved` that
the reads keep (one read after the other, the blocks other than its slot and its cell and the slots
and the cells of `inner read`) extends to the `let`s of `reads` followed by `next` at the root frame
`⟨reserved, rootMemory, returnType⟩`. The premises: the reads are cold or warm at `reserved`
against `cells` and the cells of their initializers against `innerCells`, both holding the values
`value`; the cell of each read is apart from the cells that its initializer reads, and the cells
of two reads and of their initializers are apart; the blocks of `reserved` lie below the target
frontier of `rootAllocation` outside the image of its embedding, and the block of every global
symbol is `reserved` or lies there too.
-/
theorem ObjectColdRead.chainRunsWith {depth : Nat} {value : Name → SourceValue}
    {cells innerCells : Name → Option SourceValue}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcherAt input.program (depth + 1)))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])) →
        ClightSemantics.State
          (clightModel input.program (onceColdDispatcherAt input.program (depth + 1))) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {rootMemory : Memory.State} {returnType : Expr} {next : Code .impure}
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (loweredFunction : lowered.function = input.function)
    (filled : ∀ name v, cells name = some v → v = value name)
    (innerFilled : ∀ name v, innerCells name = some v → v = value name) :
    ∀ (reads : List (ObjectColdRead input)) (reserved : Block → Prop),
      (∀ read ∈ reads, inits read.name = some (initRun read)) →
      (∀ read ∈ reads,
        InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (initRun read)) →
      (∀ read ∈ reads, ∀ {state initialized result}, initRun read state initialized result →
        initialized.locals = state.locals ∧ GeneratedValueType result read.declaration.type ∧
          CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result) →
      (∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name)) →
      (∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry) →
      reads.Pairwise (fun first second =>
        ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
            (second.name, second.slot, second.cell) ∧
          (∀ later ∈ inner second,
            ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
          ∀ earlier ∈ inner first,
            ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
              ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later) →
      (OnceStatics.mk (reads.map (fun read => (read.name, read.slot, read.cell))) value).ColdOrWarm
        input.program.input cells reserved rootAllocation rootMemory →
      (OnceStatics.mk (reads.flatMap inner) value).ColdOrWarm
        input.program.input innerCells reserved rootAllocation rootMemory →
      (∀ block, reserved block → block.toNat < rootAllocation.targetNext.toNat) →
      rootAllocation.embedding.Avoids reserved →
      (∀ identifier block,
        (Global.ofProgram input.program.input).findSymbol identifier = some block →
          reserved block ∨
            block.toNat < rootAllocation.targetNext.toNat ∧
              rootAllocation.embedding.Avoids (· = block)) →
      LocatedRecursiveWith
        (some ⟨reads.foldl (fun kept read block => (kept block ∧
            (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
              (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block) ∧
            ∀ entry ∈ inner read,
              (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
                (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block)
          reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcherAt input.program (depth + 1))
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation
        (reads.foldr (fun read next => .let read.declaration next) next) clightTail root := by
  intro reads
  induction reads with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ nextRecursive
      exact nextRecursive
  | cons read reads restLocated =>
      intro reserved initFound initReads initFacts valueFacts ownApart apart readsRelated
        innerRelated below avoided globals nextRecursive
      have head : read ∈ read :: reads := List.mem_cons_self
      obtain ⟨apartHead, apartRest⟩ := List.pairwise_cons.mp apart
      let kept : Block → Prop := fun block => (reserved block ∧
          (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
            (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block) ∧
          ∀ entry ∈ inner read,
            (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
              (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block
      have far : ∀ later ∈ reads.map (fun read => (read.name, read.slot, read.cell)) ++
            reads.flatMap inner,
          ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) later ∧
            ∀ earlier ∈ inner read, ScalarColdRead.EntriesApart earlier later := by
        intro later member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp member
          obtain ⟨entries, -, earlierApart⟩ := apartHead second secondMember
          exact ⟨entries, fun earlier earlierMember => (earlierApart earlier earlierMember).1⟩
        · obtain ⟨second, secondMember, laterMember⟩ := List.mem_flatMap.mp member
          obtain ⟨-, laterApart, earlierApart⟩ := apartHead second secondMember
          exact ⟨laterApart later laterMember,
            fun earlier earlierMember => (earlierApart earlier earlierMember).2 later laterMember⟩
      have shrink : ∀ {entries table : List (Name × Clight.Ident × Clight.Ident)}
          {source : Name → Option SourceValue},
          (∀ later ∈ entries, later ∈ table ∧
            ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) later ∧
              ∀ earlier ∈ inner read, ScalarColdRead.EntriesApart earlier later) →
          (OnceStatics.mk table value).ColdOrWarm input.program.input source reserved
            rootAllocation rootMemory →
          (OnceStatics.mk entries value).ColdOrWarm input.program.input source kept
            rootAllocation rootMemory := by
        intro entries table source within related later member
        obtain ⟨tableMember, headApart, innerApart⟩ := within later member
        obtain ⟨slotBlock, cellBlock, slotSymbol, slotReserved, cellSymbol, cellReserved,
          rest⟩ := related later tableMember
        exact ⟨slotBlock, cellBlock, slotSymbol,
          ⟨⟨slotReserved, headApart.blocks (.inl slotSymbol)⟩,
            fun earlier earlierMember => (innerApart earlier earlierMember).blocks
              (.inl slotSymbol)⟩,
          cellSymbol,
          ⟨⟨cellReserved, headApart.blocks (.inr cellSymbol)⟩,
            fun earlier earlierMember => (innerApart earlier earlierMember).blocks
              (.inr cellSymbol)⟩,
          rest⟩
      have restReads :=
        shrink (entries := reads.map (fun read => (read.name, read.slot, read.cell)))
        (table := (read :: reads).map (fun read => (read.name, read.slot, read.cell)))
        (fun later member => ⟨by rw [List.map_cons]; exact List.mem_cons_of_mem _ member,
          far later (List.mem_append_left _ member)⟩) readsRelated
      have restInner := shrink (entries := reads.flatMap inner)
        (table := (read :: reads).flatMap inner)
        (fun later member => ⟨by rw [List.flatMap_cons]; exact List.mem_append_right _ member,
          far later (List.mem_append_right _ member)⟩) innerRelated
      have keptGlobals :
          ∀ identifier block,
            (Global.ofProgram input.program.input).findSymbol identifier = some block →
              kept block ∨
                block.toNat < rootAllocation.targetNext.toNat ∧
                  rootAllocation.embedding.Avoids (· = block) := by
        intro identifier block symbol
        rcases globals identifier block symbol with isReserved | outside
        · by_cases isKept : kept block
          · exact .inl isKept
          · exact .inr ⟨below block isReserved, fun address lower same =>
              avoided address lower (by rw [same]; exact isReserved)⟩
        · exact .inr outside
      obtain ⟨initKeeps, initTyped, initObject, reach⟩ :=
        (⟨fun run => (initFacts read head run).1, fun run => (initFacts read head run).2.1,
          fun run => (initFacts read head run).2.2.1, fun run => (initFacts read head run).2.2.2⟩ :
          (∀ {state initialized result}, initRun read state initialized result →
            initialized.locals = state.locals) ∧
          (∀ {state initialized result}, initRun read state initialized result →
            GeneratedValueType result read.declaration.type) ∧
          (∀ {state initialized result}, initRun read state initialized result →
            CertiLean.Runtime.Value.IsObject result) ∧
          (∀ {state initialized result}, initRun read state initialized result →
            ConstructorReach initialized.heap result))
      exact read.locatedRunsWith
        (statics := ⟨(read :: reads).map (fun read => (read.name, read.slot, read.cell)), value⟩)
        (inner := inner read) (innerCells := innerCells) loweredFunction (initFound read head)
        (initReads read head) initKeeps initTyped initObject reach
        (fun stored found => filled _ stored found ▸ (valueFacts read head).1)
        (List.mem_map_of_mem head) (valueFacts read head).2 readsRelated globals
        (fun entry member => innerRelated entry
          (by rw [List.flatMap_cons]; exact List.mem_append_left _ member))
        innerFilled (ownApart read head)
        (restLocated kept
          (fun other member => initFound other (List.mem_cons_of_mem _ member))
          (fun other member => initReads other (List.mem_cons_of_mem _ member))
          (fun other member => initFacts other (List.mem_cons_of_mem _ member))
          (fun other member => valueFacts other (List.mem_cons_of_mem _ member))
          (fun other member => ownApart other (List.mem_cons_of_mem _ member))
          apartRest restReads restInner (fun block isKept => below block isKept.1.1)
          (fun address lower isKept => avoided address lower isKept.1.1) keptGlobals
          nextRecursive)

end Closing.Input

/--
`OnceCellsCallRefines` at the runtime of depth `depth` (`onceColdDispatcherAt program depth`), with
the caller worlds and the kept blocks over a table `table` besides the cells `statics` of the
body: for every source cells `cells` that fill only names with an initializer in `inits`, every
terminating run of `code` in the source model `Primitives.withOnceCells cells inits` gives, for
every caller world that relates `state` at valid `reserved` blocks holding every global symbol,
in which `statics` is cold or warm against `cells` and `table` (the cells that the body and the
initializers of its cold cells write) is cold or warm against source cells `tableCells` holding its
stored values, a run of the call of `function` back to the caller frame that keeps
`table.OutsideCells program.input reserved`, relates `Source.Model.leave state bodyState`, and
returns a word related to the result, of the generated type of the result type of `declaration`.
-/
def OnceCellsCallRefinesAt (program : CheckedProgram) (depth : Nat) (statics table : OnceStatics)
    (inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (cells : Name → Option SourceValue),
    (∀ name, (cells name).isSome = true → (inits name).isSome = true) →
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (tableCells : Name → Option SourceValue) (argumentValues : List Value)
      (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcherAt program depth)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      (∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block) →
      statics.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name value, cells name = some value → value = statics.value name) →
      table.ColdOrWarm program.input tableCells reserved allocation memory →
      (∀ name value, tableCells name = some value → value = table.value name) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (onceColdDispatcherAt program depth) memory
        (function.parameters.map Prod.snd) argumentValues →
      ClightCallReturns program (onceColdDispatcherAt program depth) dispatcherIds
          (table.OutsideCells program.input reserved) reserved function argumentValues caller
          callerLocals callerTemps continuation temporary memory allocation
          (GeneratedValueType · declaration.type) (Source.Model.leave state bodyState) result

/-- **Depth 1 over the cells of the body is the object cold claim.** `OnceCellsCallRefinesAt` at
depth 1 with the table `statics` itself is `OnceCellsCallRefines` at `statics`: the table is cold
or warm against the cells of the caller world. -/
theorem OnceCellsCallRefinesAt.cells {program : CheckedProgram} {statics : OnceStatics}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : OnceCellsCallRefinesAt program 1 statics statics inits function declaration code) :
    OnceCellsCallRefines program statics inits function declaration code :=
  fun cells cellsWithin arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid globalsReserved coldOrWarm filled related casted =>
  refines cells cellsWithin arguments state entryState result bodyState typed bound execution
    reserved allocation memory cells argumentValues caller callerLocals callerTemps continuation
    temporary relation valid globalsReserved coldOrWarm filled coldOrWarm filled related casted

/-- The source runs of the body `code` of the declaration `declaration` in the model of the once
cells and their initializers `inits`, at every cell contents that hold the values `value`: from
`state`, for every source cells `cells` that fill only names with an initializer in `inits` and
hold the values of `value`, the body runs in the frame `Source.Model.enter state` in the model of
`Source.Model.prims.withOnceCells cells inits` whose calls of `declaration` run its body, returns
`result` in a state `bodyState`, and `initialized` is `Source.Model.leave state bodyState`. -/
def CellsRun
    (inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (value : Name → SourceValue) (declaration : Decl .impure) (code : Code .impure)
    (state initialized : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  ∀ cells : Name → Option SourceValue,
    (∀ name, (cells name).isSome = true → (inits name).isSome = true) →
    (∀ name v, cells name = some v → v = value name) →
    ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        .empty (Source.Model.enter state) code (.returned result bodyState) ∧
      Source.Model.leave state bodyState = initialized

/-- **The object initializer from the object claim of its body.** An initializer `initFunction`
without parameters that is the generated function of a declaration `declaration` without
parameters, whose claim `OnceCellsCallRefinesAt program depth statics table inits` holds on its
body `code`, meets `InitRunsWith program depth table` with no final fact at the source runs of the
body in the model of the once cells and their initializers: from `state`, for every source cells
`cells` that fill only names with an initializer in `inits` and hold the stored values of
`table`, the body runs from `Source.Model.enter state` to a return of `result` in `bodyState`, and
`initialized` is `Source.Model.leave state bodyState`. The table `table` holds the cells of the
body (`within`, `sameValue`), each with an initializer (`covered`); the cells of the caller world
are restricted to the names with an initializer. -/
theorem InitRunsWith.of_cellsCallRefinesAt {program : CheckedProgram} {depth : Nat}
    {statics table : OnceStatics}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initFunction : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (parameters : initFunction.parameters = [])
    (noParams : declaration.params.toList = [])
    (within : ∀ entry ∈ statics.cells, entry ∈ table.cells)
    (sameValue : statics.value = table.value)
    (covered : ∀ entry ∈ statics.cells, (inits entry.1).isSome = true)
    (refines :
      OnceCellsCallRefinesAt program depth statics table inits initFunction declaration code) :
    InitRunsWith program depth table (fun _ _ _ => True) initFunction
      (CellsRun inits table.value declaration code) := by
  refine ⟨parameters, fun {state initialized result} run reserved allocation memory cells caller
    callerLocals callerTemps continuation temporary related valid globalsReserved coldOrWarm
    filled => ?_⟩
  let restricted : Name → Option SourceValue := fun name =>
    if (inits name).isSome = true then cells name else none
  have restrictedWithin :
      ∀ name, (restricted name).isSome = true → (inits name).isSome = true := by
    intro name some
    by_cases set : (inits name).isSome = true
    · exact set
    · simp only [restricted, ite_eq_right set] at some
      cases some
  have restrictedFilled : ∀ name v, restricted name = some v → v = table.value name := by
    intro name v found
    by_cases set : (inits name).isSome = true
    · simp only [restricted, ite_eq_left set] at found
      exact filled name v found
    · simp only [restricted, ite_eq_right set] at found
      cases found
  have staticsRelated :
      statics.ColdOrWarm program.input restricted reserved allocation memory := by
    intro entry member
    obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, rest⟩ :=
      coldOrWarm entry (within entry member)
    have same : restricted entry.1 = cells entry.1 := ite_eq_left (covered entry member)
    refine ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, ?_⟩
    rw [same, sameValue]
    exact rest
  obtain ⟨bodyState, execution, left⟩ := run restricted restrictedWithin restrictedFilled
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    refines restricted restrictedWithin [] state (Source.Model.enter state) result bodyState
      (by rw [noParams]; exact .nil) (by rw [noParams]; rfl) execution reserved allocation memory
      cells [] caller callerLocals callerTemps continuation temporary related valid
      globalsReserved staticsRelated
      (fun name v found => by rw [sameValue]; exact restrictedFilled name v found) coldOrWarm
      filled .nil
      (by rw [parameters]; exact .nil)
  rw [left] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, trivial, valueRelated⟩

/-- **Bodies of constructors and cold reads keep constructor values in every cell model.** Let
`constructorsCheck names []` accept the body `code` of the declaration `declaration`, let
`declaration` not be one of `names`, and let every name of `names` have an initializer in `inits`
that satisfies `KeepsReach`. Then the runs `CellsRun inits value declaration code` satisfy
`KeepsReach`: they keep the local variables, keep every value that reaches only constructors
below the next address, and return such a value. The proof takes the run at the cells that are
all empty, in which every call of a name of `names` is a cold read of its cell
(`withOnceCells_cellsReach`, `constructorsCheck_keepsReach`). Every table, initializer and body. -/
theorem CellsRun.keepsReach
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {value : Name → SourceValue} {declaration : Decl .impure} {code : Code .impure}
    {names : List Name}
    (cold : ∀ name ∈ names, ∃ init, inits name = some init ∧ KeepsReach init)
    (fresh : declaration.name ∉ names) (checked : constructorsCheck names [] code = true) :
    KeepsReach (CellsRun inits value declaration code) := by
  intro before after result run
  obtain ⟨bodyState, execution, left⟩ :=
    run (fun _ => none) (fun _ found => by simp at found) (fun _ _ found => by simp at found)
  refine constructorsCheck_keepsReach
    (primitives :=
      (Source.Model.prims.withOnceCells (fun _ => none) inits).closeCalls [declaration])
    rfl rfl ?_ checked ⟨bodyState, execution, left.symm⟩
  intro cell member state final read call
  rcases Source.closedCall_cases call with prim | ⟨other, otherMember, named, -⟩
  · exact withOnceCells_cellsReach (fun name member => ⟨rfl, cold name member⟩) cell member prim
  · obtain rfl := List.mem_singleton.mp otherMember
    exact absurd (named ▸ member) fresh

/-- **Small `Int` literals keep constructor values.** The source runs `ClosedInitRun declaration
code` of a closed term whose body `intLiteral?` accepts, with a declaration not named
`Int.ofNat`, satisfy `KeepsReach`: each keeps the state and returns a tagged value
(`ClosedInitRun.of_intLiteral`). Every such closed term. -/
theorem KeepsReach.of_intLiteral {declaration : Decl .impure} {code : Code .impure} {n : Nat}
    (literal : intLiteral? code = some n) (other : declaration.name ≠ ``Int.ofNat) :
    KeepsReach (ClosedInitRun declaration code) := by
  intro before after result run
  obtain ⟨-, rfl, rfl⟩ := ClosedInitRun.of_intLiteral literal other run
  exact ⟨rfl, fun _ reach => reach, .tagged n⟩

/-- **The facts of an object initializer run that keeps constructor values.** Every run of an
initializer `init` that satisfies `KeepsReach`, at an IR type `type` lowered to an object pointer,
keeps the local variables and returns a value of type `type` that is an object and reaches only
constructors in the final heap: the run premise of the object once reads. Every initializer. -/
theorem KeepsReach.objectFacts
    {init : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (keeps : KeepsReach init) {type : Lean.Expr}
    (object : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : init state initialized result) :
    initialized.locals = state.locals ∧ GeneratedValueType result type ∧
      CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result := by
  obtain ⟨locals, -, reach⟩ := keeps run
  have heap := reach.mono fun _ _ found => reachHeap_some found
  exact ⟨locals, (heap.typed object).1, (heap.typed object).2, heap⟩

namespace Closing.Input

variable {input : Input}

/--
`ready.ObjectReadsLeaf body links depth reads inner code`: `code` is the `let`s of object once
reads `leafReads`, all reads of `reads`, followed by a body `next` certified at the runtime of
depth `depth + 1` under the closed calls of the declaration and the C functions `links`
(`CalleeBodyReady`), where the cells of two reads of `leafReads` and of their initializers (the
cells `inner` of a read) are apart. A leaf of the `cases` tree of
`CalleeEntryReady.onceObjectCasesCallRefines`.
-/
def CalleeEntryReady.ObjectReadsLeaf (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function)) (depth : Nat) (reads : List (ObjectColdRead input))
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (code : Code .impure) : Prop :=
  ∃ (leafReads : List (ObjectColdRead input)) (next : Code .impure),
    code = leafReads.foldr (fun read next => .let read.declaration next) next ∧
    (∀ read ∈ leafReads, read ∈ reads) ∧
    leafReads.Pairwise (fun first second =>
      ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
          (second.name, second.slot, second.cell) ∧
        (∀ later ∈ inner second,
          ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
        ∀ earlier ∈ inner first,
          ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
            ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later) ∧
    CalleeBodyReady input.programCertificate input.program
      (onceColdDispatcherAt input.program (depth + 1))
      dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      (fun name => links.lookup name)
      (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next

/--
**The body of a declaration whose `cases` arms start with object once reads refines under its
closed calls (compiler IR → C refinement at the runtime of depth `depth + 1`).** Let the body `input.code` be a
tree of `cases` on byte locals (`ByteCasesTree`) whose leaves are `let`s of object once reads of
`reads` followed by a certified body (`CalleeEntryReady.ObjectReadsLeaf`), with the initializer of
each read `read` meeting `InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)`
at the source run `initRun read`, the cell of each read apart from the cells that its initializer
reads (`ownApart`). Then the function refines the body over the table of the reads from every
caller world in which the table of the reads followed by the cells of their initializers is cold
or warm, keeping the blocks outside that table (`OnceCellsCallRefinesAt`). Each leaf is
`ObjectColdRead.chainRunsWith` at its own reads, whose continuation runs at the root frame of the
blocks outside the whole table (`LocatedRecursiveWith.widenFrame`); the `cases` are
`ByteCasesTree.located`. The reads of different leaves may read the same cells. Every program,
tree, chain of reads and initializer.
-/
theorem CalleeEntryReady.onceObjectCasesCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    (reads : List (ObjectColdRead input))
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (tree :
      ByteCasesTree input.directContext (ready.ObjectReadsLeaf body links depth reads inner)
        input.code)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (ownApart :
      ∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (initFound : ∀ read ∈ reads, inits read.name = some (initRun read))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (initReads :
      ∀ read ∈ reads,
        InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (initRun read))
    (initFacts :
      ∀ read ∈ reads, ∀ {state initialized result}, initRun read state initialized result →
        initialized.locals = state.locals ∧ GeneratedValueType result read.declaration.type ∧
          CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result) :
    OnceCellsCallRefinesAt input.program (depth + 1)
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner, value⟩
      inits input.function input.declaration input.code := by
  intro cells cellsWithin arguments state entryState result bodyState typed bound execution
    reserved allocation memory tableCells argumentValues caller callerLocals callerTemps
    continuation temporary relation reservedValid globalsReserved coldOrWarm filled tableRelated
    tableFilled related casted
  have noInit : ∀ name, (inits name).isSome = false → cells name = none ∧ inits name = none :=
    fun name unset => by
      have initNone : inits name = none := Option.isNone_iff_eq_none.mp (by simpa using unset)
      refine ⟨?_, initNone⟩
      cases found : cells name with
      | none => rfl
      | some _ =>
        have := cellsWithin name (by rw [found]; rfl)
        rw [initNone] at this
        cases this
  have cellsReady := fun (next : Code .impure)
      (bodyReady :
        CalleeBodyReady input.programCertificate input.program
          (onceColdDispatcherAt input.program (depth + 1))
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (fun name => links.lookup name)
          (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1)))
          next) =>
    CalleeBodyReadyWith.withCall
      (call :=
        ((Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [input.declaration])).withOnceCells cells inits).call)
      (fun name => (inits name).isSome)
      (fun name unset _ _ _ _ step => by
        obtain ⟨empty, initNone⟩ := noInit name unset
        rw [CertiLean.Runtime.Primitives.withOnceCells_call_other empty initNone] at step
        exact step)
      (fun other otherInfo cName set otherRequired => by
        obtain ⟨read, -, named⟩ := initsAt other set
        subst named
        obtain ⟨info, required, callMode, -⟩ := (of_onceReadCheck read.checked).info
        have : otherInfo = info := Except.ok.inj (otherRequired.symm.trans required)
        subst this
        rw [callMode]
        exact fun mode => nomatch mode)
      (fun other set => by
        obtain ⟨read, member, named⟩ := initsAt other set
        subst named
        exact unlinked read member)
      bodyReady
  have returns :
      ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code :=
    (ready.callee body input.program
      (onceColdDispatcherAt input.program (depth + 1))).returnTypesReady
  have nextReturns :
      ∀ (reads : List (ObjectColdRead input)) {next : Code .impure},
        ReturnTypeReadiness.CodeReady input.directContext input.declaration.type
            (reads.foldr (fun read next => .let read.declaration next) next) →
          ReturnTypeReadiness.CodeReady input.directContext input.declaration.type next := by
    intro reads next
    induction reads with
    | nil => exact id
    | cons _ reads restReturns => exact fun ready => restReturns ready.letDecl_next
  have nextJoins :
      ∀ (reads : List (ObjectColdRead input)) {next : Code .impure},
        Direct.emitJoinPoints input.directContext next = .ok [] →
          Direct.emitJoinPoints input.directContext
            (reads.foldr (fun read next => .let read.declaration next) next) = .ok [] := by
    intro reads next joins
    induction reads with
    | nil => exact joins
    | cons _ reads restJoins =>
      simp only [List.foldr, Direct.emitJoinPoints]
      exact restJoins
  have toKept :
      ∀ (reads : List (ObjectColdRead input)) (reserved : Block → Prop) (block : Block),
        (OnceStatics.mk (reads.map (fun read => (read.name, read.slot, read.cell)) ++
            reads.flatMap inner) value).OutsideCells input.program.input reserved block →
          reads.foldl (fun kept read block => (kept block ∧
              (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
                (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block) ∧
              ∀ entry ∈ inner read,
                (Global.ofProgram input.program.input).findSymbol entry.2.1 ≠ some block ∧
                  (Global.ofProgram input.program.input).findSymbol entry.2.2 ≠ some block)
            reserved block := by
    intro reads
    induction reads with
    | nil => exact fun _ _ outside => outside.1
    | cons read reads restKept =>
      exact fun _ block outside =>
        restKept _ block
          ⟨⟨⟨outside.1, outside.2 _ (List.mem_append_left _ (List.mem_map_of_mem
              List.mem_cons_self))⟩,
            fun entry member => outside.2 entry (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨read, List.mem_cons_self, member⟩))⟩,
          fun entry member => by
            rcases List.mem_append.mp member with member | member
            · obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp member
              exact outside.2 _ (List.mem_append_left _
                (List.mem_map_of_mem (List.mem_cons_of_mem _ secondMember)))
            · obtain ⟨second, secondMember, laterMember⟩ := List.mem_flatMap.mp member
              exact outside.2 _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨second, List.mem_cons_of_mem _ secondMember, laterMember⟩))⟩
  have subTable :
      ∀ leafReads : List (ObjectColdRead input), (∀ read ∈ leafReads, read ∈ reads) →
        ∀ entry ∈ leafReads.map (fun read => (read.name, read.slot, read.cell)) ++
            leafReads.flatMap inner,
          entry ∈ reads.map (fun read => (read.name, read.slot, read.cell)) ++
            reads.flatMap inner := by
    intro leafReads sub entry member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨read, readMember, rfl⟩ := List.mem_map.mp member
      exact List.mem_append_left _ (List.mem_map_of_mem (sub read readMember))
    · obtain ⟨read, readMember, innerMember⟩ := List.mem_flatMap.mp member
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨read, sub read readMember, innerMember⟩)
  have refined := ready.callsRefine_links linked (onceColdDispatcherAt input.program (depth + 1))
    dispatcherIds
    (primitives :=
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).withOnceCells
        cells inits)
    fun name _ _ _ _ isLinked call => by
      have unset : (inits name).isSome = false := by
        cases found : inits name with
        | none => rfl
        | some _ =>
          obtain ⟨read, member, named⟩ := initsAt name (by rw [found]; rfl)
          subst named
          rw [unlinked read member] at isLinked
          cases isLinked
      obtain ⟨empty, initNone⟩ := noInit name unset
      rw [CertiLean.Runtime.Primitives.withOnceCells_call_other empty initNone] at call
      exact call
  have compatibility :
      NatLiteralTargetCompatibility input.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
      finalRelation, resultRelated, resultTyped⟩ :=
    (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))).callRun_kept
      (kept := (OnceStatics.mk (reads.map (fun read => (read.name, read.slot, read.cell)) ++
        reads.flatMap inner) value).OutsideCells input.program.input reserved)
      (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
      (fun _ _ rootAllocation rootExtension => by
        change LocatedRecursiveWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
        refine ByteCasesTree.located compatibility
          (fun _ leaf => by
            obtain ⟨leafReads, next, rfl, -, -, leafReady⟩ := leaf
            exact nextJoins leafReads leafReady.emitJoinPoints_eq)
          (fun _ leaf leafReturns armContinuation same => by
            obtain ⟨leafReads, next, rfl, sub, leafApart, leafReady⟩ := leaf
            rw [← same]
            exact LocatedRecursiveWith.intro
              fun premises located sourceTyped _ frameExtension preserved sourceExecution =>
              (ObjectColdRead.chainRunsWith inner initRun rfl filled tableFilled leafReads reserved
                (fun read member => initFound read (sub read member))
                (fun read member => initReads read (sub read member))
                (fun read member => initFacts read (sub read member))
                (fun read member => valueFacts read (sub read member))
                (fun read member => ownApart read (sub read member)) leafApart
                (fun entry member =>
                  (coldOrWarm.transport rootExtension
                    (Memory.State.PreservesReservedBlocks.refl _ _)) entry (by
                      obtain ⟨read, readMember, rfl⟩ := List.mem_map.mp member
                      exact List.mem_map_of_mem (sub read readMember)))
                (fun entry member =>
                  (tableRelated.transport rootExtension
                    (Memory.State.PreservesReservedBlocks.refl _ _)) entry
                    (subTable leafReads sub entry (List.mem_append_right _ member)))
                (fun block isReserved => by
                  have valid := reservedValid block isReserved
                  change block.toNat < memory.nextBlock.toNat at valid
                  rw [relation.targetNext_eq] at valid
                  exact Nat.lt_of_lt_of_le valid (BlockEmbedding.Extends.targetBound rootExtension))
                (relation.avoidsReserved_of_extends reservedValid rootExtension)
                (fun identifier block symbol => .inl (globalsReserved identifier block symbol))
                (LocatedRecursiveWith.widenFrame
                  (fun block outside =>
                    toKept leafReads reserved block
                      ⟨outside.1, fun entry member => outside.2 entry (subTable leafReads sub entry
                        member)⟩)
                  (CalleeBodyReady.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call)
                    refined
                    (fun _ _ => CallsRefineWith.entries_of_unmapped
                      (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined)
                    (cellsReady next leafReady) (nextReturns leafReads leafReturns)))).elim
                premises located sourceTyped trivial frameExtension preserved sourceExecution)
          tree returns _ rfl)
      bound
      (SourceStateTyped.of_bindParams
        (ready.callee body input.program
          (onceColdDispatcherAt input.program (depth + 1))).parameterTypes
        typed (SourceStateTyped.enter _ state) bound)
      trivial execution relation reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound)
        (ready.callee body input.program
          (onceColdDispatcherAt input.program (depth + 1))).parameters_length
        casted)
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept, finalRelation,
    resultRelated, resultTyped⟩

/--
**The body of a declaration that starts with object once reads whose initializers read once cells
refines under its closed calls (compiler IR → C refinement at the runtime of depth `depth + 1`).** The
statement of `CalleeEntryReady.onceObjectCallRefines` at `onceColdDispatcherAt input.program
(depth + 1)` for a body `let`s of the reads `reads` followed by `next`, with the initializer of
each read `read` meeting `InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)`
at the source run `initRun read` in place of a run of `read.initFunction` at `dispatcher
input.program`, when the cell of each read is apart from the cells that its initializer reads
(`ownApart`) and the cells of two reads and of their initializers are apart (`apart`): the
function refines the body over the table of the reads from every caller world in which the table
of the reads followed by the cells of their initializers is cold or warm
(`OnceCellsCallRefinesAt`): `CalleeEntryReady.onceObjectCasesCallRefines` at the tree of one
leaf, the reads `reads` followed by `next`.
-/
theorem CalleeEntryReady.onceObjectInitRunsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    (reads : List (ObjectColdRead input)) {next : Code .impure}
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = reads.foldr (fun read next => .let read.declaration next) next)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (ownApart :
      ∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (apart :
      reads.Pairwise (fun first second =>
        ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
            (second.name, second.slot, second.cell) ∧
          (∀ later ∈ inner second,
            ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
          ∀ earlier ∈ inner first,
            ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
              ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (initFound : ∀ read ∈ reads, inits read.name = some (initRun read))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (initReads :
      ∀ read ∈ reads,
        InitRunsWith input.program depth ⟨inner read, value⟩ (fun _ _ _ => True)
          read.initFunction (initRun read))
    (initFacts :
      ∀ read ∈ reads, ∀ {state initialized result}, initRun read state initialized result →
        initialized.locals = state.locals ∧ GeneratedValueType result read.declaration.type ∧
          CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result) :
    OnceCellsCallRefinesAt input.program (depth + 1)
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner, value⟩
      inits input.function input.declaration input.code :=
  ready.onceObjectCasesCallRefines body links linked reads inner
    (.leaf ⟨reads, next, shape, fun _ member => member, apart, bodyReady⟩) unlinked ownApart value
    valueFacts initRun initFound initsAt initReads initFacts

/--
**The object cold claim at byte cases trees of reads whose initializers refine their source runs,
at depth 1.** `onceObjectCasesCallRefines` at depth 0 with no inner cells, where each initializer
satisfies `ObjectInitRefines` (`InitRunsWith.of_objectInitRefines`): the claim
`OnceCellsCallRefinesAt` at the runtime `onceColdDispatcherAt input.program 1` over the cells of
the reads, as statics and as table. This holds for every program certify accepts.
-/
theorem CalleeEntryReady.onceObjectInitCasesCallRefinesAt (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (reads : List (ObjectColdRead input))
    (tree :
      ByteCasesTree input.directContext (ready.ObjectReadsLeaf body links 0 reads (fun _ => []))
        input.code)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (initFound : ∀ read ∈ reads, inits read.name = some (initRun read))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (init : ∀ read ∈ reads,
      ObjectInitRefines input.program read.initFunction (initRun read) read.declaration.type) :
    OnceCellsCallRefinesAt input.program 1
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      inits input.function input.declaration input.code := by
  have refines := ready.onceObjectCasesCallRefines body links linked reads (fun _ => []) tree
    unlinked (fun _ _ _ absent => by simp at absent) value valueFacts initRun initFound initsAt
    (fun read member => InitRunsWith.of_objectInitRefines (init read member))
    (fun read member _ _ _ run => ((init read member).2 run).2)
  have noInner : reads.flatMap (fun _ => ([] : List (Name × Clight.Ident × Clight.Ident))) = [] := by
    simp
  rw [noInner, List.append_nil] at refines
  exact refines

/--
**The body of a declaration whose `cases` arms start with object once reads of initializers that
read no once cell refines under its closed calls (compiler IR → C refinement).** Let the body `input.code` be a
tree of `cases` on byte locals (`ByteCasesTree`) whose leaves are `let`s of object once reads of
`reads` followed by a certified body at the runtime of depth 1
(`CalleeEntryReady.ObjectReadsLeaf` at depth 0, with no inner cells), with the initializer of
each read `read` meeting `ObjectInitRefines` at the source run `initRun read`. Then the claim of
certify `OnceCellsCallRefines` holds over the table of the reads: it is
`CalleeEntryReady.onceObjectCasesCallRefines` at depth 0 (`InitRunsWith.of_objectInitRefines`)
over the table of the reads alone (`OnceCellsCallRefinesAt.cells`). The reads of different leaves
may read the same cells. Every program, tree, chain of reads and initializer.
-/
theorem CalleeEntryReady.onceObjectInitCasesCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (reads : List (ObjectColdRead input))
    (tree :
      ByteCasesTree input.directContext (ready.ObjectReadsLeaf body links 0 reads (fun _ => []))
        input.code)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initRun :
      ObjectColdRead input → CertiLean.Runtime.State → CertiLean.Runtime.State →
        SourceValue → Prop)
    (initFound : ∀ read ∈ reads, inits read.name = some (initRun read))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (init :
      ∀ read ∈ reads,
        ObjectInitRefines input.program read.initFunction (initRun read) read.declaration.type) :
    OnceCellsCallRefines input.program
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      inits input.function input.declaration input.code :=
  OnceCellsCallRefinesAt.cells (ready.onceObjectInitCasesCallRefinesAt body links linked reads tree
    unlinked value valueFacts initRun initFound initsAt init)

/-- The leaves of the `cases` tree of `CalleeEntryReady.onceColdCasesCallRefines`: a chain of
scalar once reads `leafReads` of `reads`, pairwise of distinct cells (`ScalarColdRead.Apart`),
followed by a body `next` certified over the generated callee at the runtime with the cold paths
`onceColdDispatcher input.program` (`CalleeBodyReady`). -/
def CalleeEntryReady.ScalarReadsLeaf (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function)) (reads : List (ScalarColdRead input))
    (code : Code .impure) : Prop :=
  ∃ (leafReads : List (ScalarColdRead input)) (next : Code .impure),
    code = ScalarColdRead.chain leafReads next ∧ (∀ read ∈ leafReads, read ∈ reads) ∧
    leafReads.Pairwise ScalarColdRead.Apart ∧
    CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
      dispatcherIds [input.declaration]
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      (fun name => links.lookup name)
      (ready.callee body input.program (onceColdDispatcher input.program)) next

/--
**The body of a declaration whose `cases` arms start with scalar once reads refines under its
closed calls from cold or warm cells (compiler IR → C refinement under the premises `OnceStatics.ColdOrWarm` of
the caller world and `OnceInitRefines` of each initializer).** Let the body `input.code` be a tree
of `cases` on byte locals (`ByteCasesTree`) whose leaves are chains of scalar once reads of
`reads` followed by a certified body (`CalleeEntryReady.ScalarReadsLeaf`), none of whose names is
a name of `links`. Then for all stored values `value` of the IR types of the reads whose
initializers return words related to them (`OnceInitRefines`), the Clight function
`input.function` refines the body over the table of the reads from every cold or warm caller
world (`OnceColdCallRefines`). Each leaf is `ScalarColdRead.located` at its own reads, whose
continuation runs at the root frame of the blocks outside the whole table
(`LocatedRecursiveWith.widenFrame`); the `cases` are `ByteCasesTree.located`. The reads of
different leaves may read the same cells. Every program, tree, chain of reads and initializer.
-/
theorem CalleeEntryReady.onceColdCasesCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (reads : List (ScalarColdRead input))
    (tree : ByteCasesTree input.directContext (ready.ScalarReadsLeaf body links reads) input.code)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initRefines :
      ∀ read ∈ reads, OnceInitRefines input.program read.initFunction (value read.name)) :
    OnceColdCallRefines input.program ⟨reads.map ScalarColdRead.entry, value⟩ input.function
      input.declaration input.code := by
  have warmReady := fun (next : Code .impure)
      (bodyReady :
        CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (fun name => links.lookup name)
          (ready.callee body input.program (onceColdDispatcher input.program)) next) =>
    CalleeBodyReadyWith.withWarmCells
      (stored := (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored)
      (fun other otherInfo cName stored otherRequired => by
        obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
        obtain ⟨read, -, same⟩ := List.mem_map.mp member
        have named : read.name = other := congrArg Prod.fst same
        subst named
        obtain ⟨info, required, callMode, -⟩ := (of_onceReadCheck read.checked).info
        have : otherInfo = info := Except.ok.inj (otherRequired.symm.trans required)
        subst this
        rw [callMode]
        exact fun mode => nomatch mode)
      (fun other stored => by
        obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
        obtain ⟨read, readMember, same⟩ := List.mem_map.mp member
        have named : read.name = other := congrArg Prod.fst same
        subst named
        exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp unlinked read readMember))
      bodyReady
  have returns :
      ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code :=
    (ready.callee body input.program (onceColdDispatcher input.program)).returnTypesReady
  have nextJoins :
      ∀ (leafReads : List (ScalarColdRead input)) {next : Code .impure},
        Direct.emitJoinPoints input.directContext next = .ok [] →
          Direct.emitJoinPoints input.directContext (ScalarColdRead.chain leafReads next) =
            .ok [] := by
    intro leafReads next joins
    induction leafReads with
    | nil => exact joins
    | cons _ leafReads restJoins =>
      simp only [ScalarColdRead.chain, Direct.emitJoinPoints]
      exact restJoins
  have refined := ready.callsRefine_warmLinks linked (onceColdDispatcher input.program)
    dispatcherIds (cells := reads.map ScalarColdRead.entry) value
    (by rw [List.all_map]; exact unlinked)
  have compatibility :
      NatLiteralTargetCompatibility input.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory cells argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid coldOrWarm filled related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
      finalRelation, resultRelated, resultTyped⟩ :=
    (ready.callee body input.program (onceColdDispatcher input.program)).callRun_kept
      (kept := (OnceStatics.mk (reads.map ScalarColdRead.entry) value).OutsideCells
        input.program.input reserved)
      (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
      (fun _ _ rootAllocation rootExtension => by
        change LocatedRecursiveWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
        refine ByteCasesTree.located compatibility
          (fun _ leaf => by
            obtain ⟨leafReads, next, rfl, -, -, leafReady⟩ := leaf
            exact nextJoins leafReads leafReady.emitJoinPoints_eq)
          (fun _ leaf leafReturns armContinuation same => by
            obtain ⟨leafReads, next, rfl, sub, leafApart, leafReady⟩ := leaf
            rw [← same]
            exact LocatedRecursiveWith.intro
              fun premises located sourceTyped _ frameExtension preserved sourceExecution =>
              (ScalarColdRead.located
                (statics := OnceStatics.mk (reads.map ScalarColdRead.entry) value) rfl filled
                leafReads reserved
                (fun read member => List.mem_map_of_mem (sub read member))
                (fun read member => valueTyped read (sub read member))
                (fun read member => initRefines read (sub read member)) leafApart
                (fun entry member =>
                  (coldOrWarm.transport rootExtension
                    (Memory.State.PreservesReservedBlocks.refl _ _)) entry (by
                      obtain ⟨read, readMember, rfl⟩ := List.mem_map.mp member
                      exact List.mem_map_of_mem (sub read readMember)))
                (LocatedRecursiveWith.widenFrame
                  (fun block
                      (outside :
                        (OnceStatics.mk (reads.map ScalarColdRead.entry) value).OutsideCells
                          input.program.input reserved block) =>
                    ScalarColdRead.keptBlocks_of_forall outside.1 fun read member =>
                      outside.2 _ (List.mem_map_of_mem (sub read member)))
                  (CalleeBodyReady.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call)
                    refined
                    (fun _ _ => CallsRefineWith.entries_of_unmapped
                      (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined)
                    (warmReady next leafReady) (ScalarColdRead.codeReady_chain leafReturns)))).elim
                premises located sourceTyped trivial frameExtension preserved sourceExecution)
          tree returns _ rfl)
      bound
      (SourceStateTyped.of_bindParams
        (ready.callee body input.program (onceColdDispatcher input.program)).parameterTypes
        typed (SourceStateTyped.enter _ state) bound)
      trivial execution relation reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound)
        (ready.callee body input.program (onceColdDispatcher input.program)).parameters_length
        casted)
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
    finalRelation, resultRelated, resultTyped⟩

/--
**The object claim one depth up from the object claims of the initializers.** The claim of
`CalleeEntryReady.onceObjectInitRunsCallRefines` at depth `depth + 1` when the initializer of each
read `read` is the generated function, without parameters, of a declaration `initDecl read`
without parameters, with body `initCode read`, whose object claim `OnceCellsCallRefinesAt` at
depth `depth` over its own cells `initCells read` (part of `inner read`) and the table
`⟨inner read, value⟩` holds under the initializers `innerInits read`; the source run of the read
is `CellsRun (innerInits read) value (initDecl read) (initCode read)`. The body of each
initializer is built from constructors and reads of its own cells (`constructorsCheck`), whose
initializers satisfy `KeepsReach`, the declaration is not one of them, and the IR type of the read
is lowered to an object pointer. So the claims of the initializers at depth `depth` give the claim
of the body at depth `depth + 1` (`InitRunsWith.of_cellsCallRefinesAt`, `CellsRun.keepsReach`,
`KeepsReach.objectFacts`). Every program, chain of reads and initializer.
-/
theorem CalleeEntryReady.onceObjectNestedCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {depth : Nat}
    (reads : List (ObjectColdRead input)) {next : Code .impure}
    (inner : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (shape : input.code = reads.foldr (fun read next => .let read.declaration next) next)
    (unlinked : ∀ read ∈ reads, links.lookup read.name = none)
    (ownApart :
      ∀ read ∈ reads, ∀ entry ∈ inner read,
        ScalarColdRead.EntriesApart (read.name, read.slot, read.cell) entry)
    (apart :
      reads.Pairwise (fun first second =>
        ScalarColdRead.EntriesApart (first.name, first.slot, first.cell)
            (second.name, second.slot, second.cell) ∧
          (∀ later ∈ inner second,
            ScalarColdRead.EntriesApart (first.name, first.slot, first.cell) later) ∧
          ∀ earlier ∈ inner first,
            ScalarColdRead.EntriesApart earlier (second.name, second.slot, second.cell) ∧
              ∀ later ∈ inner second, ScalarColdRead.EntriesApart earlier later))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program
        (onceColdDispatcherAt input.program (depth + 1))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcherAt input.program (depth + 1))) next)
    (value : Name → SourceValue)
    (valueFacts :
      ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type ∧
        CertiLean.Runtime.Value.IsObject (value read.name))
    (initDecl : ObjectColdRead input → Decl .impure)
    (initCode : ObjectColdRead input → Code .impure)
    (initCells : ObjectColdRead input → List (Name × Clight.Ident × Clight.Ident))
    (innerInits :
      ObjectColdRead input → Name →
        Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    (initFound :
      ∀ read ∈ reads,
        inits read.name = some (CellsRun (innerInits read) value (initDecl read) (initCode read)))
    (initsAt : ∀ name, (inits name).isSome = true → ∃ read ∈ reads, read.name = name)
    (parameters : ∀ read ∈ reads, read.initFunction.parameters = [])
    (noParams : ∀ read ∈ reads, (initDecl read).params.toList = [])
    (within : ∀ read ∈ reads, ∀ entry ∈ initCells read, entry ∈ inner read)
    (initClaims :
      ∀ read ∈ reads,
        OnceCellsCallRefinesAt input.program depth ⟨initCells read, value⟩ ⟨inner read, value⟩
          (innerInits read) read.initFunction (initDecl read) (initCode read))
    (cold :
      ∀ read ∈ reads, ∀ name ∈ (initCells read).map Prod.fst,
        ∃ init, innerInits read name = some init ∧ KeepsReach init)
    (fresh : ∀ read ∈ reads, (initDecl read).name ∉ (initCells read).map Prod.fst)
    (checked :
      ∀ read ∈ reads, constructorsCheck ((initCells read).map Prod.fst) [] (initCode read) = true)
    (object :
      ∀ read ∈ reads,
        Direct.ofImpureType read.declaration.type = .ok Surface.CType.leanObjectPointer) :
    OnceCellsCallRefinesAt input.program (depth + 1)
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)), value⟩
      ⟨reads.map (fun read => (read.name, read.slot, read.cell)) ++ reads.flatMap inner, value⟩
      inits input.function input.declaration input.code :=
  ready.onceObjectInitRunsCallRefines body links linked reads inner shape unlinked ownApart apart
    bodyReady value valueFacts
    (fun read => CellsRun (innerInits read) value (initDecl read) (initCode read)) initFound
    initsAt
    (fun read member => InitRunsWith.of_cellsCallRefinesAt (statics := ⟨initCells read, value⟩)
      (parameters read member) (noParams read member) (within read member) rfl
      (fun entry entryMember => by
        obtain ⟨init, found, -⟩ :=
          cold read member entry.1 (List.mem_map.mpr ⟨entry, entryMember, rfl⟩)
        rw [found]
        rfl)
      (initClaims read member))
    (fun read member =>
      KeepsReach.objectFacts
        (CellsRun.keepsReach (cold read member) (fresh read member) (checked read member))
        (object read member))

end Closing.Input

end CertiLean.EndToEnd
