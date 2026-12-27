/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ColdMark
public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Once.ObjectReads
public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Call.Warm

/-!
# Initializers that read tagged statics keep and return constructor values

A closed term may read a static that the module initializer fills before any once cell runs, such
as the boxed value of a scalar literal. Its source read is the warm read of the stored value
(`Primitives.withWarmCells`): no arguments, the state unchanged, the stored value. This file shows
that `constructorsCheck` keeps its conclusion over such reads when every stored value they read
is tagged, for every program:

* `withWarmCells_closeCalls_keepsReach`: in the closed calls of a module over the primitives
  `primitives.withWarmCells cells`, the call without arguments of a name with a tagged stored value
  that no declaration of the module has satisfies `KeepsReach`, the premise `cellsReach` of
  `constructorsCheck_keepsReach`;
* `constructorsCheck_keepsReach_warm`: the source runs of a closed term whose body
  `constructorsCheck names []` accepts, over the warm reads of tagged statics named by `names`,
  satisfy `KeepsReach`;
* `StaticCallRefines.initRunWarm`: under the claim `StaticCallRefines` of a closed term without
  parameters over its statics, each of those source runs is a Clight call run of its function from
  no argument and from every caller world in which the statics are placed (`ClightCallRunWarm`);
* `ObjectInitRefinesWarm.of_staticCallRefines`: the premise `ObjectInitRefinesWarm` of the object
  cold claim from the warm caller worlds at the placed statics, for a closed term of constructors
  and reads of tagged statics under `StaticCallRefines`;
* `InitRunsWithWarm warm`: the premise `InitRunsWith` of an object once read whose initializer
  reads once cells, asked from the caller worlds that satisfy `warm` only; `InitRunsWith.warm`
  weakens the first to the second, `InitRunsWithWarm.of_objectInitRefinesWarm` proves it at depth 0
  from `ObjectInitRefinesWarm warm`, and `InitRunsWithWarm.initRun` runs the initializer after the
  store into the lock word of the cell when `warm` holds after that store;
* `StaticValues.Placed.store_of_ne`: placed statics stay placed after a store into a block that
  is the block of none of them, so `InitRunsWithWarm.initRunPlaced` runs the initializer after the
  lock store at the placed statics when the cell is apart from them;
* `StaticValues.Placed.outsideCell`: for the same reason the placed statics pass to the worlds
  reached apart from such a cell (`WarmOutsideCell`), the premise on `warm` of the claims
  `CalleeEntryReady.onceObjectCallRefinesWarm` and `onceObjectInitCallRefinesWarm`;
* `Closing.Input.CalleeEntryReady.onceObjectStaticCallRefines`: with both, the claim
  `OnceCellsCallRefinesWarm` at the placed statics of a body that starts with an object once read
  whose initializer reads tagged statics under `StaticCallRefines`.
-/

@[expose] public section

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLean.EndToEnd

/-- **Warm reads of tagged statics keep and return constructor values.** In the closed calls of
the module `P` over the primitives `primitives.withWarmCells cells`, let every name of `names`
have a tagged stored value in `cells` and be the name of no declaration of `P`. Then every call
of such a name without arguments leaves the state unchanged and returns its stored value
(`Primitives.withWarmCells_call_eq`), a tagged value, so it satisfies `KeepsReach`. Every
primitives, module and table. -/
theorem withWarmCells_closeCalls_keepsReach {primitives : CertiLean.Runtime.Primitives}
    {cells : Lean.Name → Option SourceValue} {P : List (Decl .impure)} {names : List Lean.Name}
    (tagged : ∀ name ∈ names,
      (∃ payload, cells name = some (.tagged payload)) ∧ ∀ d ∈ P, d.name ≠ name) :
    ∀ cell ∈ names, KeepsReach (((primitives.withWarmCells cells).closeCalls P).call cell []) := by
  intro cell member before after value call
  obtain ⟨⟨payload, stored⟩, undeclared⟩ := tagged cell member
  rcases Source.closedCall_cases call with primitive | ⟨d, declared, named, -⟩
  · obtain ⟨rfl, rfl⟩ := CertiLean.Runtime.Primitives.withWarmCells_call_eq stored primitive
    exact ⟨rfl, fun _ held => held, .tagged payload⟩
  · exact absurd named (undeclared d declared)

/-- **Closed terms of constructors and reads of tagged statics keep constructor values.** For the
declaration `declaration` of a closed term with the body `code` that `constructorsCheck names []`
accepts, when every name of `names` has a tagged stored value in `cells` and is not the name of
`declaration`, the source runs of `code` in the empty frame (`Source.Model.enter`), left with the
caller's locals (`Source.Model.leave`), over the closed calls of `declaration` and the warm reads
of `cells` satisfy `KeepsReach` (`constructorsCheck_keepsReach`,
`withWarmCells_closeCalls_keepsReach`). Every closed term and table. -/
theorem constructorsCheck_keepsReach_warm {cells : Lean.Name → Option SourceValue}
    {declaration : Decl .impure} {names : List Lean.Name}
    (tagged : ∀ name ∈ names,
      (∃ payload, cells name = some (.tagged payload)) ∧ declaration.name ≠ name)
    {code : Code .impure} (checked : constructorsCheck names [] code = true) :
    KeepsReach fun state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells cells).closeCalls [declaration])) .empty
        (Source.Model.enter state) code (.returned result bodyState) ∧
      initialized = Source.Model.leave state bodyState :=
  constructorsCheck_keepsReach rfl rfl
    (withWarmCells_closeCalls_keepsReach fun name member =>
      ⟨(tagged name member).1, fun d declared => by
        obtain rfl := List.mem_singleton.mp declared
        exact (tagged name member).2⟩)
    checked

/-- **A source run of a closed term over its statics is a Clight call run from placed statics.**
Under the claim `StaticCallRefines program statics function declaration code` of a declaration
without parameters, every source run of `code` in the empty frame, over the closed calls of
`declaration` and the warm reads of the stored values of `statics`, left with the caller's locals,
is a call run of `function` in `clightModel program (dispatcher program)` from no argument and
from every caller world in which the statics are placed (`ClightCallRunWarm` at
`statics.Placed program.input`). Every program, statics table and closed term. -/
theorem StaticCallRefines.initRunWarm {program : CheckedProgram} {statics : StaticValues}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : StaticCallRefines program statics function declaration code)
    (noParams : declaration.params.toList = [])
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    (run : ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration])) .empty
        (Source.Model.enter state) code (.returned result bodyState) ∧
      initialized = Source.Model.leave state bodyState) :
    ClightCallRunWarm (statics.Placed program.input) program (dispatcher program) dispatcherIds
      function (fun _ => True) [] state initialized result := by
  obtain ⟨bodyState, execution, rfl⟩ := run
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related placed valid arguments casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extends_, preserves,
      finalRelated, resultRelated, -⟩ :=
    refines [] state (Source.Model.enter state) result bodyState (by rw [noParams]; exact .nil)
      (by rw [noParams]; rfl) execution reserved allocation memory argumentValues caller
      callerLocals callerTemps continuation temporary related valid placed arguments casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extends_, preserves,
    finalRelated, resultRelated, trivial⟩

/--
**The initializer premise at the placed statics from the claim of a closed term that reads
tagged statics.**

For the initializer `function` of a once cell, without parameters, whose closed term has the
declaration `declaration` without parameters and the body `code`, under the claim
`StaticCallRefines program statics function declaration code` over the statics `statics`, at an
IR type `type` that the emitter prints as an object, when the body builds its result from
constructors and reads of the names `names` (`constructorsCheck names []`), each with a tagged
stored value in `statics` and none the name of `declaration`, the premise
`ObjectInitRefinesWarm (statics.Placed program.input)` holds at the source runs of `code` over the
warm reads of the statics: each is a Clight call run of `function` from no argument and from the
worlds with the statics placed (`StaticCallRefines.initRunWarm`), keeps the locals, and returns an
object of the type `type` whose reach in the final heap is made of constructors
(`constructorsCheck_keepsReach_warm`). Every program, statics table and closed term.
-/
theorem ObjectInitRefinesWarm.of_staticCallRefines {program : CheckedProgram}
    {statics : StaticValues} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {type : Lean.Expr} {names : List Lean.Name}
    (parameters : function.parameters = []) (noParams : declaration.params.toList = [])
    (refines : StaticCallRefines program statics function declaration code)
    (object : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (tagged : ∀ name ∈ names,
      (∃ payload, statics.stored name = some (.tagged payload)) ∧ declaration.name ≠ name)
    (built : constructorsCheck names [] code = true) :
    ObjectInitRefinesWarm (statics.Placed program.input) program function
      (fun state initialized result => ∃ bodyState,
        Exec (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration])) .empty
          (Source.Model.enter state) code (.returned result bodyState) ∧
        initialized = Source.Model.leave state bodyState)
      type := by
  refine ⟨parameters, fun {state initialized result} run => ?_⟩
  obtain ⟨sameLocals, -, reach⟩ := constructorsCheck_keepsReach_warm tagged built run
  have held : ConstructorReach initialized.heap result := reach.mono fun _ _ => reachHeap_some
  exact ⟨StaticCallRefines.initRunWarm refines noParams run, sameLocals, (held.typed object).1,
    (held.typed object).2, held⟩

section InitRuns

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open OnceColdRuntimeLayer

/-- `InitRunsWith` from the caller worlds that satisfy `warm` only: the initializer
`initFunction` has no parameter, and for every run of `initRun` from `state` to `initialized`
with the result `result`, from every world that relates `state` to the memory at `reserved` blocks
that hold every global symbol, that satisfies `warm`, and in which the cells of `inner` are cold or
warm against source cells that hold their stored values, its call in
`clightModel program (onceColdDispatcherAt program depth)` returns to the caller frame with a word
related to `result`, keeps the reserved blocks other than the slots and cells of `inner`, relates
`initialized` to the final memory, and meets `after` at the reserved blocks, the final world and
the final memory. -/
def InitRunsWithWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (depth : Nat) (inner : OnceStatics)
    (after : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (initFunction : Clight.Function)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    Prop :=
  initFunction.parameters = [] ∧
    ∀ {state initialized result}, initRun state initialized result →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (cells : Lean.Name → Option CertiLean.Runtime.Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcherAt program depth)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcherAt program depth)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      warm reserved allocation memory →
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

/-- `InitRunsWith` gives `InitRunsWithWarm warm` for every premise `warm` on the caller worlds: a
run from every world is a run from those that satisfy `warm`. Every program, depth, table and
initializer. -/
theorem InitRunsWith.warm {program : CheckedProgram} {depth : Nat} {inner : OnceStatics}
    {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (reads : InitRunsWith program depth inner after initFunction initRun)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) :
    InitRunsWithWarm warm program depth inner after initFunction initRun :=
  ⟨reads.1, fun run reserved allocation memory cells caller callerLocals callerTemps continuation
      temporary related _ valid globalsReserved coldOrWarm filled =>
    reads.2 run reserved allocation memory cells caller callerLocals callerTemps continuation
      temporary related valid globalsReserved coldOrWarm filled⟩

/-- **Depth 0 at the warm worlds.** An initializer meeting `ObjectInitRefinesWarm warm` meets
`InitRunsWithWarm warm program 0 inner` with no final fact for every table `inner`, as
`InitRunsWith.of_objectInitRefines`: the kept blocks `inner.OutsideCells` are among the `reserved`
blocks that the call keeps. -/
theorem InitRunsWithWarm.of_objectInitRefinesWarm
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {inner : OnceStatics} {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {type : Lean.Expr} (refines : ObjectInitRefinesWarm warm program initFunction initRun type) :
    InitRunsWithWarm warm program 0 inner (fun _ _ _ => True) initFunction initRun := by
  refine ⟨refines.1, fun {state initialized result} run reserved allocation memory _ caller
    callerLocals callerTemps continuation temporary related warmHolds valid _ _ _ => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
      finalRelated, valueRelated, -⟩ :=
    (refines.2 run).1 reserved allocation memory [] caller callerLocals callerTemps continuation
      temporary related warmHolds valid .nil (by rw [refines.1]; exact .nil)
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended,
    preserved.mono fun _ outside => outside.1, finalRelated, trivial, valueRelated⟩

/-- `InitRunsWithWarm` holds at every source run `smaller` whose runs are runs of `initRun`. -/
theorem InitRunsWithWarm.mono {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {depth : Nat} {inner : OnceStatics}
    {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun smaller : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (reads : InitRunsWithWarm warm program depth inner after initFunction initRun)
    (subset : ∀ {state initialized result}, smaller state initialized result →
      initRun state initialized result) :
    InitRunsWithWarm warm program depth inner after initFunction smaller :=
  ⟨reads.1, fun run => reads.2 (subset run)⟩

/-- **The run of an object initializer after the lock store, at the warm worlds.** The statement
of `InitRunsWith.initRun` for an initializer meeting `InitRunsWithWarm warm`, when `warm` holds
at the reserved blocks, the allocation and the memory `locked` after the store of 1 into the lock
word of the cell. -/
theorem InitRunsWithWarm.initRun
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {depth : Nat} {inner : OnceStatics}
    {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Lean.Name → Option CertiLean.Runtime.Value} {cell : Block}
    (reads : InitRunsWithWarm warm program depth inner after initFunction initRun)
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
    (locked : Memory.State) (acquire : memory.store .int32 cell 4 (.int 1) = some locked)
    (warmLocked : warm reserved allocation locked) :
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
      (relation.storeReserved cellReserved acquire) warmLocked lockedValid globalsReserved
      lockedCold filled
  exact ⟨target, final, finalAllocation, traces, steps, extension, frame, related,
    valueRelated, finalFact⟩

/-- **Placed statics stay placed after a store apart from them.** When `statics` is placed in
`memory` and `memory.store chunk block offset value` gives `stored` at a block that is the block
of the symbol of no entry of `statics`, the statics are placed in `stored` at the same reserved
blocks and allocation: the loads of their blocks are unchanged
(`Memory.State.store_agreesAt_of_ne`). Every program, statics table, chunk and value. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.Placed.store_of_ne
    {input : Clight.ProgramInput} {statics : StaticValues} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory stored : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (placed : statics.Placed input reserved allocation memory)
    (apart : ∀ entry ∈ statics.pointers, ∀ placedBlock,
      (Global.ofProgram input).findSymbol entry.2 = some placedBlock → placedBlock ≠ block)
    (store : memory.store chunk block offset value = some stored) :
    statics.Placed input reserved allocation stored := by
  intro entry member
  obtain ⟨placedBlock, word, symbol, reservedBlock, object, load, related⟩ := placed entry member
  refine ⟨placedBlock, word, symbol, reservedBlock, object, ?_, related⟩
  rw [← (Memory.State.store_agreesAt_of_ne (apart entry member placedBlock symbol) store).load
    .int64 0, load]

/-- **The run of an object initializer after the lock store, at the placed statics.**
`InitRunsWithWarm.initRun` at `warm = statics.Placed program.input`, when the statics are placed
in the memory before the store and the cell is the block of none of them
(`StaticValues.Placed.store_of_ne`). -/
theorem InitRunsWithWarm.initRunPlaced {program : CheckedProgram} {statics : StaticValues}
    {depth : Nat} {inner : OnceStatics}
    {after : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {state initialized : CertiLean.Runtime.State} {result : SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {cells : Lean.Name → Option CertiLean.Runtime.Value} {cell : Block}
    (reads : InitRunsWithWarm (statics.Placed program.input) program depth inner after
      initFunction initRun)
    (run : initRun state initialized result)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (placed : statics.Placed program.input reserved allocation memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block)
    (coldOrWarm : inner.ColdOrWarm program.input cells reserved allocation memory)
    (filled : ∀ name v, cells name = some v → v = inner.value name)
    (cellReserved : reserved cell)
    (cellOutside : inner.OutsideCells program.input reserved cell)
    (cellApart : ∀ entry ∈ statics.pointers, ∀ placedBlock,
      (Global.ofProgram program.input).findSymbol entry.2 = some placedBlock → placedBlock ≠ cell)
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
      finalAllocation.ValueRelation result target ∧ after reserved finalAllocation final :=
  reads.initRun run relation reservedValid globalsReserved coldOrWarm filled cellReserved
    cellOutside caller temporary callerLocals callerTemps locked acquire
    (placed.store_of_ne cellApart acquire)

/-- **Placed statics pass to the worlds reached apart from a cell.** When the block of the cell
`cell` is the block of the symbol of no entry of `statics`, `statics.Placed input` passes from a
caller world to the worlds reached from it apart from the cell (`WarmOutsideCell`): a larger set
of reserved blocks holds each placed block, a larger allocation relates the same words, and a
memory that keeps the reserved blocks other than the cell's keeps the loads of the placed blocks.
Every program, statics table and cell. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.StaticValues.Placed.outsideCell
    {input : Clight.ProgramInput} {statics : StaticValues} {cell : Clight.Ident}
    (apart : ∀ entry ∈ statics.pointers, ∀ placedBlock,
      (Global.ofProgram input).findSymbol entry.2 = some placedBlock →
        (Global.ofProgram input).findSymbol cell ≠ some placedBlock) :
    WarmOutsideCell (statics.Placed input) input cell := by
  intro reserved allocation memory placed cellBlock cellSymbol later laterAllocation laterMemory
    widen extends_ frame entry member
  obtain ⟨block, word, symbol, reservedBlock, object, load, related⟩ := placed entry member
  refine ⟨block, word, symbol, widen block reservedBlock, object, ?_, related.transport extends_⟩
  have kept : reserved block ∧ block ≠ cellBlock :=
    ⟨reservedBlock, fun same => apart entry member block symbol (by rw [same]; exact cellSymbol)⟩
  rw [← (frame.agrees block kept).load .int64 0, load]

end InitRuns

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that starts with an object once read whose initializer reads tagged
statics refines from the caller worlds in which the statics are placed.** For an object once read
at the head of a body, whose initializer `read.initFunction` without parameters refines, under
`StaticCallRefines` over the statics `statics`, the body `code` of a closed term `declaration`
without parameters built from constructors and reads of the names `names`
(`constructorsCheck names [] code`), each with a tagged stored value in `statics`, at the IR type
of the read printed as an object, and when no entry of `statics` is the global of the cell of the
read: the claim `OnceCellsCallRefinesWarm` at `statics.Placed`, over the initializer's source runs
from the warm reads of the statics. It is `CalleeEntryReady.onceObjectInitCallRefinesWarm` with
`ObjectInitRefinesWarm.of_staticCallRefines` and `StaticValues.Placed.outsideCell` (distinct
identifiers name distinct blocks, `Global.ofProgram_symbolsDistinct`). Every input, read, statics
table and closed term.
-/
theorem CalleeEntryReady.onceObjectStaticCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (read : ObjectColdRead input) {next : Code .impure}
    (shape : input.code = .let read.declaration next)
    (unlinked : links.lookup read.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Lean.Name → SourceValue)
    (valueTyped : GeneratedValueType (value read.name) read.declaration.type)
    (storedObject : CertiLean.Runtime.Value.IsObject (value read.name))
    {statics : StaticValues} {declaration : Decl .impure} {code : Code .impure}
    {names : List Lean.Name}
    (parameters : read.initFunction.parameters = []) (noParams : declaration.params.toList = [])
    (refines : StaticCallRefines input.program statics read.initFunction declaration code)
    (object : Direct.ofImpureType read.declaration.type = .ok Surface.CType.leanObjectPointer)
    (tagged : ∀ name ∈ names,
      (∃ payload, statics.stored name = some (.tagged payload)) ∧ declaration.name ≠ name)
    (built : constructorsCheck names [] code = true)
    (apart : ∀ entry ∈ statics.pointers, entry.2 ≠ read.cell) :
    OnceCellsCallRefinesWarm (statics.Placed input.program.input) input.program
      ⟨[(read.name, read.slot, read.cell)], value⟩
      (onceInitsAt read.name fun state initialized result => ∃ bodyState,
        Exec (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration])) .empty
          (Source.Model.enter state) code (.returned result bodyState) ∧
        initialized = Source.Model.leave state bodyState)
      input.function input.declaration input.code :=
  ready.onceObjectInitCallRefinesWarm body links linked read shape unlinked bodyReady value
    valueTyped storedObject _
    (ObjectInitRefinesWarm.of_staticCallRefines parameters noParams refines object tagged built)
    (StaticValues.Placed.outsideCell fun entry member _ symbol cellSymbol =>
      apart entry member
        ((Global.ofProgram_symbolsDistinct _).injective _ _ _ symbol cellSymbol))

end Closing.Input

/-- Whether the impure type is `UInt8`, `UInt16` or `UInt32`, the scalar types whose boxes are
tagged immediates on the 64-bit runtime (`BoxEvaluation`). The names are compared by the UTF-8
bytes of their components (`Utf8.Name.bytesEq`). -/
def taggedBoxType : Lean.Expr → Bool
  | .const name [] =>
      Utf8.Name.bytesEq name ``UInt8 || Utf8.Name.bytesEq name ``UInt16 ||
        Utf8.Name.bytesEq name ``UInt32
  | _ => false

/-- Whether the body `code` is a chain of `let`s whose last is the box of a local at a type of
`taggedBoxType`, returned at once: `let y := box[type] x; return y`. -/
def taggedBoxCheck : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value, next with
        | .box type _, .return local_ =>
            Utf8.Name.bytesEq local_.name declaration.fvarId.name && taggedBoxType type
        | _, _ => false) || taggedBoxCheck next
  | _ => false

/-- **A body that `taggedBoxCheck` accepts returns a tagged value.** At every primitives whose
boxes are those of `BoxEvaluation`, every run of such a body that returns gives `.tagged` of some
payload: the box of a `UInt8`, `UInt16` or `UInt32` is a tagged immediate. -/
theorem taggedBoxCheck_returned {primitives : CertiLean.Runtime.Primitives}
    (box : primitives.box = CertiLean.Runtime.BoxEvaluation primitives.byteOrder)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (exec : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {result : SourceValue} {final : CertiLean.Runtime.State},
      taggedBoxCheck code = true → outcome = .returned result final →
        ∃ payload, result = .tagged payload := by
  induction exec with
  | letStep hvalue hnext ih =>
      intro result final checked returned
      simp only [taggedBoxCheck, Bool.or_eq_true] at checked
      rcases checked with here | later
      · split at here
        · next _ _ type _ returnedLocal shape =>
            simp only [Bool.and_eq_true] at here
            obtain ⟨sameName, small⟩ := here
            rw [shape] at hvalue
            obtain ⟨_, _, hbox⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp hvalue
            have hbox : primitives.box _ _ _ _ _ := hbox
            rw [box] at hbox
            obtain ⟨found, foundRead, foundOut⟩ := (Exec.return_iff _ _ _ _ _).mp hnext
            have written := (CertiLean.Runtime.State.read_write _ _ _ _).symm.trans foundRead
            simp only [Utf8.Name.bytesEq_iff.mp sameName, ↓reduceIte] at written
            obtain rfl := Option.some.inj written
            obtain ⟨rfl, -⟩ := ExecResult.returned.inj (returned.symm.trans foundOut)
            cases hbox
            all_goals first
              | exact ⟨_, rfl⟩
              | exact absurd small (by decide)
        · cases here
      · exact ih later returned
  | _ => intro result final checked; simp [taggedBoxCheck] at checked

end CertiLean.EndToEnd
