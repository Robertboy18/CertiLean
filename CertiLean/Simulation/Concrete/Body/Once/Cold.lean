/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Mark
public import CertiLean.Simulation.Concrete.Body.Once.ReadLet

/-!
# The cold path of a once cell: the contract of `lean_obj_once_cold`

Lean 4.37 reads an extracted closed term `c` as `lean_obj_once(&c, &c_once, _init_c)`
(`lean.h:3821-3826`); a cell `c_once` starts as `LEAN_ONCE_CELL_INITIALIZER`, state 0
(`lean.h:3817`), and while its state is not 1 the read calls `lean_obj_once_cold`, defined in
`object.cpp` of the runtime library. Its machine code in `object.cpp.o` of `libleanrt.a`
takes the
cell's lock, reads `state`, and when it is not 1 calls `init`, stores the result into `*loc`,
calls `lean_mark_persistent` on it, stores 1 into `state`, releases the lock and returns `*loc`;
when `state` is 1 it returns `*loc`. This module states that behavior as a contract of the
runtime interface and proves that a cold call whose initializer refines the closed term's source
definition leaves the cell warm with the slot holding the word of the closed term's source value.

* `MarkPersistentMemory input`: a finite sequence of 32-bit stores of 0 (the `m_rc` word at
  offset 0 of `lean_object`) into blocks that are not blocks of a global symbol of `input`, the
  memory effect of the walk of `lean_mark_persistent` (`MarkPersistentMemoryRun` of
  `Once/Mark.lean`); `MarkPersistentMemoryRun.markPersistentMemory`: every run of the walk has
  such an effect.
* `MarkPersistentMemory.agreesAt`: the effect keeps every block of a global symbol.
* `OnceCellUnlocked memory cell`: the lock word of the cell (`tok->lock`, offset 4) loads 0 and is
  writable in `memory`.
* `OnceColdRuntimeLayer.Call base input initRun`: the contract of `lean_obj_once_cold(loc, tok,
  init)` on the pointers `loc`, `tok` to offset 0 of their blocks, for the meaning `initRun` of
  calling the function pointer `init`. Both rules start from a memory in which the cell is
  unlocked, store 1 into the lock word (the acquisition) and read `state` after that store. From
  state 0 (`cold`) the call runs `init` from the locked memory to a word `value`, stores `value`
  into `*loc`, marks it persistent (a run of the walk `MarkPersistentMemoryRun` from the worklist
  `[value]` to the empty one), stores 1 into `state`, stores 0 into the lock word (the release)
  and returns the word `*loc` then holds; from state 1 (`warm`) it stores 0 into the lock word and
  returns `*loc`. There is no rule for any other state, nor for a cell whose lock word does not
  load 0 (the real call waits for the lock, and with one thread nothing releases it): the contract
  never covers one. Scope: one thread; the `_Atomic` accesses are plain loads and stores
  (`Runtime/Header/Once.lean`), and no concurrent publication is claimed. The rules `scalarCold`
  and `scalarWarm` are the same contract for the cold path `lean_T_once_cold` of each scalar once
  read (`lean.h:3828-3889`), at the chunk of its slot and without the marking, for every path of
  `scalarColdPaths`: `lean_uint8_once_cold` to `lean_float_once_cold` at
  `ScalarOnceKind.chunk` (`ScalarOnceKind.mem_scalarColdPaths`).
  `OnceColdRuntimeLayer.Call.onceCellUnlocked`: every call starts and ends with the cell unlocked.
  `OnceColdRuntimeLayer.Call.rewarm`: every call on distinct slot and cell blocks ends in a memory
  from which the warm rule of the same external returns the same word, so a second read returns
  the word of the first.
* `OnceColdRuntimeLayer.extend`: the runtime interface `base` extended by the contract, the
  concrete instance; `OnceColdRuntimeLayer.call_extend`: every rule is a call of it.
* `OnceColdRuntimeLayer.InitRun program runtime`: the concrete meaning of calling `init` with no
  argument, a silent run (each trace is the empty trace of `runtime`) of the internal function
  that the model finds at `init` from a caller frame back to it, in `clightModel program runtime`
  with the Clight1 entry. The contract gives the whole call the empty trace, so it covers only
  initializers that emit no event. `OnceColdRuntimeLayer.InitSilent program runtime function`:
  every run of a call of `function` with no argument from a caller frame whose continuation is
  empty (`.stop`) is silent. After the return into that frame the caller can only leave its body
  with the empty trace, so the premise constrains the initializer's own execution and no step of a
  caller after the return; `InitSilent.of_trace_eq`: it holds for every function
  when every trace of `runtime` is the empty one.
* `OnceStatics.warm_of_cold`: every transition of the cold rule whose initializer returned a word
  related to the source object `value` leaves the one-entry table of the cell with the stored
  value `value` warm (`OnceStatics.Warm`), and returns that word.
* `OnceColdRuntimeLayer.Call.cold_warm_of_callRun`: **the cold call with the source value.** When
  the function that `init` designates refines the source run of the closed term to `value`
  (`ClightCallRun` with no argument, at the runtime `base` of the contract) and its own execution
  is silent (`InitSilent`), a call of `lean_obj_once_cold(&c, &c_once, init)` from a world related
  to the source state, whose cell is unlocked and loads state 0 and whose slot and cell blocks are
  writable, has a cold transition for every run of the walk of `lean_mark_persistent` on the
  initializer's word, and each leaves the table of `c` with the stored value `value` warm in a
  world extending the caller's, and returns the word of `value`.
* `OnceExecution.Clight1TypedColdExecution.steps`: in every model, a call of the Clight1 once
  read whose slot has the type `valueType` (`clight1TypedFunction`: `lean_obj_once(loc, tok,
  init)` at `objectPointerType ids`, `lean_uint8_once` to `lean_float_once` at the slot types of
  the scalar reads) whose `tok->state` is not 1 calls the external cold path `ids.onceCold(loc,
  tok, init)` and returns to the caller with the cast of its result to `valueType`, after
  releasing its parameter blocks. `OnceColdRuntimeLayer.clight1TypedOnce_entry` is the entry of
  that function in the concrete model, with the relation at the entry memory, and
  `OnceColdRuntimeLayer.clight1TypedOnceCold_steps` its cold path in the concrete model for every
  external call that returns a word canonical for `valueType`: the Clight-level part that the
  object and the scalar cold reads below share.
* `MarkPersistentMemory.localAllocationInvariant`: the effect of `lean_mark_persistent` keeps the
  local-allocation invariant (its stores change contents only, by `localAllocationInvariant_of_store`
  of `Heap/Counts.lean`), so the parameter blocks of `lean_obj_once` can still be released.
* `OnceColdRuntimeLayer.clight1OnceCold_callReturn`: **the cold read through `lean_obj_once`.**
  In `clightModel program (extend base program.input (InitRun program base))`, a call of the
  Clight1 `lean_obj_once(&c, &c_once, _init_c)` from a memory related to the source state in which
  `c_once` is unlocked and loads state 0 (as `lean.h:3817` initializes it), with `_init_c`
  refining the closed term's source run to the source object `value` with silent runs, returns the
  word of `value` to every caller frame in a memory where the table of `c` with the stored value
  `value` is warm and the cell unlocked, for every run of
  the walk of `lean_mark_persistent` on the word of `value`. When every global block is reserved
  and `value` reaches only constructors, the walk has a run, and that memory is related to every
  source state that `MarkPersistent value` reaches from the state after the run of the closed
  term: the state that the source read `ClosedConstantRead.initial` of an empty cell ends in.
* `OnceStatics.ColdOrWarm input statics cells reserved allocation memory`: every once cell of the
  table is unlocked (`OnceCellUnlocked`) and cold (the source cell `cells name` is empty, `c_once`
  loads state 0, the slot is writable at the chunk of the stored value of the table and the cell
  as a 32-bit word) or warm (the source cell holds a value,
  `c_once` loads state 1 and the slot, at the chunk of the value, a word related to that value);
  `OnceStatics.Warm.coldOrWarm`: a warm table whose cells are unlocked is cold or warm;
  `OnceStatics.ColdOrWarm.transport`: the relation passes to an extending allocation and to a
  memory that preserves the reserved blocks; `OnceStatics.ColdOrWarm.mono`: and to every larger
  set of reserved blocks.
* `OnceColdRuntimeLayer.Call.scalarCold_warm_of_callRun`: the statement of
  `cold_warm_of_callRun` for the `scalarCold` rule, at every path of `scalarColdPaths` whose chunk
  is the chunk of the slot of the source value (`OnceStatics.slotChunk`), for a value of an IR
  type that lowers to the slot type (`GeneratedValueType`); no walk of `lean_mark_persistent`.
* `OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn`: **the cold read through a scalar once
  read, one theorem for every kind.** The statement of `clight1OnceCold_callReturn` for the
  Clight1 once read `clight1TypedFunction ids valueType` whose cold path is a scalar path of
  `scalarColdPaths`, with the lock premise `OnceCellUnlocked` and the silence premise
  `InitSilent`: the call returns the word of `value`, in a memory that keeps every reserved block
  other than the slot and the cell, where the cell is warm and unlocked and that
  `finalAllocation` relates to the source state after the run of the closed term. For every kind
  of `ScalarOnceKind` the path premise is `GeneratedValueType.mem_scalarColdPaths`, and the chunk
  of the slot is `kind.chunk`
  (`GeneratedValueType.slotChunk_eq_chunk`). The concrete instance (a `uint8_t` cell whose
  initializer returns 7) is `scalarOnce_coldRead` in `tests/CertiLeanTest/Certify/OnceLock.lean`.
* `OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn_of_run`: the same call from one run of
  the initializer inside the body of the once read, from the memory after the lock store, which
  keeps a set `kept` of reserved blocks (the slot and the cell among them) and the locals of the
  body; the final memory keeps the blocks of `kept` other than the slot and the cell.
  `clight1ScalarOnceCold_callReturn` is its instance at `kept := reserved`, with the run
  `ClightCallRun.lockedRun` of an initializer that refines at every world.
* `OnceStatics.coldOrWarm_initialMemory`: **at program start every once cell is cold.** In the
  initial memory of a program with uniquely named definitions, a table whose slots are writable
  globals whose initializers take the bytes of a chunk `chunk name` of the name of their cell (8
  for `static lean_object * c;`, 1 for `static uint8_t c;`) at least as wide as the slot chunk of
  the stored value of that name, and whose cells are other writable globals initialized with
  `OnceCellClight.initializerData`, is cold or warm with every source cell empty: both words of
  every cell load 0, so every cell is unlocked and cold, and every slot is writable at the slot
  chunk of its stored value (`Memory.State.validAccess_of_subrange`). The module
  initializer `initialize_<Module>` does not fill the cells (Lean 4.37 `EmitC.emitDeclInit`
  skips closed terms); that its run preserves them is not proved here.
  `OnceStatics.cellsDefinedCheck` is the kernel's check of these slot and cell definitions, for
  the chunks `chunk`, in a list of definitions found by `List.lookup`, such as the lowered file of
  a certify input, and
  `OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck` gives the cold table from it (an
  instance for a certified row is `onceBinder_cold` in
  `tests/CertiLeanTest/Certify/OnceRead.lean`).
* `OnceColdRuntimeLayer.clight1Once_closedConstantRead`: **the once read from a cold or a warm
  cell.** For an entry of a table that is cold or warm against the source cells, and the source
  read `ClosedConstantRead init (cells name)` of its cell to `result`, the call of the Clight1
  `lean_obj_once(&c, &c_once, _init_c)` returns the word of `result` to every caller frame in a
  memory related to the source state after the read, where the cell is warm with `result` and
  unlocked. On a cold cell, `_init_c` must refine the runs of `init` (`initRefines`, a hypothesis:
  no route proves it for the `_init_c` of a closed term yet) and its own execution must be silent
  (`InitSilent`).

The relation of the memory after the walk to the source state after `MarkPersistent` is
`MarkPersistentRun.memoryRun` and `AllocationStateRelation.coldStores` (`Once/Mark.lean`); it passes
the stores into the lock word by `AllocationStateRelation.storeReserved`.
-/

@[expose] public section

namespace CertiLean.EmitC.OnceExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution
open OnceHeaderClight

/-- Target-model resources for the cold path of the Clight1 once read whose slot has the type
`valueType` (`OnceHeaderClight.clight1TypedFunction`; at `objectPointerType ids` the function
`clight1Function` of `lean_obj_once(loc, tok, init)`, and at the slot type of a scalar once read
the function of `lean_uint8_once` to `lean_float_once`): the entry of the function from
`initialMemory` to `bodyMemory`, the test `tok->state == 1` (`Clight1CellStateExecution`)
deciding `false`, the evaluation of the designator of the
cold path `ids.onceCold` to a value at which the model finds the external function `external` of
the type of the designator, the evaluation of the arguments `loc`, `tok` and `init`, the external
call from `bodyMemory` to `calledMemory` returning `callResult` with the trace `trace`, the cast of
`callResult` to `valueType`, and the release of the parameter blocks from `calledMemory` to
`finalMemory`. -/
structure Clight1TypedColdExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (valueType : Clight.CType)
    (external : Clight.ExternalFunction)
    (slotValue cellValue initValue stateValue comparisonValue callResult resultValue :
      model.Value)
    (argumentValues : List model.Value) (trace : model.Trace)
    (initialMemory bodyMemory calledMemory finalMemory : model.Memory)
    extends Clight1CellStateExecution model ids cellValue stateValue comparisonValue bodyMemory :
      Type where
  entry :
    functionEntry (clight1TypedFunction ids valueType) [slotValue, cellValue, initValue]
      initialMemory locals temps bodyMemory
  cold : model.boolValue comparisonValue signedIntType bodyMemory = some false
  coldValue : model.Value
  coldClassify :
    model.classifyFunction (typedOnceFunctionType ids valueType) =
      some (typedParameterTypes ids valueType, valueType, Clight.defaultCallingConvention)
  coldEvaluation :
    ClightSemantics.EvalExpr model locals temps bodyMemory
      (.variable ids.onceCold (typedOnceFunctionType ids valueType)) coldValue
  coldFind :
    model.findFunction coldValue =
      some (.external external (typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)
  arguments :
    ClightSemantics.EvalExprList model locals temps bodyMemory
      [clight1TypedSlotArgument ids valueType, clight1CellArgument ids,
        clight1TypedInitArgument ids valueType]
      (typedParameterTypes ids valueType) argumentValues
  externalCall :
    model.externalCall external argumentValues bodyMemory trace callResult calledMemory
  returnCast : model.cast callResult valueType valueType calledMemory = some resultValue
  freeLocals : model.freeLocals (model.blocksOfLocals locals) calledMemory finalMemory

section Clight1TypedCold

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers} {valueType : Clight.CType} {external : Clight.ExternalFunction}
    {slotValue cellValue initValue stateValue comparisonValue callResult resultValue :
      model.Value}
    {argumentValues : List model.Value} {trace : model.Trace}
    {initialMemory bodyMemory calledMemory finalMemory : model.Memory}
    (execution :
      Clight1TypedColdExecution model functionEntry ids valueType external slotValue cellValue
        initValue stateValue comparisonValue callResult resultValue argumentValues trace
        initialMemory bodyMemory calledMemory finalMemory)

include execution in
/-- On a cold cell, a call of the Clight1 once read whose slot has the type `valueType` (at
`objectPointerType ids` the Clight1 `lean_obj_once(loc, tok, init)`) calls the external cold path
`ids.onceCold(loc, tok, init)` and returns to the caller with the cast of its result to
`valueType` in the result temporary, in the memory after the release of the parameter blocks. -/
theorem Clight1TypedColdExecution.steps
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (clight1TypedFunction ids valueType)) [slotValue, cellValue, initValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace, trace, model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  clight_steps [execution.entry, execution.conditionEvaluation, execution.cold,
    execution.coldClassify, execution.coldEvaluation, execution.arguments, execution.coldFind,
    execution.externalCall, execution.returnCast, execution.freeLocals]

end Clight1TypedCold

end CertiLean.EmitC.OnceExecution

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/--
A finite sequence of 32-bit stores of 0 at offset 0 (the `m_rc` word of `lean_object`) into blocks
that are not blocks of a global symbol of `input`: the memory effect of a run of the walk of
`lean_mark_persistent` (`MarkPersistentMemoryRun.markPersistentMemory`).
-/
inductive MarkPersistentMemory (input : Clight.ProgramInput) :
    Memory.State → Memory.State → Prop where
  | done (memory : Memory.State) : MarkPersistentMemory input memory memory
  | mark {memory marked final : Memory.State} {block : Block}
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (store : memory.store .int32 block 0 (.int 0) = some marked)
      (rest : MarkPersistentMemory input marked final) :
      MarkPersistentMemory input memory final

/-- The effect of `lean_mark_persistent` keeps the contents and permissions of every block of a
global symbol. -/
theorem MarkPersistentMemory.agreesAt {input : Clight.ProgramInput}
    {memory final : Memory.State} (mark : MarkPersistentMemory input memory final)
    {identifier : Clight.Ident} {block : Block}
    (symbol : (Global.ofProgram input).findSymbol identifier = some block) :
    memory.AgreesAt final block := by
  induction mark with
  | done memory => exact Memory.State.AgreesAt.refl memory block
  | mark heap store _ rest =>
      exact (Memory.State.store_agreesAt_of_ne
        (fun same => heap identifier (by rw [← same]; exact symbol)) store).trans rest

/-- The effect of `lean_mark_persistent` keeps the local-allocation invariant. -/
theorem MarkPersistentMemory.localAllocationInvariant {input : Clight.ProgramInput}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {memory final : Memory.State} (mark : MarkPersistentMemory input memory final)
    (invariant : Memory.LocalAllocationInvariant composites locals memory) :
    Memory.LocalAllocationInvariant composites locals final := by
  induction mark with
  | done memory => exact invariant
  | mark _ store _ rest => exact rest (localAllocationInvariant_of_store invariant store)

/-- A store into a `reserved` block keeps the relation of `source` to the memory, in the same
world. -/
theorem AllocationStateRelation.storeReserved {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory stored : Memory.State} {chunk : Clight.MemoryChunk} {block : Block} {offset : Int}
    {value : Value}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (blockReserved : reserved block)
    (store : memory.store chunk block offset value = some stored) :
    AllocationStateRelation ids reserved allocation source stored where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := (Memory.State.nextBlock_store store).trans relation.targetNext_eq
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors :=
    relation.constructors.ofAgreesAt (fun _ _ lookup => relation.heapAddressBelow lookup)
      (Memory.State.nextBlock_store store)
      (fun address below =>
        Memory.State.store_agreesAt_of_ne
          (fun same => relation.avoidsReserved address below (same ▸ blockReserved)) store)

/--
`OnceCellUnlocked memory cell`: the lock word of the once cell at offset 0 of the block `cell`
loads 0 and is writable in `memory`. The lock word is the 32-bit field `lock` at offset 4 of
`lean_once_cell_t` (`lean.h:3812-3815`, after the 32-bit `state`); `LEAN_ONCE_CELL_INITIALIZER`
(`lean.h:3817`) sets it to 0, and `lean_obj_once_cold` takes it before it reads `state`. The
premise is on the cell alone: every once read of `lean.h`, `lean_obj_once` and the scalar once
reads `lean_uint8_once` to `lean_float_once` (lines 3821-3889), takes a cell of this one layout, so
it is the lock premise of the cold path of each of them (`lean_uint8_once_cold` to
`lean_float_once_cold` as well as `lean_obj_once_cold`).
-/
def OnceCellUnlocked (memory : Memory.State) (cell : Block) : Prop :=
  memory.load .int32 cell 4 = some (.int 0) ∧ memory.validAccess .int32 cell 4 .writable = true

/-- A memory that agrees with `memory` at `cell` keeps the cell unlocked. -/
theorem OnceCellUnlocked.ofAgreesAt {memory later : Memory.State} {cell : Block}
    (unlocked : OnceCellUnlocked memory cell) (agreement : memory.AgreesAt later cell) :
    OnceCellUnlocked later cell :=
  ⟨(agreement.load .int32 4).symm.trans unlocked.1,
    (agreement.validAccess .int32 4 .writable).symm.trans unlocked.2⟩

/-- The store of 0 into the lock word (the release of `lean_obj_once_cold`) leaves the cell
unlocked. -/
theorem OnceCellUnlocked.of_store_zero {memory released : Memory.State} {cell : Block}
    (release : memory.store .int32 cell 4 (.int 0) = some released) :
    OnceCellUnlocked released cell := by
  refine ⟨?_, ?_⟩
  · rw [Memory.State.load_store_same release]
    rfl
  · rw [Memory.State.validAccess_store release]
    exact Memory.State.validAccess_of_store release

/-- The memory chunk of the slot of the scalar once read of `kind` (`lean.h:3828-3889`): the
unsigned 8-, 16- and 32-bit words of the `uint8_t`, `uint16_t` and `uint32_t` slots, the 64-bit
word of the `uint64_t` and `size_t` (LP64) slots, and the `float` and `double` chunks of the
`float` and `double` slots, as `lean_uint8_once_cold` to `lean_float_once_cold` store and load
them (`mov %al`/`movzbl` at `a076`/`a08d` of `object.cpp.o`, `mov %ax`/`movzwl` at `a156`/`a16e`,
`mov %eax` at `a236`/`a24d`, `mov %rax` at `a316`/`a32e` and `a3f6`/`a40e`, `movss` at
`a4d6`/`a4ef` and `movsd` at `a5b6`/`a5cf`). The `float` and `double` chunks store and load the
IEEE bits of the value (`Memory.encode`, `Memory.decode`), the bits of the source values
`.scalar (.float32Bits bits)` and `.scalar (.floatBits bits)` (`ValueRelation`). -/
def _root_.CertiLean.EmitC.OnceHeaderClight.ScalarOnceKind.chunk :
    OnceHeaderClight.ScalarOnceKind → Clight.MemoryChunk
  | .uint8 => .int8Unsigned
  | .uint16 => .int16Unsigned
  | .uint32 => .int32
  | .uint64 => .int64
  | .usize => .int64
  | .float32 => .float32
  | .float => .float64

/-- The cold paths of the scalar once reads of `lean.h` (lines 3828-3889) with the memory chunk of
their slot: `lean_uint8_once_cold` to `lean_float_once_cold` at the chunk of their kind
(`ScalarOnceKind.chunk`). -/
def scalarColdPaths : List (String × Clight.MemoryChunk) :=
  OnceHeaderClight.ScalarOnceKind.all.map fun kind => (kind.onceColdName, kind.chunk)

/-- The cold path of every scalar once read of `EmitC.Direct.closedTermReadName`, at the chunk of
its kind, is a path of `scalarColdPaths`. -/
theorem _root_.CertiLean.EmitC.OnceHeaderClight.ScalarOnceKind.mem_scalarColdPaths
    (kind : OnceHeaderClight.ScalarOnceKind) :
    (kind.onceColdName, kind.chunk) ∈ scalarColdPaths :=
  List.mem_map_of_mem (by cases kind <;> simp [OnceHeaderClight.ScalarOnceKind.all])

/-- The slot of a once cell that holds `value`, of an IR type that emits as the slot type
`kind.surfaceType` of the scalar once read of `kind`, is read at the chunk of `kind`:
`OnceStatics.slotChunk value` is `kind.chunk`. -/
theorem GeneratedValueType.slotChunk_eq_chunk {value : SourceValue} {type : Expr}
    {kind : OnceHeaderClight.ScalarOnceKind}
    (typed : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok kind.surfaceType) :
    OnceStatics.slotChunk value = kind.chunk := by
  cases typed with
  | tagged _ _ emission | heap _ _ emission =>
      have surface := Except.ok.inj (surfaceEmission.symm.trans emission)
      cases kind <;>
        simp [OnceHeaderClight.ScalarOnceKind.surfaceType, Surface.CType.leanObjectPointer]
          at surface
  | scalar scalar =>
      cases scalar <;> cases kind <;> cases Except.ok.inj (surfaceEmission.symm.trans rfl) <;> rfl

/-- The cold path `kind.onceColdName` of the scalar once read of `kind`, at the chunk of the slot
of a value whose IR type emits as `kind.surfaceType`, is a path of `scalarColdPaths`: the path
premise of `clight1ScalarOnceCold_callReturn` for every kind. -/
theorem GeneratedValueType.mem_scalarColdPaths {value : SourceValue} {type : Expr}
    {kind : OnceHeaderClight.ScalarOnceKind}
    (typed : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok kind.surfaceType) :
    (kind.onceColdName, OnceStatics.slotChunk value) ∈ scalarColdPaths := by
  rw [typed.slotChunk_eq_chunk surfaceEmission]
  exact kind.mem_scalarColdPaths

namespace OnceColdRuntimeLayer

/--
The contract of `lean_object *lean_obj_once_cold(lean_object **loc, lean_once_cell_t *tok,
lean_object *(*init)(void))` of Lean 4.37 (`lean.h:3819`, `object.cpp`) for one thread, where
`initRun init memory initialized value` is the meaning of calling the function pointer `init`
with no argument from `memory`: a run to `initialized` that returns `value`. On the pointers
`loc` and `tok` to offset 0 of the blocks `slot` and `cell`, both rules start from a memory in
which the lock word `tok->lock` (offset 4) loads 0 and is writable (`unlocked`), store 1 into it
(`acquire`, the `lock cmpxchg` at `9f79` of `object.cpp.o`) and read `tok->state` from the locked memory (`9f85`):

* `cold`: when `tok->state` loads 0, the call runs `init` from the locked memory to `value`
  (`9f92`), stores `value` into `*loc` (`9f96`), marks it persistent (`9f9c`; a run of the walk of
  `lean_mark_persistent` from the worklist `[value]` to the empty one,
  `MarkPersistentMemoryRun`), stores 1 into `tok->state` (`9fa6`), stores 0 into the lock word
  (`release`, `9fab`) and returns the word `*loc` then loads (`9fb6`);
* `warm`: when `tok->state` loads 1, the call stores 0 into the lock word (`release`, `9fab`) and
  returns the word `*loc` then loads (`9fb6`).

The same two rules, without the marking and at the chunk of the slot, are the contract of the
cold path `T lean_T_once_cold(T *loc, lean_once_cell_t *tok, T (*init)(void))` of every scalar once
read (`lean.h:3828-3889`), for each path `(coldName, chunk)` of `scalarColdPaths`
(`lean_uint8_once_cold` at `9fd0` of `object.cpp.o` to `lean_float_once_cold` at `a510`; the
offsets below are those of `lean_uint8_once_cold`, and each of the seven has the same sequence at
its own offsets). Both start from the same unlocked cell and store 1 into the lock word (`a059`),
then read `tok->state` (`a065`):

* `scalarCold`: when `tok->state` loads 0, the call runs `init` from the locked memory to `value`
  (`a072`), stores `value` into `*loc` at `chunk` (`a076`), stores 1 into `tok->state` (`a07d`),
  stores 0 into the lock word (`release`, `a082`) and returns the word `*loc` then loads at
  `chunk` (`a08d`); there is no call of `lean_mark_persistent` on these paths;
* `scalarWarm`: when `tok->state` loads 1, the call stores 0 into the lock word and returns the
  word `*loc` then loads at `chunk`.

No rule covers any other state, nor a cell whose lock word does not load 0: the call then waits
for the lock (`9f30-9f7e`), and with one thread nothing releases it. The call has the empty trace,
so the contract is faithful only for an `initRun` whose runs emit no event, as `InitRun` requires.
The lock premise (`unlocked`) and the silence premise (`initRun`, `InitRun`) of every rule are
premises of the statements that use the contract; none of them is an axiom.
-/
inductive Call (base : Runtime.Interface) (input : Clight.ProgramInput)
    (initRun : Value → Memory.State → Memory.State → Value → Prop) :
    Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State →
      Prop where
  | cold {external : Clight.ExternalFunction} {slot cell : Block} {init value result : Value}
      {memory locked initialized stored marked published final : Memory.State}
      (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
      (unlocked : OnceCellUnlocked memory cell)
      (acquire : memory.store .int32 cell 4 (.int 1) = some locked)
      (stateZero : locked.load .int32 cell 0 = some (.int 0))
      (run : initRun init locked initialized value)
      (storeSlot : initialized.store .int64 slot 0 value = some stored)
      (mark : MarkPersistentMemoryRun input [value] stored [] marked)
      (storeState : marked.store .int32 cell 0 (.int 1) = some published)
      (release : published.store .int32 cell 4 (.int 0) = some final)
      (returned : final.load .int64 slot 0 = some result) :
      Call base input initRun external [.pointer slot Offset.zero, .pointer cell Offset.zero, init]
        memory base.emptyTrace result final
  | warm {external : Clight.ExternalFunction} {slot cell : Block} {init result : Value}
      {memory locked final : Memory.State}
      (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
      (unlocked : OnceCellUnlocked memory cell)
      (acquire : memory.store .int32 cell 4 (.int 1) = some locked)
      (stateOne : locked.load .int32 cell 0 = some (.int 1))
      (release : locked.store .int32 cell 4 (.int 0) = some final)
      (returned : final.load .int64 slot 0 = some result) :
      Call base input initRun external [.pointer slot Offset.zero, .pointer cell Offset.zero, init]
        memory base.emptyTrace result final
  | scalarCold {external : Clight.ExternalFunction} {coldName : String}
      {chunk : Clight.MemoryChunk} {slot cell : Block} {init value result : Value}
      {memory locked initialized stored published final : Memory.State}
      (path : (coldName, chunk) ∈ scalarColdPaths)
      (named : NamedExternal LP64ClightContext.context coldName external)
      (unlocked : OnceCellUnlocked memory cell)
      (acquire : memory.store .int32 cell 4 (.int 1) = some locked)
      (stateZero : locked.load .int32 cell 0 = some (.int 0))
      (run : initRun init locked initialized value)
      (storeSlot : initialized.store chunk slot 0 value = some stored)
      (storeState : stored.store .int32 cell 0 (.int 1) = some published)
      (release : published.store .int32 cell 4 (.int 0) = some final)
      (returned : final.load chunk slot 0 = some result) :
      Call base input initRun external [.pointer slot Offset.zero, .pointer cell Offset.zero, init]
        memory base.emptyTrace result final
  | scalarWarm {external : Clight.ExternalFunction} {coldName : String}
      {chunk : Clight.MemoryChunk} {slot cell : Block} {init result : Value}
      {memory locked final : Memory.State}
      (path : (coldName, chunk) ∈ scalarColdPaths)
      (named : NamedExternal LP64ClightContext.context coldName external)
      (unlocked : OnceCellUnlocked memory cell)
      (acquire : memory.store .int32 cell 4 (.int 1) = some locked)
      (stateOne : locked.load .int32 cell 0 = some (.int 1))
      (release : locked.store .int32 cell 4 (.int 0) = some final)
      (returned : final.load chunk slot 0 = some result) :
      Call base input initRun external [.pointer slot Offset.zero, .pointer cell Offset.zero, init]
        memory base.emptyTrace result final

/-- The runtime interface `base` extended by the contract of `lean_obj_once_cold` and of the cold
paths of the scalar once reads. -/
def extend (base : Runtime.Interface) (input : Clight.ProgramInput)
    (initRun : Value → Memory.State → Memory.State → Value → Prop) : Runtime.Interface :=
  externalUnion base (Call base input initRun)

/-- Every rule of the contract is a call of the extended interface. -/
theorem call_extend {base : Runtime.Interface} {input : Clight.ProgramInput}
    {initRun : Value → Memory.State → Memory.State → Value → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call base input initRun external arguments memory trace result finalMemory) :
    (extend base input initRun).externalCall external arguments memory trace result
      finalMemory :=
  Or.inr call

/-- **Every call of the contract starts and ends with the cell unlocked**: the lock word of `tok`
loads 0 and is writable (`OnceCellUnlocked`) in the memory before the call and in the memory
after it. No call starts from a cell whose lock word loads another value. -/
theorem Call.onceCellUnlocked {base : Runtime.Interface} {input : Clight.ProgramInput}
    {initRun : Value → Memory.State → Memory.State → Value → Prop}
    {external : Clight.ExternalFunction} {slot cell : Block} {init : Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : Call base input initRun external
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory trace result
      finalMemory) :
    OnceCellUnlocked memory cell ∧ OnceCellUnlocked finalMemory cell := by
  cases call with
  | cold _ unlocked _ _ _ _ _ _ release _ => exact ⟨unlocked, .of_store_zero release⟩
  | warm _ unlocked _ _ release _ => exact ⟨unlocked, .of_store_zero release⟩
  | scalarCold _ _ unlocked _ _ _ _ _ release _ => exact ⟨unlocked, .of_store_zero release⟩
  | scalarWarm _ _ unlocked _ _ release _ => exact ⟨unlocked, .of_store_zero release⟩

/--
**Every call of the contract leaves its cell warm (every rule, every once read).** Every call of
`Call` on `&c`, `&c_once` and `init` for distinct blocks `slot` and `cell` that returns `result`
ends in a memory `final` from which the warm rule of the same external applies (`warm` for
`lean_obj_once_cold`, `scalarWarm` at the same path for a scalar cold path): it stores 1 into the
lock word, reads the state 1, stores 0 back and returns the same word `result`, without a run of
`init`. A second call of a once read therefore returns the word of the first.
-/
theorem Call.rewarm {base : Runtime.Interface} {input : Clight.ProgramInput}
    {initRun : Value → Memory.State → Memory.State → Value → Prop}
    {external : Clight.ExternalFunction} {slot cell : Block} {init : Value}
    {memory final : Memory.State} {trace : base.Trace} {result : Value}
    (distinct : slot ≠ cell)
    (call : Call base input initRun external
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory trace result final) :
    ∃ again, Call base input initRun external
      [.pointer slot Offset.zero, .pointer cell Offset.zero, init] final base.emptyTrace result
      again := by
  have warmCell : ∀ {chunk : Clight.MemoryChunk}, final.load .int32 cell 0 = some (.int 1) →
      OnceCellUnlocked final cell → final.load chunk slot 0 = some result →
      ∃ locked again, final.store .int32 cell 4 (.int 1) = some locked ∧
        locked.load .int32 cell 0 = some (.int 1) ∧
        locked.store .int32 cell 4 (.int 0) = some again ∧
        again.load chunk slot 0 = some result := by
    intro chunk state unlocked returned
    obtain ⟨locked, acquire⟩ :=
      Memory.State.store_exists_of_validAccess final .int32 cell 4 (.int 1) unlocked.2
    obtain ⟨again, release⟩ :=
      Memory.State.store_exists_of_validAccess locked .int32 cell 4 (.int 0)
        (by rw [Memory.State.validAccess_store acquire]; exact unlocked.2)
    refine ⟨locked, again, acquire, ?_, release, ?_⟩
    · rw [Memory.State.load_store_other_same_block acquire (by decide)]
      exact state
    · rw [← (Memory.State.store_agreesAt_of_ne distinct release).load chunk 0,
        ← (Memory.State.store_agreesAt_of_ne distinct acquire).load chunk 0]
      exact returned
  have published : ∀ {stored published : Memory.State},
      stored.store .int32 cell 0 (.int 1) = some published →
      published.store .int32 cell 4 (.int 0) = some final →
      final.load .int32 cell 0 = some (.int 1) := by
    intro stored published storeState release
    rw [Memory.State.load_store_other_same_block release (by decide),
      Memory.State.load_store_same storeState]
    rfl
  have released : ∀ {locked : Memory.State}, locked.load .int32 cell 0 = some (.int 1) →
      locked.store .int32 cell 4 (.int 0) = some final →
      final.load .int32 cell 0 = some (.int 1) := by
    intro locked state release
    rw [Memory.State.load_store_other_same_block release (by decide)]
    exact state
  cases call with
  | cold named _ _ _ _ _ _ storeState release returned =>
      obtain ⟨_, again, acquire, state, release', slotLoad⟩ :=
        warmCell (published storeState release) (.of_store_zero release) returned
      exact ⟨again, .warm named (.of_store_zero release) acquire state release' slotLoad⟩
  | warm named _ _ stateOne release returned =>
      obtain ⟨_, again, acquire, state, release', slotLoad⟩ :=
        warmCell (released stateOne release) (.of_store_zero release) returned
      exact ⟨again, .warm named (.of_store_zero release) acquire state release' slotLoad⟩
  | scalarCold path named _ _ _ _ _ storeState release returned =>
      obtain ⟨_, again, acquire, state, release', slotLoad⟩ :=
        warmCell (published storeState release) (.of_store_zero release) returned
      exact ⟨again, .scalarWarm path named (.of_store_zero release) acquire state release'
        slotLoad⟩
  | scalarWarm path named _ _ stateOne release returned =>
      obtain ⟨_, again, acquire, state, release', slotLoad⟩ :=
        warmCell (released stateOne release) (.of_store_zero release) returned
      exact ⟨again, .scalarWarm path named (.of_store_zero release) acquire state release'
        slotLoad⟩

/--
The concrete meaning of calling the function pointer `init` with no argument from `memory` in
`clightModel program runtime` with the Clight1 entry: the model finds an internal function
`function` at `init`, and its call from a caller frame steps back to that frame, which executes
`skip` with `value` in the result temporary, in the memory `initialized`; the run is silent, each
of its traces is the empty trace of `runtime`. An initializer whose run emits an event has no
`InitRun`: the contract `Call` gives the whole call of `lean_obj_once_cold` the empty trace, so it
covers only initializers that emit no event.
-/
def InitRun (program : CheckedProgram) (runtime : Runtime.Interface) (init : Value)
    (memory initialized : Memory.State) (value : Value) : Prop :=
  ∃ (function : Clight.Function) (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (traces : List runtime.Trace),
    (clightModel program runtime).findFunction init = some (.internal function) ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set temporary value)
          initialized) ∧
      ∀ trace ∈ traces, trace = runtime.emptyTrace

/--
`InitSilent program runtime function`: in `clightModel program runtime` with the Clight1 entry,
every run of a call of `function` with no argument from a caller frame whose own continuation is
empty (`.stop`), for every caller function, result temporary, caller locals and temporaries and
memory, has only the empty trace of `runtime`, as `InitRun` requires of the initializer of a once
cell. Such a run is the initializer's own execution, followed after the return into the caller
frame (`Step.returnState`) by at most the caller's exit: the caller resumes at `skip` with the
continuation `.stop`, whose only step is `Step.skipCall` with the empty trace, to a returning state
with the continuation `.stop`, from which no step leaves. No step of a caller after the return is
part of the premise (quantified over every caller continuation, the premise would require the
caller's own later steps to be silent too). `Call.cold_warm_of_callRun` takes the run of
`InitRun` that the refinement of the initializer gives at such a frame. The premise is on the
initializer alone, a function with no argument (`init` of type `T (*)(void)` for the slot type `T`
of every once read of `lean.h`, lines 3821-3889), so it is the silence premise of the cold path of
every once read, the scalar ones `lean_uint8_once_cold` to `lean_float_once_cold` as well as
`lean_obj_once_cold`.
-/
def InitSilent (program : CheckedProgram) (runtime : Runtime.Interface)
    (function : Clight.Function) : Prop :=
  ∀ (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) (traces : List runtime.Trace)
    (later : ClightSemantics.State (clightModel program runtime)),
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some temporary) caller callerLocals callerTemps .stop) memory)
        traces later →
      ∀ trace ∈ traces, trace = runtime.emptyTrace

/-- Every function is silent when every trace of `runtime` is the empty one, as for the traces
`Unit` of `Runtime.Interface.empty`. -/
theorem InitSilent.of_trace_eq {program : CheckedProgram} {runtime : Runtime.Interface}
    {function : Clight.Function} (silent : ∀ trace : runtime.Trace, trace = runtime.emptyTrace) :
    InitSilent program runtime function :=
  fun _ _ _ _ _ _ _ _ trace _ => silent trace

end OnceColdRuntimeLayer

/-- Every run of the walk of `lean_mark_persistent` stores 0 into the `m_rc` words of blocks that
are not blocks of a global symbol, and nothing else (`MarkPersistentMemory`). -/
theorem MarkPersistentMemoryRun.markPersistentMemory {input : Clight.ProgramInput}
    {worklist worklist' : List Value} {memory final : Memory.State}
    (run : MarkPersistentMemoryRun input worklist memory worklist' final) :
    MarkPersistentMemory input memory final := by
  induction run with
  | refl => exact .done _
  | tail step _ rest =>
      cases step with
      | scalar => exact rest
      | persistent => exact rest
      | mark _ _ heap _ _ _ _ store | closure _ _ heap _ _ store | array _ _ heap _ _ store
      | atom _ _ heap _ _ store | task _ _ heap _ _ store => exact .mark heap store rest

namespace OnceStatics

/--
**A cold transition leaves the cell warm with the initializer's value.** If the identifiers
`slotIdent` and `cellIdent` name the distinct blocks `slot` and `cell` of
`Global.ofProgram input`, both in `reserved`, then every transition of the `cold` rule of
`OnceColdRuntimeLayer.Call` on `&c`, `&c_once` and `init` (from `initialized`, the memory after
the run of `init` that returned `target`, through the store of `target` into the slot, a
`lean_mark_persistent` marking, the store of 1 into the state and the store of 0 into the lock
word, to `final`, with the word `result` of the slot) in which `target` is related in
`allocation` to the source object `value` leaves the one-entry table of
`(name, slotIdent, cellIdent)` with the stored value `value` warm in `final`, and returns
`target`.
-/
theorem warm_of_cold {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {name : Name} {slotIdent cellIdent : Clight.Ident}
    {slot cell : Block} {value : SourceValue} {target result : Value}
    {initialized stored marked published final : Memory.State}
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : allocation.ValueRelation value target)
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (storeSlot : initialized.store .int64 slot 0 target = some stored)
    (mark : MarkPersistentMemory input stored marked)
    (storeState : marked.store .int32 cell 0 (.int 1) = some published)
    (release : published.store .int32 cell 4 (.int 0) = some final)
    (returned : final.load .int64 slot 0 = some result) :
    (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm input reserved
      allocation final ∧ result = target := by
  have slotLoad : final.load .int64 slot 0 = some target := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct storeState).load .int64 0,
      ← (mark.agreesAt slotSymbol).load .int64 0, Memory.State.load_store_same storeSlot,
      decode_encode_int64_of_object relation.representation isObject]
  refine ⟨?_, Option.some.inj (returned.symm.trans slotLoad)⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, ?_,
    by rw [slotChunk_of_isObject isObject]; exact slotLoad, relation⟩
  rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) release
      (by decide),
    Memory.State.load_store_same storeState]
  rfl

/--
`ColdOrWarm input statics cells reserved allocation memory`: every once cell of the table `statics`
is related in `memory` to the source cell `cells name` of its name, empty or filled. For every
entry, both identifiers name blocks of `Global.ofProgram input` that are in `reserved`, the cell is
unlocked (`OnceCellUnlocked`: its lock word at offset 4 loads 0 and is writable, as
`LEAN_ONCE_CELL_INITIALIZER` and every call of `lean_obj_once_cold` leave it), and either
the source cell is empty and the cell block holds the 32-bit state 0 at offset 0 (as
`LEAN_ONCE_CELL_INITIALIZER` leaves it), with the distinct slot and cell blocks writable at
offset 0, the slot at the chunk of the stored value `statics.value name` (`slotChunk`: a 64-bit
word for an object, the chunk of its type for a scalar) and the cell as a 32-bit word (cold), or
the source cell holds a value, the cell block holds the state 1 and the slot block holds, at
offset 0 at the chunk of the value (`slotChunk`), a value related in `allocation` to it (warm, as
in `Warm`).
-/
def ColdOrWarm (input : Clight.ProgramInput) (statics : OnceStatics)
    (cells : Name → Option SourceValue) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop :=
  ∀ entry ∈ statics.cells, ∃ slot cell,
    (Global.ofProgram input).findSymbol entry.2.1 = some slot ∧ reserved slot ∧
      (Global.ofProgram input).findSymbol entry.2.2 = some cell ∧ reserved cell ∧
      OnceCellUnlocked memory cell ∧
      ((cells entry.1 = none ∧ slot ≠ cell ∧ memory.load .int32 cell 0 = some (.int 0) ∧
          memory.validAccess (slotChunk (statics.value entry.1)) slot 0 .writable = true ∧
          memory.validAccess .int32 cell 0 .writable = true) ∨
        ∃ value target, cells entry.1 = some value ∧
          memory.load .int32 cell 0 = some (.int 1) ∧
          memory.load (slotChunk value) slot 0 = some target ∧
          EmbeddedValueRelation allocation.embedding value target)

/-- A warm table whose cells are unlocked is cold or warm with every source cell filled with its
stored value. -/
theorem Warm.coldOrWarm {input : Clight.ProgramInput} {statics : OnceStatics}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (warm : statics.Warm input reserved allocation memory)
    (unlocked : ∀ entry ∈ statics.cells, ∀ cell,
      (Global.ofProgram input).findSymbol entry.2.2 = some cell → OnceCellUnlocked memory cell) :
    statics.ColdOrWarm input (fun name => some (statics.value name)) reserved allocation
      memory := by
  intro entry member
  obtain ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, state, load,
    relation⟩ := warm entry member
  exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved,
    unlocked entry member cell cellSymbol, .inr ⟨_, target, rfl, state, load, relation⟩⟩

/-- `ColdOrWarm` passes to an allocation that extends `allocation` and to a memory that preserves
the `reserved` blocks of `memory`. -/
theorem ColdOrWarm.transport {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells : Name → Option SourceValue} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {memory laterMemory : Memory.State}
    (related : statics.ColdOrWarm input cells reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    statics.ColdOrWarm input cells reserved laterAllocation laterMemory := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, cold | warm⟩ :=
    related entry member
  · obtain ⟨empty, distinct, state, slotWritable, cellWritable⟩ := cold
    exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved,
      unlocked.ofAgreesAt (preserves.agrees cell cellReserved), .inl ⟨empty, distinct,
      by rw [← (preserves.agrees cell cellReserved).load .int32 0, state],
      by rw [← (preserves.agrees slot slotReserved).validAccess _ 0 .writable, slotWritable],
      by rw [← (preserves.agrees cell cellReserved).validAccess .int32 0 .writable,
        cellWritable]⟩⟩
  · obtain ⟨value, target, filled, state, load, relation⟩ := warm
    exact ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved,
      unlocked.ofAgreesAt (preserves.agrees cell cellReserved), .inr ⟨value, target,
      filled, by rw [← (preserves.agrees cell cellReserved).load .int32 0, state],
      by rw [← (preserves.agrees slot slotReserved).load _ 0, load],
      relation.transport extends_⟩⟩

/-- `ColdOrWarm` at `reserved` holds at every larger set of blocks. -/
theorem ColdOrWarm.mono {input : Clight.ProgramInput} {statics : OnceStatics}
    {cells : Name → Option SourceValue} {reserved larger : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (related : statics.ColdOrWarm input cells reserved allocation memory)
    (subset : ∀ block, reserved block → larger block) :
    statics.ColdOrWarm input cells larger allocation memory := by
  intro entry member
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, rest⟩ :=
    related entry member
  exact ⟨slot, cell, slotSymbol, subset slot slotReserved, cellSymbol, subset cell cellReserved,
    rest⟩

/-- A block with the permission `requested` at `offset` for `chunk` has it at `subOffset` for
every chunk `smaller` aligned at `subOffset` whose bytes lie inside those of `chunk`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.validAccess_of_subrange
    {memory : Memory.State} {chunk smaller : Clight.MemoryChunk} {block : Block}
    {offset subOffset : Int} {requested : Memory.Permission} (lower : offset ≤ subOffset)
    (upper : subOffset + Int.ofNat (Memory.chunkSize smaller) ≤
      offset + Int.ofNat (Memory.chunkSize chunk))
    (aligned : Memory.aligned smaller subOffset = true)
    (access : memory.validAccess chunk block offset requested = true) :
    memory.validAccess smaller block subOffset requested = true := by
  simp only [Memory.State.validAccess, Bool.and_eq_true] at access ⊢
  exact ⟨memory.rangePermission_of_subrange .current block offset
    (offset + Int.ofNat (Memory.chunkSize chunk)) subOffset
    (subOffset + Int.ofNat (Memory.chunkSize smaller)) requested access.1
    (by simp only [Int.ofNat_eq_natCast] at upper ⊢; omega) lower upper
    (by simp only [Int.ofNat_eq_natCast]; omega), aligned⟩

/-- The slot chunk of every source value (`slotChunk`) takes at most the 8 bytes of a 64-bit
word. -/
theorem chunkSize_slotChunk_le (value : SourceValue) :
    Memory.chunkSize (slotChunk value) ≤ Memory.chunkSize .int64 := by
  unfold slotChunk
  split <;> decide

/--
**At program start every once cell is cold.** In the initial memory of a program with uniquely
named definitions, a table whose every entry names, for its slot, a writable non-volatile global
variable whose initializers take the bytes of the chunk `chunk name` of the name of the entry (8
for `static lean_object * c;`, 1 for `static uint8_t c;`), a chunk at least as wide as the slot
chunk of the stored value of that name (`fits`), and, for its cell, another writable non-volatile
global variable initialized with `OnceCellClight.initializerData` (the lowering of
`LEAN_ONCE_CELL_INITIALIZER`, `lean.h:3817`) is cold or warm with every source cell empty, for
every `reserved` that holds the blocks of the global symbols of `input`: the state and the lock
word of every cell load 0 and are writable, and every slot is writable at the slot chunk of the
stored value of its name (`Memory.State.validAccess_of_subrange`).
-/
theorem coldOrWarm_initialMemory {input : Clight.ProgramInput} {statics : OnceStatics}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {chunk : Name → Clight.MemoryChunk}
    (memoryEquation : Global.initialMemory input = some memory)
    (namesNodup : (input.definitions.map Prod.fst).Nodup)
    (globalsReserved : ∀ identifier block,
      (Global.ofProgram input).findSymbol identifier = some block → reserved block)
    (fits : ∀ entry ∈ statics.cells,
      Memory.chunkSize (slotChunk (statics.value entry.1)) ≤ Memory.chunkSize (chunk entry.1))
    (defined : ∀ entry ∈ statics.cells, entry.2.1 ≠ entry.2.2 ∧
      (∃ slotVariable : Clight.GlobVar Clight.CType,
        (entry.2.1, .variable slotVariable) ∈ input.definitions ∧
          Global.initDataListSize slotVariable.initializers =
            Int.ofNat (Memory.chunkSize (chunk entry.1)) ∧
          slotVariable.readonly = false ∧ slotVariable.volatile = false) ∧
      ∃ cellVariable : Clight.GlobVar Clight.CType,
        (entry.2.2, .variable cellVariable) ∈ input.definitions ∧
          cellVariable.initializers = OnceCellClight.initializerData ∧
          cellVariable.readonly = false ∧ cellVariable.volatile = false) :
    statics.ColdOrWarm input (fun _ => none) reserved allocation memory := by
  intro entry member
  obtain ⟨identifiers, ⟨slotVariable, slotMember, slotSize, slotReadonly, slotVolatile⟩,
    cellVariable, cellMember, cellInitializers, cellReadonly, cellVolatile⟩ :=
    defined entry member
  obtain ⟨slot, slotSymbol, -, slotWritable⟩ :=
    Global.initialMemory_validAccess_writable input memory entry.2.1 slotVariable (chunk entry.1)
      slotSize (by simp [Memory.aligned]) slotReadonly slotVolatile namesNodup slotMember
      memoryEquation
  obtain ⟨cell, cellSymbol, -, readback⟩ :=
    Global.initialMemory_initializersReadback cellVolatile namesNodup cellMember memoryEquation
  obtain ⟨cell', cellSymbol', -, cellWide⟩ :=
    Global.initialMemory_validAccess_writable input memory entry.2.2 cellVariable .int64
      (by rw [cellInitializers]; rfl) rfl cellReadonly cellVolatile namesNodup cellMember
      memoryEquation
  obtain rfl : cell = cell' := Option.some.inj (cellSymbol.symm.trans cellSymbol')
  have state : memory.load .int32 cell 0 = some (.int 0) :=
    readback [] (.int32 0) [.int32 0] .int32 (.int 0) (by rw [cellInitializers]; rfl) rfl
  have lock : memory.load .int32 cell 4 = some (.int 0) :=
    readback [.int32 0] (.int32 0) [] .int32 (.int 0) (by rw [cellInitializers]; rfl) rfl
  have cellWritable : memory.validAccess .int32 cell 0 .writable = true :=
    Memory.State.validAccess_of_subrange (Int.le_refl _) (by decide) rfl cellWide
  have lockWritable : memory.validAccess .int32 cell 4 .writable = true :=
    Memory.State.validAccess_of_subrange (by decide) (by decide) rfl cellWide
  have slotFits := fits entry member
  have distinct : slot ≠ cell := fun same =>
    identifiers ((Global.ofProgram_symbolsDistinct input).injective _ _ _ slotSymbol
      (same ▸ cellSymbol))
  exact ⟨slot, cell, slotSymbol, globalsReserved _ _ slotSymbol, cellSymbol,
    globalsReserved _ _ cellSymbol, ⟨lock, lockWritable⟩,
    .inl ⟨rfl, distinct, state, Memory.State.validAccess_of_subrange (Int.le_refl _)
      (by simp only [Int.ofNat_eq_natCast]; omega) (by simp [Memory.aligned]) slotWritable,
      cellWritable⟩⟩

/-- `initializers` is the data `[.int32 0, .int32 0]` of `LEAN_ONCE_CELL_INITIALIZER`
(`OnceCellClight.initializerData`). -/
def isCellInitializer : List Clight.InitData → Bool
  | [.int32 state, .int32 lock] => state == 0 && lock == 0
  | _ => false

/-- Data that passes `isCellInitializer` is `OnceCellClight.initializerData`. -/
theorem eq_initializerData_of_isCellInitializer {initializers : List Clight.InitData}
    (checked : isCellInitializer initializers = true) :
    initializers = OnceCellClight.initializerData := by
  unfold isCellInitializer at checked
  split at checked
  · simp only [Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨rfl, rfl⟩ := checked
    rfl
  · cases checked

/--
The kernel's check that the definitions `definitions`, found by `List.lookup`, give every entry of
the once cells `cells` of a table the slot and the cell that the C emitter declares for a closed
term
(`static lean_object * c;`, or `static uint8_t c;` for a `UInt8` term, and
`static lean_once_cell_t c_once = LEAN_ONCE_CELL_INITIALIZER;`): the two identifiers are distinct,
the slot is a variable whose initializers take the bytes of the chunk `chunk name` of the name of
the entry, the cell a variable with the data of `LEAN_ONCE_CELL_INITIALIZER` (`isCellInitializer`),
and neither is read-only or volatile.
-/
def cellsDefinedCheck (definitions : List (Clight.Ident × Clight.GlobDef))
    (cells : List (Name × Clight.Ident × Clight.Ident)) (chunk : Name → Clight.MemoryChunk) :
    Bool :=
  cells.all fun entry =>
    decide (entry.2.1 ≠ entry.2.2) &&
      (match definitions.lookup entry.2.1 with
        | some (.variable slotVariable) =>
            decide (Global.initDataListSize slotVariable.initializers =
                Int.ofNat (Memory.chunkSize (chunk entry.1))) &&
              !slotVariable.readonly && !slotVariable.volatile
        | _ => false) &&
      (match definitions.lookup entry.2.2 with
        | some (.variable cellVariable) =>
            isCellInitializer cellVariable.initializers && !cellVariable.readonly &&
              !cellVariable.volatile
        | _ => false)

/--
**At program start every once cell is cold, by the kernel's check of the definitions.** When the
definitions `definitions` pass `cellsDefinedCheck` for the cells of the table `statics` and chunks
`chunk` at least as wide as the slot chunks of the stored values (`fits`), and every definition
found in them by `List.lookup` that is neither a declaration nor a function of `own` is one of
`input` (`lowered`; for a certify input,
`Closing.Input.lowered_mem` gives it for the definitions of the lowered file), the table is cold or
warm with every source cell empty in the initial memory of `input`, as in
`coldOrWarm_initialMemory`.
-/
theorem coldOrWarm_initialMemory_of_cellsDefinedCheck {input : Clight.ProgramInput}
    {statics : OnceStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {definitions : List (Clight.Ident × Clight.GlobDef)}
    {chunk : Name → Clight.MemoryChunk} {own : Clight.Function → Bool}
    (memoryEquation : Global.initialMemory input = some memory)
    (namesNodup : (input.definitions.map Prod.fst).Nodup)
    (globalsReserved : ∀ identifier block,
      (Global.ofProgram input).findSymbol identifier = some block → reserved block)
    (fits : ∀ entry ∈ statics.cells,
      Memory.chunkSize (slotChunk (statics.value entry.1)) ≤ Memory.chunkSize (chunk entry.1))
    (lowered : ∀ identifier definition, definitions.lookup identifier = some definition →
      definition.isFinal own = true → (identifier, definition) ∈ input.definitions)
    (checked : cellsDefinedCheck definitions statics.cells chunk = true) :
    statics.ColdOrWarm input (fun _ => none) reserved allocation memory := by
  refine coldOrWarm_initialMemory memoryEquation namesNodup globalsReserved fits ?_
  intro entry member
  have entryChecked := List.all_eq_true.mp checked entry member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at entryChecked
  obtain ⟨⟨distinct, slotChecked⟩, cellChecked⟩ := entryChecked
  refine ⟨distinct, ?_, ?_⟩
  · split at slotChecked
    · rename_i slotVariable slotLookup
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at slotChecked
      obtain ⟨⟨size, readonly⟩, volatile⟩ := slotChecked
      exact ⟨slotVariable, lowered _ _ slotLookup (Global.isFinal_of_initDataListSize
        (by rw [size]; cases chunk entry.1 <;> decide)), size, readonly, volatile⟩
    · cases slotChecked
  · split at cellChecked
    · rename_i cellVariable cellLookup
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at cellChecked
      obtain ⟨⟨initializers, readonly⟩, volatile⟩ := cellChecked
      have data := eq_initializerData_of_isCellInitializer initializers
      exact ⟨cellVariable, lowered _ _ cellLookup (by unfold Clight.GlobDef.isFinal; rw [data]; rfl),
        data, readonly, volatile⟩
    · cases cellChecked

/-- A one-entry table that is warm in the reserved set `larger` is warm in every reserved set
`reserved` that holds the blocks `slot` and `cell` of its two identifiers. -/
theorem Warm.restrict_singleton {input : Clight.ProgramInput} {reserved larger : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} {name : Name}
    {slotIdent cellIdent : Clight.Ident} {slot cell : Block} {value : Name → SourceValue}
    (warm : (OnceStatics.mk [(name, slotIdent, cellIdent)] value).Warm input larger allocation
      memory)
    (slotSymbol : (Global.ofProgram input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) :
    (OnceStatics.mk [(name, slotIdent, cellIdent)] value).Warm input reserved allocation
      memory := by
  intro entry member
  obtain ⟨slot', cell', target, slotSymbol', -, cellSymbol', -, stateLoad, slotLoad,
    valueRelated⟩ := warm entry member
  simp only [List.mem_singleton] at member
  subst member
  obtain rfl := Option.some.inj (slotSymbol'.symm.trans slotSymbol)
  obtain rfl := Option.some.inj (cellSymbol'.symm.trans cellSymbol)
  exact ⟨slot', cell', target, slotSymbol', slotReserved, cellSymbol', cellReserved, stateLoad,
    slotLoad, valueRelated⟩

end OnceStatics

namespace OnceColdRuntimeLayer

/--
**The cold call with the source value (compiler IR → C refinement for the call of `lean_obj_once_cold`).**

Let `init` designate in `clightModel program base` the internal function `initFunction` without
parameters, whose call refines the source run of the closed term from `state` to the source
object `value` in `finalState` (`ClightCallRun` with no argument at the runtime `base`: the
initializer `_init_c` refines the closed term's source definition) and whose own execution is
silent (`InitSilent`). Let the identifiers `slotIdent` and `cellIdent` name the distinct blocks
`slot` and `cell` of the program, both in `reserved`, `slot` writable as a 64-bit word and
`cell` as a 32-bit word at offset 0, and let the world `allocation` relate `state` to `memory`
(`AllocationStateRelation`, every `reserved` block valid) with the cell unlocked
(`OnceCellUnlocked`) and `tok->state` loading 0. Then for every caller function, result
temporary, caller locals and temporaries there are the memory `locked` after the store of 1 into
the lock word, a run of `init` (`InitRun`, the run that `initRefines` gives from that caller frame
with the empty continuation `.stop`, silent by `initSilent`) from `locked` to a
memory `initialized` that keeps every `reserved` block of `locked` and returns a word `target`, a
world `finalAllocation` extending `allocation` in which `target` represents `value` and
`finalState` is related to `initialized`, and the store of `target` into the slot, such that for
every run of the walk of `lean_mark_persistent` from the worklist `[target]` after that store
(`MarkPersistentMemoryRun`) there are the store of 1 into the state after that effect and the
store of 0 into the lock word after it, to a final memory reached by a `cold` transition of the
contract (`Call`) that returns `target`, in which the one-entry table of
`(name, slotIdent, cellIdent)` with the stored value `value` is warm (`OnceStatics.Warm`).
-/
theorem Call.cold_warm_of_callRun {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue}
    {external : Clight.ExternalFunction} {init : Value}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (initRefines :
      ClightCallRun program base projectionIds initFunction resultTyped [] state finalState value)
    (initSilent : InitSilent program base initFunction)
    (parameters : initFunction.parameters = [])
    (initFound : (clightModel program base).findFunction init = some (.internal initFunction))
    (isObject : CertiLean.Runtime.Value.IsObject value)
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess .int64 slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program base))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program base)) :
    ∃ locked initialized target finalAllocation stored,
      memory.store .int32 cell 4 (.int 1) = some locked ∧
      InitRun program base init locked initialized target ∧
      locked.PreservesReservedBlocks reserved initialized ∧
      allocation.Extends finalAllocation ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
      finalAllocation.ValueRelation value target ∧
      initialized.store .int64 slot 0 target = some stored ∧
      ∀ marked, MarkPersistentMemoryRun program.input [target] stored [] marked →
        ∃ published final,
          marked.store .int32 cell 0 (.int 1) = some published ∧
          published.store .int32 cell 4 (.int 0) = some final ∧
          Call base program.input (InitRun program base) external
            [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory base.emptyTrace
            target final ∧
          (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
            reserved finalAllocation final := by
  obtain ⟨locked, acquire⟩ :=
    memory.store_exists_of_validAccess .int32 cell 4 (.int 1) unlocked.2
  have lockedValid : ∀ block, reserved block → locked.validBlock block := fun block member => by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store acquire]
    exact reservedValid block member
  obtain ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final,
      related, -⟩ :=
    initRefines reserved allocation locked [] caller callerLocals callerTemps .stop
      temporary (relation.storeReserved cellReserved acquire) lockedValid .nil
      (by rw [parameters]; exact .nil)
  have run : InitRun program base init locked initialized target :=
    ⟨initFunction, caller, temporary, callerLocals, callerTemps, .stop, traces, initFound,
      steps, initSilent caller temporary callerLocals callerTemps locked traces _ steps⟩
  have stateZero : locked.load .int32 cell 0 = some (.int 0) := by
    rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) acquire
      (by decide)]
    exact cold
  have slotWritable' : initialized.validAccess .int64 slot 0 .writable = true :=
    ((frame.agrees slot slotReserved).validAccess .int64 0 .writable).symm.trans
      (((Memory.State.store_agreesAt_of_ne distinct acquire).validAccess .int64 0
        .writable).symm.trans slotWritable)
  obtain ⟨stored, storeSlot⟩ :=
    initialized.store_exists_of_validAccess .int64 slot 0 target slotWritable'
  refine ⟨locked, initialized, target, finalAllocation, stored, acquire, run, frame, extension,
    final, related, storeSlot, fun marked mark => ?_⟩
  have cellAgreement : locked.AgreesAt marked cell :=
    (frame.agrees cell cellReserved).trans
      ((Memory.State.store_agreesAt_of_ne (Ne.symm distinct) storeSlot).trans
        (mark.markPersistentMemory.agreesAt cellSymbol))
  have cellWritable' : marked.validAccess .int32 cell 0 .writable = true := by
    rw [← cellAgreement.validAccess .int32 0 .writable, Memory.State.validAccess_store acquire]
    exact cellWritable
  obtain ⟨published, storeState⟩ :=
    marked.store_exists_of_validAccess .int32 cell 0 (.int 1) cellWritable'
  have lockWritable : published.validAccess .int32 cell 4 .writable = true := by
    rw [Memory.State.validAccess_store storeState, ← cellAgreement.validAccess .int32 4 .writable,
      Memory.State.validAccess_store acquire]
    exact unlocked.2
  obtain ⟨released, release⟩ :=
    published.store_exists_of_validAccess .int32 cell 4 (.int 0) lockWritable
  have slotLoad : released.load .int64 slot 0 = some target := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load .int64 0,
      ← (Memory.State.store_agreesAt_of_ne distinct storeState).load .int64 0,
      ← (mark.markPersistentMemory.agreesAt slotSymbol).load .int64 0,
      Memory.State.load_store_same storeSlot,
      OnceStatics.decode_encode_int64_of_object related.representation isObject]
    rfl
  exact ⟨published, released, storeState, release,
    .cold named unlocked acquire stateZero run storeSlot mark storeState release slotLoad,
    (OnceStatics.warm_of_cold slotSymbol cellSymbol slotReserved cellReserved distinct related
      isObject storeSlot mark.markPersistentMemory storeState release slotLoad).1⟩

/--
The entry of the Clight1 once read whose slot has the type `valueType` (`clight1TypedFunction`)
on the pointers `&c`, `&c_once` and `init` to offset 0 of `slot`, `cell` and `initBlock`, with
pairwise distinct parameter names, from a world `allocation` that relates `state` to `memory`
(`AllocationStateRelation`, every `reserved` block valid): there are the locals and temporaries
of the entry and its memory `bodyMemory`, which keeps every block of `memory`, and a world
`bodyAllocation` extending `allocation` that relates `state` to `bodyMemory` with the blocks of
`reserved` and the parameter blocks reserved, all of them valid in `bodyMemory`.
-/
theorem clight1TypedOnce_entry {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {valueType : Clight.CType} {state : CertiLean.Runtime.State} {slot cell initBlock : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block) :
    ∃ (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (bodyMemory : Memory.State) (bodyAllocation : BlockAllocation),
      Clight1FunctionEntry program runtime (OnceHeaderClight.clight1TypedFunction ids valueType)
          [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
          memory locals temps bodyMemory ∧
        memory.PreservesExistingBlocks bodyMemory ∧ allocation.Extends bodyAllocation ∧
        AllocationStateRelation projectionIds
          (fun block => reserved block ∨ LocalBlock locals block) bodyAllocation state
          bodyMemory ∧
        ∀ block, (reserved block ∨ LocalBlock locals block) → bodyMemory.validBlock block := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at separated
  obtain ⟨⟨slotCell, slotInit⟩, cellInit⟩ := separated
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime (OnceHeaderClight.clight1TypedFunction ids valueType)
      [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero] memory
      (by simp [OnceHeaderClight.clight1TypedFunction, slotCell, slotInit, cellInit])
      (by
        intro parameter member
        simp only [OnceHeaderClight.clight1TypedFunction, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl | rfl <;> exact .pointer _ _)
      rfl
  obtain ⟨preservation, fresh⟩ := functionEntry1_frame entry
  have bodyInvariant := Memory.functionEntry_localAllocationInvariant program _ entry
  -- the relation at the entry memory, avoiding the reserved blocks and the parameter blocks
  have frontierRelation :
      AllocationStateRelation projectionIds
        (fun block => reserved block ∨ memory.nextBlock.toNat ≤ block.toNat) allocation state
        memory :=
    { relation with
      avoidsReserved := fun address below member =>
        member.elim (relation.avoidsReserved address below)
          (relation.reserveFrontier.avoidsReserved address below) }
  obtain ⟨bodyAllocation, bodyExtension, -, bodyRelation⟩ :=
    frontierRelation.preserveTarget preservation
  refine ⟨locals, temps, bodyMemory, bodyAllocation, entry, preservation, bodyExtension,
    { bodyRelation with
      avoidsReserved := fun address below member =>
        bodyRelation.avoidsReserved address below (member.imp id fresh) }, ?_⟩
  rintro block (member | ⟨identifier, type, lookup⟩)
  · exact preservation.validBlock (reservedValid block member)
  · exact bodyInvariant.blockValid lookup

/--
**The cold path of the Clight1 once read whose slot has the type `valueType`**
(`clight1TypedFunction`: `lean_obj_once` at `objectPointerType ids`, `lean_uint8_once` to
`lean_float_once` at the slot types of the scalar reads), in `clightModel program runtime` with
the Clight1 entry, on the pointers `&c`, `&c_once` and `init` to offset 0 of `slot`, `cell` and
`initBlock`. Let the cold path `ids.onceCold` be the external `external` of the program at the
type of the read (`coldMember`, with pairwise distinct global names and none of the parameter
names of the read), let the entry of the read end in `bodyMemory`, where `tok->state` (offset 0
of `cell`) loads 0, and let the external call of `external` on the three pointers from
`bodyMemory` return the word `callResult`, canonical for `valueType`, with the trace `trace` in
`calledMemory`, from which the parameter blocks are released to `finalMemory`. Then the call of
the read from `memory` returns to every caller frame with `callResult` in the result temporary in
`finalMemory`; the step of the external call has the trace `trace` and every other step the empty
trace. `clight1OnceCold_callReturn` and `clight1ScalarOnceCold_callReturn` are its instances at
the object and the scalar cold paths of `OnceColdRuntimeLayer.Call`.
-/
theorem clight1TypedOnceCold_steps {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType}
    {external : Clight.ExternalFunction} {slot cell initBlock : Block}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory bodyMemory calledMemory finalMemory : Memory.State} {trace : runtime.Trace}
    {callResult : Value}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (entry :
      Clight1FunctionEntry program runtime (OnceHeaderClight.clight1TypedFunction ids valueType)
        [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
        memory locals temps bodyMemory)
    (cold : bodyMemory.load .int32 cell 0 = some (.int 0))
    (call :
      runtime.externalCall external
        [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
        bodyMemory trace callResult calledMemory)
    (canonical : Scalar.CanonicalFor valueType callResult)
    (freeLocals :
      calledMemory.freeList (blocksOfLocals program.composites locals) = some finalMemory)
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
        [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
        (.call (some result) caller callerLocals callerTemps continuation) memory)
      [runtime.emptyTrace, runtime.emptyTrace, runtime.emptyTrace, runtime.emptyTrace,
        runtime.emptyTrace, runtime.emptyTrace, trace, runtime.emptyTrace, runtime.emptyTrace,
        runtime.emptyTrace, runtime.emptyTrace]
      (.executing caller .skip continuation callerLocals (callerTemps.set result callResult)
        finalMemory) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at coldSeparated
  obtain ⟨coldSlot, coldCell, coldInit⟩ := coldSeparated
  obtain ⟨slotRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((pointerMemory program _).pointerAssignmentReadback _ _ slot Offset.zero)
  obtain ⟨cellRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .tail _ _ _ (.head _ _))
    ((pointerMemory program _).pointerAssignmentReadback _ _ cell Offset.zero)
  obtain ⟨initRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .tail _ _ _ (.tail _ _ _ (.head _ _)))
    ((pointerMemory program _).pointerAssignmentReadback _ _ initBlock Offset.zero)
  let resolution :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember namesNodup
      coldMember locals
      (entry.localAbsent (by
        simp [OnceHeaderClight.clight1TypedFunction, coldSlot, coldCell, coldInit]))
  let execution :
      OnceExecution.Clight1TypedColdExecution (clightModel program runtime)
        (Clight1FunctionEntry program runtime) ids valueType external
        (.pointer slot Offset.zero) (.pointer cell Offset.zero) (.pointer initBlock Offset.zero)
        (.int 0) (Scalar.valueOfBool false) callResult callResult
        [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
        trace memory bodyMemory calledMemory finalMemory :=
    { locals := locals
      temps := temps
      entry := entry
      cellParameter := cellRead
      cellBlock := cell
      cellOffset := Offset.zero
      cellValue_eq := rfl
      cellByReference := rfl
      stateDelta := Offset.zero
      stateBitfield := .full
      stateOffset := stateOffset
      stateLoad := by
        show bodyMemory.loadPointer .int32 cell (Offset.add Offset.zero Offset.zero) = _
        rw [Memory.State.loadPointer_eq, Offset.add_zero]
        exact cold
      comparison := rfl
      cold := rfl
      coldValue := resolution.value
      coldClassify := rfl
      coldEvaluation := resolution.evaluation temps
      coldFind := resolution.findFunction
      arguments := .cons slotRead.evaluation rfl
        (.cons cellRead.evaluation rfl (.cons initRead.evaluation rfl .nil))
      externalCall := call
      returnCast := Scalar.cast_canonical _ canonical
      freeLocals := freeLocals }
  exact execution.steps caller result callerLocals callerTemps continuation

/--
**The cold read through `lean_obj_once` with the source value (compiler IR → C refinement for the call of
`lean_obj_once`).**

In the concrete model whose runtime is `base` extended by the contract of `lean_obj_once_cold`
(`extend base program.input (InitRun program base)`), with the Clight1 entry: let
`lean_obj_once_cold` be the external `external` of the program (`coldMember`, with pairwise distinct
global names and none of the parameter names of `lean_obj_once`), let `init`, the pointer to offset
0 of `initBlock`, designate in `clightModel program base` the internal function `initFunction`
without parameters, whose call refines the source run of the closed term from `state` to the
source object `value` in `finalState` (`ClightCallRun` with no argument: `_init_c` refines the
closed term's source definition) and whose own execution is silent (`InitSilent`), and let the
identifiers `slotIdent` and `cellIdent` name the distinct blocks `slot` and `cell` of the program,
both in `reserved`, with `slot` writable as a 64-bit word and `cell` as a 32-bit word at offset 0.
Let the world `allocation` relate `state` to `memory` (`AllocationStateRelation`, every `reserved`
block valid) with `c_once` unlocked (`OnceCellUnlocked`) and loading state 0, as
`LEAN_ONCE_CELL_INITIALIZER` (`lean.h:3817`) leaves it. Then there are a word `target`, a world
`finalAllocation` extending `allocation` in which `target` represents `value`, and the memory
`stored` after the store of 1 into the lock word, the run of `_init_c` and the store of `target`
into the slot, such that for every run of the walk of `lean_mark_persistent` from the worklist
`[target]` and `stored` (`MarkPersistentMemoryRun`) there is a memory `finalMemory` in which the
one-entry table of `(name, slotIdent, cellIdent)` with the stored value `value` is warm
(`OnceStatics.Warm`: state 1 and a slot word related to `value` in `finalAllocation`) and the cell
is unlocked again, and the call of the Clight1 `lean_obj_once(&c, &c_once, _init_c)` from
`memory` returns to every caller frame with `target` in the result temporary in
`finalMemory`. When moreover every block of a
global symbol of the program is in `reserved` and `value` reaches only constructors in the heap of
`finalState` (`ConstructorReach`), then for every source state `sourceMarked` that
`MarkPersistent value` reaches from `finalState` the walk has a run, `finalAllocation` relates
`finalMemory` to `sourceMarked` (`AllocationStateRelation`), and `finalMemory` keeps every
`reserved` block of `memory` other than `slot` and `cell` (`Memory.State.PreservesReservedBlocks`:
the walk writes only blocks of source objects, which avoid `reserved`): the source read
`ClosedConstantRead.initial` of an empty cell, whose run of the closed term `_init_c` refines, ends
in `sourceMarked` with the result `value`.
-/
theorem clight1OnceCold_callReturn {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {initFunction : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (initRefines :
      ClightCallRun program base projectionIds initFunction resultTyped [] state finalState value)
    (initSilent : InitSilent program base initFunction)
    (parameters : initFunction.parameters = [])
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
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
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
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
              AllocationStateRelation projectionIds reserved finalAllocation sourceMarked
                finalMemory ∧
              memory.PreservesReservedBlocks
                (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) finalMemory) ∧
          ∀ (caller : Clight.Function) (result : Clight.Ident)
            (callerLocals : ClightSemantics.LocalEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (callerTemps : ClightSemantics.TempEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (continuation : ClightSemantics.Continuation
              (clightModel program (extend base program.input (InitRun program base)))),
            ClightSemantics.Steps
              (clightModel program (extend base program.input (InitRun program base)))
              (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
              (.calling (.internal (OnceHeaderClight.clight1Function ids))
                [.pointer slot Offset.zero, .pointer cell Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some result) caller callerLocals callerTemps continuation) memory)
              [base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
                base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
                base.emptyTrace, base.emptyTrace, base.emptyTrace]
              (.executing caller .skip continuation callerLocals
                (callerTemps.set result target) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, bodyAllocation, entry, preservation, bodyExtension,
      localRelation, localValid⟩ :=
    clight1TypedOnce_entry (runtime := extend base program.input (InitRun program base))
      (valueType := OnceHeaderClight.objectPointerType ids) (slot := slot) (cell := cell)
      (initBlock := initBlock) separated relation reservedValid
  have bodyInvariant := Memory.functionEntry_localAllocationInvariant program _ entry
  have blocksInjective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program _ entry
  have cellValid := reservedValid cell cellReserved
  have bodyCold : bodyMemory.load .int32 cell 0 = some (.int 0) := by
    rw [← (preservation.agrees cell cellValid).load .int32 0]
    exact cold
  have bodySlotWritable : bodyMemory.validAccess .int64 slot 0 .writable = true := by
    rw [← (preservation.agrees slot (reservedValid slot slotReserved)).validAccess]
    exact slotWritable
  have bodyCellWritable : bodyMemory.validAccess .int32 cell 0 .writable = true := by
    rw [← (preservation.agrees cell cellValid).validAccess]
    exact cellWritable
  obtain ⟨locked, initialized, target, finalAllocation, stored, acquire, -, frame, extension,
      stateRelation, related, storeSlot, filled⟩ :=
    Call.cold_warm_of_callRun (name := name) (external := external) initRefines initSilent
      parameters initFound isObject named slotSymbol cellSymbol (Or.inl slotReserved)
      (Or.inl cellReserved) distinct localRelation localValid
      (unlocked.ofAgreesAt (preservation.agrees cell cellValid)) bodyCold bodySlotWritable
      bodyCellWritable (OnceHeaderClight.clight1Function ids) ids.callTemporary locals temps
  refine ⟨target, finalAllocation, stored, bodyExtension.trans extension, related,
    fun globalsReserved reach sourceMarked sourceMark =>
      (stateRelation.coldWalk related
        (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
        (Or.inl slotReserved) reach storeSlot sourceMark).imp fun _ found => found.1,
    fun marked mark => ?_⟩
  obtain ⟨published, final, storeState, release, call, warm⟩ := filled marked mark
  have calledInvariant : Memory.LocalAllocationInvariant program.composites locals final :=
    localAllocationInvariant_of_store
      (localAllocationInvariant_of_store
        (mark.markPersistentMemory.localAllocationInvariant
          (localAllocationInvariant_of_store
            ((localAllocationInvariant_of_store bodyInvariant acquire).ofPreservesReservedBlocks
              frame (fun lookup => Or.inr ⟨_, _, lookup⟩))
            storeSlot))
        storeState)
      release
  obtain ⟨finalMemory, freedEquation⟩ := calledInvariant.freeLocalsExists blocksInjective
  have freedFrame : final.PreservesReservedBlocks reserved finalMemory :=
    (Memory.State.PreservesReservedBlocks.refl reserved final).freeList
      (fun range member owned =>
        Memory.functionEntry_blocksOfLocalsFresh program _ entry range member
          (reservedValid _ owned))
      freedEquation
  refine ⟨finalMemory,
    (warm.restrict_singleton slotSymbol cellSymbol slotReserved cellReserved).transport
      (BlockAllocation.Extends.refl _) freedFrame,
    (OnceCellUnlocked.of_store_zero release).ofAgreesAt (freedFrame.agrees cell cellReserved),
    fun globalsReserved reach sourceMarked sourceMark => ?_,
    fun caller result callerLocals callerTemps continuation =>
      clight1TypedOnceCold_steps namesNodup coldMember coldSeparated stateOffset entry bodyCold
        (call_extend call)
        (related.canonicalFor_objectPointer isObject (.struct ids.objectComposite Clight.noAttr)
          Clight.noAttr)
        freedEquation caller result callerLocals callerTemps continuation⟩
  have freed :=
    ((stateRelation.coldStores related
      (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
      (Or.inl slotReserved) (Or.inl cellReserved) reach storeSlot mark storeState
      sourceMark).storeReserved (Or.inl cellReserved) release).freeListReserved
      (fun range member => Or.inr (localBlock_of_mem_blocksOfLocals member)) freedEquation
  obtain ⟨walked, walk, -, -, markFrame⟩ :=
    stateRelation.coldWalk related
      (fun identifier block symbol => Or.inl (globalsReserved identifier block symbol))
      (Or.inl slotReserved) reach storeSlot sourceMark
  obtain rfl := mark.deterministic walk
  exact ⟨{ freed with
    avoidsReserved := fun address below member =>
      freed.avoidsReserved address below (Or.inl member) },
    ((((((preservation.preservesReservedBlocks fun block member =>
      reservedValid block member.1).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) acquire)).trans
      (frame.mono fun _ member => Or.inl member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.1 rfl) storeSlot)).trans
      (markFrame.mono fun _ member => Or.inl member.1)).trans
      ((Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl)
        storeState).trans
        (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) release))).trans
      (freedFrame.mono fun _ member => member.1)⟩

/--
**The cold call of a scalar once read from one run of its initializer.** The statement of
`Call.scalarCold_warm_of_callRun` with, in place of the refinement `initRefines` of the
initializer at every world, its run `initRun` from the memory `locked` after the store of 1 into
the lock word, which keeps the blocks of `kept` (the slot and the cell among them) and relates
`finalState` to its final memory at `reserved`; the run of `init` then keeps the blocks of `kept`.
The property `after` of the final memory and world of the run, if `initRun` gives it, holds of
`initialized` and `finalAllocation`. An initializer that reads once cells itself has such a run
from the worlds in which its cells are cold or warm, keeping the reserved blocks other than those
cells, with those cells cold or warm again as `after`.
-/
theorem Call.scalarCold_warm_of_run {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {initFunction : Clight.Function}
    {finalState : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {init : Value}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {after : Memory.State → BlockAllocation → Prop}
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program base))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program base))
    (initRun : ∀ locked, memory.store .int32 cell 4 (.int 1) = some locked →
      ∃ target initialized finalAllocation traces,
        ClightSemantics.Steps (clightModel program base) (Clight1FunctionEntry program base)
          (.calling (.internal initFunction) []
            (.call (some temporary) caller callerLocals callerTemps .stop) locked)
          traces
          (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
            initialized) ∧
        allocation.Extends finalAllocation ∧
        locked.PreservesReservedBlocks kept initialized ∧
        AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
        finalAllocation.ValueRelation value target ∧ after initialized finalAllocation)
    (slotKept : kept slot) (cellKept : kept cell)
    (initSilent : InitSilent program base initFunction)
    (initFound : (clightModel program base).findFunction init = some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ locked initialized target finalAllocation stored published final,
      memory.store .int32 cell 4 (.int 1) = some locked ∧
      InitRun program base init locked initialized target ∧
      locked.PreservesReservedBlocks kept initialized ∧
      allocation.Extends finalAllocation ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
      finalAllocation.ValueRelation value target ∧
      initialized.store (OnceStatics.slotChunk value) slot 0 target = some stored ∧
      stored.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some final ∧
      Call base program.input (InitRun program base) external
        [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory base.emptyTrace
        target final ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation final ∧
      after initialized finalAllocation := by
  obtain ⟨locked, acquire⟩ :=
    memory.store_exists_of_validAccess .int32 cell 4 (.int 1) unlocked.2
  obtain ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final,
      related, afterHolds⟩ := initRun locked acquire
  have run : InitRun program base init locked initialized target :=
    ⟨initFunction, caller, temporary, callerLocals, callerTemps, .stop, traces, initFound,
      steps, initSilent caller temporary callerLocals callerTemps locked traces _ steps⟩
  have stateZero : locked.load .int32 cell 0 = some (.int 0) := by
    rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) acquire
      (by decide)]
    exact cold
  have slotWritable' :
      initialized.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true :=
    ((frame.agrees slot slotKept).validAccess _ 0 .writable).symm.trans
      (((Memory.State.store_agreesAt_of_ne distinct acquire).validAccess _ 0
        .writable).symm.trans slotWritable)
  obtain ⟨stored, storeSlot⟩ :=
    initialized.store_exists_of_validAccess _ slot 0 target slotWritable'
  have cellAgreement : locked.AgreesAt stored cell :=
    (frame.agrees cell cellKept).trans
      (Memory.State.store_agreesAt_of_ne (Ne.symm distinct) storeSlot)
  have cellWritable' : stored.validAccess .int32 cell 0 .writable = true := by
    rw [← cellAgreement.validAccess .int32 0 .writable, Memory.State.validAccess_store acquire]
    exact cellWritable
  obtain ⟨published, storeState⟩ :=
    stored.store_exists_of_validAccess .int32 cell 0 (.int 1) cellWritable'
  have lockWritable : published.validAccess .int32 cell 4 .writable = true := by
    rw [Memory.State.validAccess_store storeState, ← cellAgreement.validAccess .int32 4 .writable,
      Memory.State.validAccess_store acquire]
    exact unlocked.2
  obtain ⟨released, release⟩ :=
    published.store_exists_of_validAccess .int32 cell 4 (.int 0) lockWritable
  have slotLoad : released.load (OnceStatics.slotChunk value) slot 0 = some target := by
    rw [← (Memory.State.store_agreesAt_of_ne distinct release).load _ 0,
      ← (Memory.State.store_agreesAt_of_ne distinct storeState).load _ 0,
      Memory.State.load_store_same storeSlot,
      Memory.decode_encode_of_canonical
        (valueTyped.accessMode_slotChunk surfaceEmission slotLowering)
        (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)]
    rfl
  refine ⟨locked, initialized, target, finalAllocation, stored, published, released, acquire, run,
    frame, extension, final, related, storeSlot, storeState, release,
    .scalarCold path named unlocked acquire stateZero run storeSlot storeState release slotLoad,
    ?_, afterHolds⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, ?_, slotLoad,
    related⟩
  rw [Memory.State.load_store_other_same_block (readChunk := .int32) (readOffset := 0) release
      (by decide),
    Memory.State.load_store_same storeState]
  rfl

/-- The run of an initializer `initFunction` without parameters whose call refines a source run
from `state` to `finalState` returning `value` (`ClightCallRun`), from the memory `locked` after the
store of 1 into the lock word of a reserved cell `cell`: it keeps the reserved blocks and relates
`finalState` to its final memory, the run that `Call.scalarCold_warm_of_run` takes. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ClightCallRun.lockedRun
    {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory locked : Memory.State}
    {cell : Block}
    (initRefines :
      ClightCallRun program base projectionIds initFunction resultTyped [] state finalState value)
    (parameters : initFunction.parameters = [])
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (cellReserved : reserved cell)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program base))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program base))
    (acquire : memory.store .int32 cell 4 (.int 1) = some locked) :
    ∃ target initialized finalAllocation traces,
      ClightSemantics.Steps (clightModel program base) (Clight1FunctionEntry program base)
        (.calling (.internal initFunction) []
          (.call (some temporary) caller callerLocals callerTemps .stop) locked)
        traces
        (.executing caller .skip .stop callerLocals (callerTemps.set temporary target)
          initialized) ∧
      allocation.Extends finalAllocation ∧
      locked.PreservesReservedBlocks reserved initialized ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
      finalAllocation.ValueRelation value target := by
  have lockedValid : ∀ block, reserved block → locked.validBlock block :=
    fun block member => by
      unfold Memory.State.validBlock
      rw [Memory.State.nextBlock_store acquire]
      exact reservedValid block member
  obtain ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final,
      related, -⟩ :=
    initRefines reserved allocation locked [] caller callerLocals callerTemps .stop
      temporary (relation.storeReserved cellReserved acquire) lockedValid .nil
      (by rw [parameters]; exact .nil)
  exact ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final, related⟩

/--
**The cold call of a scalar once read with the source value (compiler IR → C refinement for the call of its
cold path).**

The statement of `Call.cold_warm_of_callRun` for the cold paths of the scalar once reads, the
rule `scalarCold` of `Call`. Let the source value `value` have the IR type `type`
(`GeneratedValueType`) that emits as the Surface C type `surface`, lowered at the LP64 context to
the slot type `valueType`, and let `coldName` be a path of `scalarColdPaths` at the chunk of the
slot of `value` (`OnceStatics.slotChunk`; `GeneratedValueType.mem_scalarColdPaths` gives
`lean_uint8_once_cold` to `lean_float_once_cold` for the slot types of their kinds) named by
`external`. Let `init` designate in `clightModel program base` the internal function
`initFunction` without parameters, whose call refines the source run of the closed term from
`state` to `value` in `finalState` (`ClightCallRun` with no argument at the runtime `base`) and
whose own execution is silent (`InitSilent`). Let the identifiers `slotIdent` and `cellIdent` name
the distinct blocks `slot` and `cell` of the program, both in `reserved`, `slot` writable at the
chunk of `value` and `cell` as a 32-bit word at offset 0, and let the world `allocation` relate
`state` to `memory` (`AllocationStateRelation`, every `reserved` block valid) with the cell
unlocked (`OnceCellUnlocked`) and `tok->state` loading 0. Then for every caller function, result
temporary, caller locals and temporaries there are the memory `locked` after the store of 1 into
the lock word, a run of `init` (`InitRun`, the run that `initRefines` gives from that caller frame
with the empty continuation `.stop`, silent by `initSilent`) from `locked` to a memory
`initialized` that keeps every `reserved` block of `locked` and returns a word `target`, a world
`finalAllocation` extending `allocation` in which `target` represents `value` and `finalState` is
related to `initialized`, and the stores of `target` into the slot at the chunk of `value`, of 1
into the state and of 0 into the lock word, to a final memory reached by a `scalarCold` transition
of the contract (`Call`) that returns `target`, in which the one-entry table of
`(name, slotIdent, cellIdent)` with the stored value `value` is warm (`OnceStatics.Warm`). No
scalar path calls `lean_mark_persistent`, so no walk is quantified.
-/
theorem Call.scalarCold_warm_of_callRun {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {init : Value}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (initRefines :
      ClightCallRun program base projectionIds initFunction resultTyped [] state finalState value)
    (initSilent : InitSilent program base initFunction)
    (parameters : initFunction.parameters = [])
    (initFound : (clightModel program base).findFunction init = some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program base))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program base)) :
    ∃ locked initialized target finalAllocation stored published final,
      memory.store .int32 cell 4 (.int 1) = some locked ∧
      InitRun program base init locked initialized target ∧
      locked.PreservesReservedBlocks reserved initialized ∧
      allocation.Extends finalAllocation ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState initialized ∧
      finalAllocation.ValueRelation value target ∧
      initialized.store (OnceStatics.slotChunk value) slot 0 target = some stored ∧
      stored.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some final ∧
      Call base program.input (InitRun program base) external
        [.pointer slot Offset.zero, .pointer cell Offset.zero, init] memory base.emptyTrace
        target final ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation final := by
  obtain ⟨locked, initialized, target, finalAllocation, stored, published, final, acquire, run,
      frame, extension, related, valueRelated, storeSlot, storeState, release, call, warm, -⟩ :=
    Call.scalarCold_warm_of_run (after := fun _ _ => True) caller temporary callerLocals
      callerTemps
      (fun locked acquire =>
        let ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final,
            related⟩ :=
          initRefines.lockedRun parameters relation reservedValid cellReserved caller temporary
            callerLocals callerTemps acquire
        ⟨target, initialized, finalAllocation, traces, steps, extension, frame, final, related,
          trivial⟩)
      slotReserved cellReserved initSilent initFound valueTyped surfaceEmission
      slotLowering path named slotSymbol cellSymbol slotReserved cellReserved distinct unlocked cold
      slotWritable cellWritable
  exact ⟨locked, initialized, target, finalAllocation, stored, published, final, acquire, run,
    frame, extension, related, valueRelated, storeSlot, storeState, release, call, warm⟩

/--
**The cold read through a scalar once read from one run of its initializer inside the read.** The
statement of `clight1ScalarOnceCold_callReturn` with, in place of the refinement `initRefines` of
the initializer at every world, its run `initRun` from every world of the body of the once read
(locals `locals` fresh at the entry, the relation at the reserved blocks and those locals) after
the store of 1 into the lock word, which keeps the blocks of `kept` (reserved, the slot and the
cell among them) and the locals; the final memory then keeps the blocks of `kept` other than the
slot and the cell. A fact `after` that the run establishes at its final memory and world comes
back with a memory from which the final one keeps the reserved blocks other than the slot and
the cell. An initializer that reads once cells itself has such a run from the worlds in which its
cells are cold or warm, keeping the reserved blocks other than those cells, and leaves its cells
cold or warm again (the fact `after`).
-/
theorem clight1ScalarOnceCold_callReturn_of_run {program : CheckedProgram}
    {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {initFunction : Clight.Function}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {after : Memory.State → BlockAllocation → Prop}
    (initRun :
      ∀ (locals : ClightSemantics.LocalEnvironment (clightModel program base))
        (temps : ClightSemantics.TempEnvironment (clightModel program base))
        (bodyAllocation : BlockAllocation) (bodyMemory locked : Memory.State),
        allocation.Extends bodyAllocation → memory.PreservesExistingBlocks bodyMemory →
        (∀ {block}, LocalBlock locals block → memory.nextBlock.toNat ≤ block.toNat) →
        AllocationStateRelation projectionIds
          (fun block => reserved block ∨ LocalBlock locals block) bodyAllocation state
          bodyMemory →
        (∀ block, (reserved block ∨ LocalBlock locals block) → bodyMemory.validBlock block) →
        bodyMemory.store .int32 cell 4 (.int 1) = some locked →
        ∃ target initialized finalAllocation traces,
          ClightSemantics.Steps (clightModel program base) (Clight1FunctionEntry program base)
            (.calling (.internal initFunction) []
              (.call (some ids.callTemporary) (OnceHeaderClight.clight1TypedFunction ids valueType)
                locals temps .stop) locked)
            traces
            (.executing (OnceHeaderClight.clight1TypedFunction ids valueType) .skip .stop locals
              (temps.set ids.callTemporary target) initialized) ∧
          bodyAllocation.Extends finalAllocation ∧
          locked.PreservesReservedBlocks (fun block => kept block ∨ LocalBlock locals block)
            initialized ∧
          AllocationStateRelation projectionIds
            (fun block => reserved block ∨ LocalBlock locals block) finalAllocation finalState
            initialized ∧
          finalAllocation.ValueRelation value target ∧ after initialized finalAllocation)
    (keptReserved : ∀ block, kept block → reserved block)
    (slotKept : kept slot) (cellKept : kept cell)
    (initSilent : InitSilent program base initFunction)
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation finalMemory,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      memory.PreservesReservedBlocks (fun block => kept block ∧ block ≠ slot ∧ block ≠ cell)
        finalMemory ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory cell ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      (∃ initialized, after initialized finalAllocation ∧
        initialized.PreservesReservedBlocks
          (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) finalMemory) ∧
      ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (continuation : ClightSemantics.Continuation
          (clightModel program (extend base program.input (InitRun program base)))),
        ClightSemantics.Steps
          (clightModel program (extend base program.input (InitRun program base)))
          (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            [.pointer slot Offset.zero, .pointer cell Offset.zero,
              .pointer initBlock Offset.zero]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          [base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
            base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
            base.emptyTrace, base.emptyTrace, base.emptyTrace]
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result target) finalMemory) := by
  have slotReserved := keptReserved slot slotKept
  have cellReserved := keptReserved cell cellKept
  obtain ⟨locals, temps, bodyMemory, bodyAllocation, entry, preservation, bodyExtension,
      localRelation, localValid⟩ :=
    clight1TypedOnce_entry (runtime := extend base program.input (InitRun program base))
      (valueType := valueType) (slot := slot) (cell := cell) (initBlock := initBlock)
      separated relation reservedValid
  have bodyInvariant := Memory.functionEntry_localAllocationInvariant program _ entry
  have blocksInjective : locals.BlocksInjective :=
    Memory.functionEntry_localBlocksInjective program _ entry
  have cellValid := reservedValid cell cellReserved
  have bodyCold : bodyMemory.load .int32 cell 0 = some (.int 0) := by
    rw [← (preservation.agrees cell cellValid).load .int32 0]
    exact cold
  have bodySlotWritable :
      bodyMemory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true := by
    rw [← (preservation.agrees slot (reservedValid slot slotReserved)).validAccess]
    exact slotWritable
  have bodyCellWritable : bodyMemory.validAccess .int32 cell 0 .writable = true := by
    rw [← (preservation.agrees cell cellValid).validAccess]
    exact cellWritable
  obtain ⟨locked, initialized, target, finalAllocation, stored, published, final, acquire, -,
      frame, extension, stateRelation, related, storeSlot, storeState, release, call, warm,
      afterInit⟩ :=
    Call.scalarCold_warm_of_run (base := base) (after := after)
      (kept := fun block => kept block ∨ LocalBlock locals block)
      (OnceHeaderClight.clight1TypedFunction ids valueType) ids.callTemporary locals temps
      (fun locked acquire =>
        initRun locals temps bodyAllocation bodyMemory locked bodyExtension preservation
          (functionEntry1_frame entry).2 localRelation localValid acquire)
      (Or.inl slotKept) (Or.inl cellKept) initSilent initFound valueTyped surfaceEmission
      slotLowering path named slotSymbol cellSymbol (Or.inl slotReserved) (Or.inl cellReserved)
      distinct (unlocked.ofAgreesAt (preservation.agrees cell cellValid)) bodyCold
      bodySlotWritable bodyCellWritable
  have calledInvariant : Memory.LocalAllocationInvariant program.composites locals final :=
    localAllocationInvariant_of_store
      (localAllocationInvariant_of_store
        (localAllocationInvariant_of_store
          ((localAllocationInvariant_of_store bodyInvariant acquire).ofPreservesReservedBlocks
            frame (fun lookup => Or.inr ⟨_, _, lookup⟩))
          storeSlot)
        storeState)
      release
  obtain ⟨finalMemory, freedEquation⟩ := calledInvariant.freeLocalsExists blocksInjective
  have freedFrame : final.PreservesReservedBlocks reserved finalMemory :=
    (Memory.State.PreservesReservedBlocks.refl reserved final).freeList
      (fun range member owned =>
        Memory.functionEntry_blocksOfLocalsFresh program _ entry range member
          (reservedValid _ owned))
      freedEquation
  have freed :=
    (((stateRelation.storeReserved (Or.inl slotReserved) storeSlot).storeReserved
      (Or.inl cellReserved) storeState).storeReserved (Or.inl cellReserved)
      release).freeListReserved
      (fun range member => Or.inr (localBlock_of_mem_blocksOfLocals member)) freedEquation
  have outside : memory.PreservesReservedBlocks
      (fun block => kept block ∧ block ≠ slot ∧ block ≠ cell) finalMemory :=
    ((((((preservation.preservesReservedBlocks fun block member =>
      reservedValid block (keptReserved block member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) acquire)).trans
      (frame.mono fun _ member => Or.inl member.1)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.1 rfl) storeSlot)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) storeState)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) release)).trans
      (freedFrame.mono fun block member => keptReserved block member.1)
  have afterFrame : initialized.PreservesReservedBlocks
      (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell) finalMemory :=
    (((Memory.State.PreservesReservedBlocks.store (fun member => member.2.1 rfl) storeSlot).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) storeState)).trans
      (Memory.State.PreservesReservedBlocks.store (fun member => member.2.2 rfl) release)).trans
      (freedFrame.mono fun _ member => member.1)
  exact ⟨target, finalAllocation, finalMemory, bodyExtension.trans extension, related, outside,
    (warm.restrict_singleton slotSymbol cellSymbol slotReserved cellReserved).transport
      (BlockAllocation.Extends.refl _) freedFrame,
    (OnceCellUnlocked.of_store_zero release).ofAgreesAt (freedFrame.agrees cell cellReserved),
    { freed with
      avoidsReserved := fun address below member =>
        freed.avoidsReserved address below (Or.inl member) },
    ⟨initialized, afterInit, afterFrame⟩, fun caller result callerLocals callerTemps continuation =>
      clight1TypedOnceCold_steps namesNodup coldMember coldSeparated stateOffset entry bodyCold
        (call_extend call)
        (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)
        freedEquation caller result callerLocals callerTemps continuation⟩

/--
**The cold read through a scalar once read with the source value (compiler IR → C refinement for the call of
`lean_uint8_once` to `lean_float_once`), one theorem for every kind.**

In the concrete model whose runtime is `base` extended by the contract of the cold paths
(`extend base program.input (InitRun program base)`), with the Clight1 entry: let the source value
`value` have the IR type `type` (`GeneratedValueType`) that emits as the Surface C type `surface`,
lowered at the LP64 context to the slot type `valueType`, and let `coldName` be a path of
`scalarColdPaths` at the chunk of the slot of `value` (`OnceStatics.slotChunk`) named by the
external `external` of the program, the cold path `ids.onceCold` of the Clight1 once read
`clight1TypedFunction ids valueType` (`coldMember`, with pairwise distinct global names and none of
the parameter names of the read). For the scalar once read of a `kind` of `ScalarOnceKind`, whose
slot type emits as `kind.surfaceType`, the path is `kind.onceColdName`
(`GeneratedValueType.mem_scalarColdPaths`) and the chunk `kind.chunk`
(`GeneratedValueType.slotChunk_eq_chunk`). Let `init`, the pointer to offset 0 of `initBlock`,
designate in `clightModel program base` the internal function `initFunction` without parameters,
whose call refines the source run of the closed term from `state` to `value` in `finalState`
(`ClightCallRun` with no argument: `_init_c` refines the closed term's source definition) and whose
own execution is silent (`InitSilent`, the silence premise), and let the identifiers `slotIdent` and
`cellIdent` name the distinct blocks `slot` and `cell` of the program, both in `reserved`, with
`slot` writable at the chunk of `value` and `cell` as a 32-bit word at offset 0. Let the world
`allocation` relate `state` to `memory` (`AllocationStateRelation`, every `reserved` block valid)
with `c_once` unlocked (`OnceCellUnlocked`, the lock premise) and loading state 0, as
`LEAN_ONCE_CELL_INITIALIZER` (`lean.h:3817`) leaves it. Then there are a word `target`, a world
`finalAllocation` extending `allocation` in which `target` represents `value`, and a memory
`finalMemory` that keeps every `reserved` block of `memory` other than `slot` and `cell`
(`Memory.State.PreservesReservedBlocks`: the read writes only the slot, the state and the lock word
of these two reserved blocks) and in which the one-entry table of `(name, slotIdent, cellIdent)`
with the stored value `value` is warm (`OnceStatics.Warm`: state 1 and a slot word related to
`value` at its chunk), the cell is unlocked again and `finalAllocation` relates `finalState`
(`AllocationStateRelation`), such that the call of the Clight1 once read on `&c`, `&c_once` and
`_init_c` from `memory` returns to every caller frame with `target` in the result temporary in
`finalMemory`, with the empty trace.
-/
theorem clight1ScalarOnceCold_callReturn {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {initFunction : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType} {coldName : String}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident} {slot cell : Block}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (initRefines :
      ClightCallRun program base projectionIds initFunction resultTyped [] state finalState value)
    (initSilent : InitSilent program base initFunction)
    (parameters : initFunction.parameters = [])
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (valueTyped : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotSymbol : (Global.ofProgram program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program.input).findSymbol cellIdent = some cell)
    (slotReserved : reserved slot) (cellReserved : reserved cell) (distinct : slot ≠ cell)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (unlocked : OnceCellUnlocked memory cell)
    (cold : memory.load .int32 cell 0 = some (.int 0))
    (slotWritable : memory.validAccess (OnceStatics.slotChunk value) slot 0 .writable = true)
    (cellWritable : memory.validAccess .int32 cell 0 .writable = true) :
    ∃ target finalAllocation finalMemory,
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell)
        finalMemory ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => value).Warm program.input
        reserved finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory cell ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (continuation : ClightSemantics.Continuation
          (clightModel program (extend base program.input (InitRun program base)))),
        ClightSemantics.Steps
          (clightModel program (extend base program.input (InitRun program base)))
          (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            [.pointer slot Offset.zero, .pointer cell Offset.zero,
              .pointer initBlock Offset.zero]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          [base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
            base.emptyTrace, base.emptyTrace, base.emptyTrace, base.emptyTrace,
            base.emptyTrace, base.emptyTrace, base.emptyTrace]
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result target) finalMemory) :=
  let ⟨target, finalAllocation, finalMemory, extension, valueRelated, frame, warm, released,
      stateRelation, _, steps⟩ :=
    clight1ScalarOnceCold_callReturn_of_run (kept := reserved) (after := fun _ _ => True)
      (fun locals temps _ _ _ _ _ _ bodyRelation bodyValid acquire =>
        let ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
            valueRelated⟩ :=
          initRefines.lockedRun parameters bodyRelation bodyValid (Or.inl cellReserved) _ _
            locals temps acquire
        ⟨target, initialized, finalAllocation, traces, steps, extension, frame, related,
          valueRelated, trivial⟩)
      (fun _ member => member) slotReserved cellReserved initSilent initFound valueTyped
      surfaceEmission slotLowering path named namesNodup coldMember separated coldSeparated
      stateOffset slotSymbol cellSymbol distinct relation reservedValid unlocked cold slotWritable
      cellWritable
  ⟨target, finalAllocation, finalMemory, extension, valueRelated, frame, warm, released,
    stateRelation, steps⟩

/--
**The once read through `lean_obj_once` from a cold or a warm cell, with the source read.**

In the concrete model whose runtime is `base` extended by the contract of `lean_obj_once_cold`,
with the Clight1 entry, under the hypotheses on `lean_obj_once_cold`, the parameters of
`lean_obj_once` and `_init_c` of `clight1OnceCold_callReturn`: let `(name, slotIdent, cellIdent)` be
an entry of the table `statics`, cold or warm in `memory` against the source cells `cells`
(`OnceStatics.ColdOrWarm`), let the world `allocation` relate `state` to `memory`
(`AllocationStateRelation`, every `reserved` block valid, every block of a global symbol of the
program in `reserved`), with an object as the stored value of the table at `name` (`storedObject`:
a cold slot is then writable as a 64-bit word), and let the source read of the cell `cells name`
(`ClosedConstantRead init`) end in `state'` with the object `result`. When the cell is empty, the
call of `_init_c` must refine every run of the initializer `init` from `state` to `result`
(`initRefines`), and `result` must reach only constructors in the heap after that run (`reach`).
Then the identifiers name the blocks `slot` and `cell`, the source cell ends filled with `result`,
and there are a word `target`, a world `finalAllocation` extending `allocation` in which `target`
represents `result` and relates `state'` to a memory `finalMemory`, which keeps every `reserved`
block of `memory` other than `slot` and `cell` and in which the one-entry table of
`(name, slotIdent, cellIdent)` with the stored value `result` is warm and the cell unlocked, such
that the call of the Clight1 `lean_obj_once(&c, &c_once, _init_c)` from `memory` returns to every
caller frame with `target` in the result temporary in `finalMemory`. The runs of `_init_c` from a
caller frame with the empty continuation must be silent (`InitSilent`: the initializer's own
execution, and no step of a caller after its return): the cold path is a silent call. A cold cell
takes the cold path (`clight1OnceCold_callReturn`) and a warm one the warm path
(`clight1OnceWarm_callReturn`).

`initRefines` is a hypothesis: no route proves `ClightCallRun` for the `_init_c` of a closed term
yet.
-/
theorem clight1Once_closedConstantRead {program : CheckedProgram} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ids : OnceHeaderClight.Identifiers}
    {initFunction : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {init : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {state state' : CertiLean.Runtime.State} {cell' : Option SourceValue} {result : SourceValue}
    {external : Clight.ExternalFunction} {initBlock : Block}
    {name : Name} {slotIdent cellIdent : Clight.Ident}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (read : CertiLean.Runtime.ClosedConstantRead init (cells name) state cell' state' result)
    (initRefines :
      ∀ initialized, init state initialized result →
        ClightCallRun program base projectionIds initFunction resultTyped [] state initialized
          result)
    (initSilent : InitSilent program base initFunction)
    (reach :
      ∀ initialized, init state initialized result → ConstructorReach initialized.heap result)
    (parameters : initFunction.parameters = [])
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (isObject : CertiLean.Runtime.Value.IsObject result)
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
    (member : (name, slotIdent, cellIdent) ∈ statics.cells)
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier = some block →
        reserved block)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved allocation memory)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value name)) :
    ∃ slot cell target finalAllocation finalMemory traces,
      (Global.ofProgram program.input).findSymbol slotIdent = some slot ∧
      (Global.ofProgram program.input).findSymbol cellIdent = some cell ∧
      cell' = some result ∧
      allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation result target ∧
      AllocationStateRelation projectionIds reserved finalAllocation state' finalMemory ∧
      memory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ slot ∧ block ≠ cell)
        finalMemory ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => result).Warm program.input
        reserved finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory cell ∧
      ∀ (caller : Clight.Function) (resultIdent : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel program (extend base program.input (InitRun program base))))
        (continuation : ClightSemantics.Continuation
          (clightModel program (extend base program.input (InitRun program base)))),
        ClightSemantics.Steps
          (clightModel program (extend base program.input (InitRun program base)))
          (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
          (.calling (.internal (OnceHeaderClight.clight1Function ids))
            [.pointer slot Offset.zero, .pointer cell Offset.zero, .pointer initBlock Offset.zero]
            (.call (some resultIdent) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set resultIdent target) finalMemory) := by
  obtain ⟨slot, cell, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked, cold | warm⟩ :=
    cellsRelated _ member
  · obtain ⟨empty, distinct, cellLoad, slotWritable, cellWritable⟩ := cold
    have slotWord : memory.validAccess .int64 slot 0 .writable = true := by
      rw [← OnceStatics.slotChunk_of_isObject storedObject]
      exact slotWritable
    rw [empty] at read
    cases read with
    | initial run mark =>
        obtain ⟨target, finalAllocation, stored, extension, related, walkExists, filled⟩ :=
          clight1OnceCold_callReturn (name := name) (initRefines _ run) initSilent parameters
            initFound isObject named namesNodup coldMember separated coldSeparated stateOffset
            slotSymbol cellSymbol slotReserved cellReserved distinct relation reservedValid
            unlocked cellLoad slotWord cellWritable
        obtain ⟨walked, walk⟩ := walkExists globalsReserved (reach _ run) _ mark
        obtain ⟨finalMemory, warmFinal, unlockedFinal, stateFinal, steps⟩ := filled walked walk
        obtain ⟨stateRelation, frame⟩ := stateFinal globalsReserved (reach _ run) _ mark
        exact ⟨slot, cell, target, finalAllocation, finalMemory, _, slotSymbol, cellSymbol, rfl,
          extension, related, stateRelation, frame, warmFinal, unlockedFinal, steps⟩
  · obtain ⟨value, target, filledCell, cellLoad, slotLoad, related⟩ := warm
    rw [filledCell] at read
    cases read with
    | stored =>
        have slotWord : memory.load .int64 slot 0 = some target := by
          rw [← OnceStatics.slotChunk_of_isObject isObject]
          exact slotLoad
        obtain ⟨finalMemory, preservation, steps⟩ :=
          clight1OnceWarm_callReturn (program := program)
            (runtime := extend base program.input (InitRun program base))
            (slotOffset := Offset.zero) (cellOffset := Offset.zero)
            (initValue := .pointer initBlock Offset.zero) separated stateOffset
            (reservedValid _ slotReserved) (reservedValid _ cellReserved) cellLoad slotWord
            (fun _ => Scalar.cast_canonical _ (related.canonicalFor_objectPointer isObject
              (.struct ids.objectComposite Clight.noAttr) Clight.noAttr))
        obtain ⟨finalAllocation, extension, -, finalRelation⟩ :=
          relation.preserveTarget preservation
        have warmTable :
            (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => result).Warm program.input
              reserved allocation memory := by
          intro entry found
          simp only [List.mem_singleton] at found
          subst found
          exact ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, cellLoad,
            slotLoad, related⟩
        exact ⟨slot, cell, target, finalAllocation, finalMemory, _, slotSymbol, cellSymbol, rfl,
          extension, related.transport extension, finalRelation,
          (preservation.preservesReservedBlocks reservedValid).mono fun _ member => member.1,
          warmTable.transport extension (preservation.preservesReservedBlocks reservedValid),
          unlocked.ofAgreesAt (preservation.agrees cell (reservedValid _ cellReserved)), steps⟩

end OnceColdRuntimeLayer

end CertiLean.CompCert.V318.Concrete.Runtime
