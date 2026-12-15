/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Once
import CertiLean.Simulation.Concrete.Body.OnceColdReadLet

/-!
# The runtime and the claim shape of a body that reads a once cell from a cold or a warm cell

`OnceCallRefines` (EndToEnd/Closing/Once.lean) is the claim of a body that reads a once cell, at
the runtime `dispatcher program` of certify's claims, for the caller worlds whose cells are warm:
that runtime has no transition for the cold paths `lean_obj_once_cold` and `lean_uint8_once_cold`
to `lean_float_once_cold`, and the claim keeps every reserved block, while the read of a cold cell
writes the slot, the state and the lock word of two reserved blocks. This module states the
runtime with the cold paths and the claim shape for the caller worlds whose cells are cold or
warm:

* `onceColdDispatcher program`: `dispatcher program` extended by the contract of the cold paths
  (`OnceColdRuntimeLayer.extend`), whose initializer calls run in `dispatcher program`
  (`OnceColdRuntimeLayer.InitRun`);
* `OnceStatics.OutsideCells input reserved`: the `reserved` blocks other than the slots and the
  cells of a table of once cells;
* `OnceColdCallReturn`: the outcome of a call at `onceColdDispatcher program`: a return to every
  caller frame in a memory that keeps the blocks of `OutsideCells`, where the table is warm
  (`OnceStatics.Warm`) with every cell unlocked (`OnceCellUnlocked`), related to the source state
  after the call, with a result related to the source result;
* `OnceInitRefines program initFunction value`: the premise that the initializer `_init_c` takes no
  parameter and that every call of it at `dispatcher program` returns a word related to `value`;
  `OnceInitRefines.of_computes` gives it for an initializer that computes such a word
  (`Computes`);
* `OnceColdCallRefines`: the claim of a body that reads once cells from every caller world whose
  cells are cold or warm (`OnceStatics.ColdOrWarm`), at `onceColdDispatcher program`: a return
  that keeps the blocks of `OutsideCells` and relates the source state and the result after the
  call. It states nothing on the cells after the call: a path of the body need not read every
  cell, so a cold cell may stay cold;
* `Closing.Input.CalleeEntryReady.onceColdReadsCallRefines`: the claim `OnceColdCallRefines` of a
  body `let x₁ := c₁; …; let xₖ := cₖ; next` that starts with scalar once reads
  (`lean_uint8_once` to `lean_float_once`) of distinct cells (`Closing.Input.ScalarColdRead`,
  `ScalarColdRead.chain`, `ScalarColdRead.Apart`), over the table of their cells, under the
  premise `OnceInitRefines` of each initializer (`OnceInitRefines.of_computes` gives
  it from a `Computes` run of the initializer, and certify keeps it a premise). Each read is a step
  `LocatedRecursiveWith.onceColdReadLet` to a root frame without its slot and cell
  (`ScalarColdRead.located`, `ScalarColdRead.keptBlocks`).
  The once route of certify states it at the scalar once reads at the head of a body, with the
  header links of the body (`f.certified.refines_cold`);
  `Closing.Input.CalleeEntryReady.onceColdCallRefines` is its one-read instance with no link.
  Its call run is `Closing.Input.CalleeEntryReady.onceReadsCallRun`, at any runtime, any table of
  the caller worlds and any simulation of the reads.

The concrete instances are in `tests/CertiLeanTest/Certify/OnceLock.lean`: the runtime of
`scalarColdProgram` is `onceColdDispatcher scalarColdProgram` (`scalarColdRuntime_dispatcher`), and
the call of its `lean_uint8_once` from the initial memory, cold for its table, has the outcome
`OnceColdCallReturn` (`scalarOnce_coldCallReturn`), and its initializer `_init_l_d` meets
`OnceInitRefines` at the value 7 (`scalarInit_initRefines`). `lean_obj_once` has no claim from a
cold cell.

* `Closing.Input.onceTarget`: the once target of the body validator (`OnceTarget`) of a closed term
  of an input, from the definitions of its once read and its initializer in the lowered file, and
  `Closing.Input.onceCellsCheck`, the kernel's check of the premises `notOwn` and `externs` of
  `Closing.Input.CalleeEntryReady.onceCellsCallRefines` at a table of once cells
  (`of_onceCellsCheck`). The once route of certify validates a body at the table of its once
  targets and applies `onceCellsCallRefines` with them.
* `BodyProfile.onceCold`: the profile `BodyProfile.dispatcher` at `onceColdDispatcher program`,
  with the layers of the runtime lifted to the extension. The once route of certify
  (`Tactic.Certify.Once.refinesColdClaim`) validates the body after the scalar once reads at its
  head under it and states `f.certified.refines_cold`, `OnceColdCallRefines` under the premise
  `OnceInitRefines` of each initializer.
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

/-- The runtime of certify's claims with the cold paths of the once reads: `dispatcher program`
(the generated runtime over `Runtime.Interface.empty`) extended by the contract
`OnceColdRuntimeLayer.Call` of `lean_obj_once_cold` and of the scalar cold paths
`lean_uint8_once_cold` to `lean_float_once_cold` in the definitions of `program`
(`OnceColdRuntimeLayer.extend`), whose initializer calls are the silent runs `InitRun` in
`dispatcher program`. An initializer whose own run reaches a cold path has no `InitRun` here. -/
def onceColdDispatcher (program : CheckedProgram) : Runtime.Interface :=
  OnceColdRuntimeLayer.extend (dispatcher program) program.input
    (OnceColdRuntimeLayer.InitRun program (dispatcher program))

/-- `statics.OutsideCells input reserved block`: `block` is a `reserved` block that is neither the
slot nor the cell of an entry of the table `statics` in `Global.ofProgram input`, the blocks that
the read of a cold cell does not write. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.OnceStatics.OutsideCells
    (statics : OnceStatics) (input : Clight.ProgramInput) (reserved : Block → Prop)
    (block : Block) : Prop :=
  reserved block ∧ ∀ entry ∈ statics.cells,
    (Global.ofProgram input).findSymbol entry.2.1 ≠ some block ∧
      (Global.ofProgram input).findSymbol entry.2.2 ≠ some block

/--
`OnceColdCallReturn program statics projectionIds reserved allocation memory function arguments
finalState result`: for every caller function, caller locals and temporaries, continuation and
result temporary, the call of `function` on `arguments` from `memory`, in
`clightModel program (onceColdDispatcher program)` with the Clight1 entry, steps back to the
caller frame, which executes `skip` with a value `resultValue` in the result temporary, in a
memory `finalMemory`, with a world `finalAllocation` that extends `allocation`, such that
`finalMemory` keeps every block of `statics.OutsideCells program.input reserved`
(`Memory.State.PreservesReservedBlocks`), the table `statics` is warm in it at `reserved`
(`OnceStatics.Warm`) with the cell of every entry unlocked (`OnceCellUnlocked`), `finalAllocation`
relates `finalState` to it (`AllocationStateRelation` at `projectionIds`), and `resultValue`
represents `result`.
-/
def OnceColdCallReturn (program : CheckedProgram) (statics : OnceStatics)
    (projectionIds : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) (function : Clight.Function)
    (arguments : List Value) (finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (caller : Clight.Function)
    (callerLocals :
      ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcher program)))
    (callerTemps :
      ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcher program)))
    (continuation :
      ClightSemantics.Continuation (clightModel program (onceColdDispatcher program)))
    (temporary : Clight.Ident),
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program (onceColdDispatcher program))
        (Clight1FunctionEntry program (onceColdDispatcher program))
        (.calling (.internal function) arguments
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks (statics.OutsideCells program.input reserved) finalMemory ∧
      statics.Warm program.input reserved finalAllocation finalMemory ∧
      (∀ entry ∈ statics.cells, ∀ cell,
        (Global.ofProgram program.input).findSymbol entry.2.2 = some cell →
          OnceCellUnlocked finalMemory cell) ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue

/-- The premise of the cold claim on the initializer `initFunction` of a once cell that stores
`value`: `initFunction` has no parameter, and its call in `clightModel program (dispatcher
program)` refines, from every source state, a run that returns `value` and leaves the state
unchanged (`ClightCallRun` at `dispatcherIds`). `OnceInitRefines.of_computes` proves it from a
`Computes` run of the initializer; certify states the cold claim under it. -/
def OnceInitRefines (program : CheckedProgram) (initFunction : Clight.Function)
    (value : CertiLean.Runtime.Value) : Prop :=
  initFunction.parameters = [] ∧
    ∀ state, ClightCallRun program (dispatcher program) dispatcherIds initFunction (fun _ => True)
      [] state state value

/-- **The premise `OnceInitRefines` of an initializer that computes.** An initializer
`initFunction` without parameters that computes (`Computes`), in `clightModel program
(dispatcher program)` from no argument, a word `word` related to `value` in every world, meets
`OnceInitRefines program initFunction value`: each of its calls is a Clight call run back to the
caller's frame that keeps every block of the calling memory (`ClightCallRun.of_computes`). -/
theorem OnceInitRefines.of_computes {program : CheckedProgram} {initFunction : Clight.Function}
    {value : CertiLean.Runtime.Value} {word : Value}
    (parameters : initFunction.parameters = [])
    (computes :
      CertiLean.Runtime.Header.Inline.Computes program (dispatcher program) initFunction []
        word)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation value word) :
    OnceInitRefines program initFunction value :=
  ⟨parameters, fun _ => Header.ClightCallRun.of_computes
    (fun _ _ arguments => by
      cases arguments
      exact ⟨word, computes, related⟩)
    trivial⟩

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed, over the once cells `statics`,
from every caller world in which each cell of `statics` is cold or warm: in the model of the
top-half primitives whose calls of the names of `statics` read their stored values
(`Primitives.withWarmCells statics.stored`) and whose calls of `declaration` run its body
(`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with arguments of
the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result`
in `bodyState` gives, for every caller world `allocation` that relates `state` to `memory` at
valid `reserved` blocks (at the projection identifiers `dispatcherIds`) in which the table is
cold or warm against source cells `cells` (`OnceStatics.ColdOrWarm`) whose filled cells hold the
stored values of `statics`, for every argument word related to the arguments and cast to the
parameter types of `function`, and for every caller frame, a run of the call of `function` in
`clightModel program (onceColdDispatcher program)` back to the caller frame with a result word
`resultValue` in the result temporary, in a memory that keeps the blocks of
`statics.OutsideCells program.input reserved` (the reserved blocks other than the slots and the
cells of `statics`, which the read of a cold cell writes), in a world extending `allocation` that
relates `Source.Model.leave state bodyState` to it at `reserved`, with `resultValue` related to
`result`, of the generated type of the result type of `declaration`. It is `OnceCallRefines` at
`onceColdDispatcher program` from the caller worlds `OnceStatics.ColdOrWarm` instead of
`OnceStatics.Warm`, with a final memory that keeps `OutsideCells` instead of `reserved`. It states
nothing on the cells after the call: neither that the cells read are warm nor that the cells are
unlocked (`OnceColdCallReturn` states both for one call of a scalar once read).
-/
def OnceColdCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (cells : Name → Option CertiLean.Runtime.Value) (argumentValues : List Value)
      (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcher program)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcher program)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name value, cells name = some value → value = statics.value name) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (onceColdDispatcher program) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcher program))
          (Clight1FunctionEntry program (onceColdDispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (statics.OutsideCells program.input reserved)
          finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

namespace Closing.Input

variable {input : Input}

/--
The program of every input defines the cold path `kind.onceColdName` of the scalar once read of
`kind` (`lean_uint8_once_cold` to `lean_float_once_cold`) as an external named by it, at the
parameter types of the once read's identifiers and the slot type `valueType` to which
`kind.surfaceType` lowers: the lowering of its trusted spec
`RuntimeHeaderClight.scalarOnceColdSpec`. The header of both stages of `Config.lp64WithFacts`
declares it (`externalBoundaryCertificate_of_build`; the inline-closure header defines no cold
path), and the assembled program keeps the header definitions
(`Program.Certificate.headerDefinition_mem`).
-/
theorem scalarOnceColdMember (input : Input) (kind : OnceHeaderClight.ScalarOnceKind)
    {valueType : Clight.CType}
    (slotLowering : ToClight.ofType LP64ClightContext.context kind.surfaceType = .ok valueType) :
    ∃ external, NamedExternal LP64ClightContext.context kind.onceColdName external ∧
      ((lp64OnceIds kind.onceName kind.onceColdName).onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes (lp64OnceIds kind.onceName kind.onceColdName)
          valueType) valueType Clight.defaultCallingConvention)) ∈
        input.program.input.definitions := by
  have lowering : ToClight.ofType LP64ClightContext.context kind.surfaceType =
      .ok (RuntimeHeaderClight.scalarOnceSlotType LP64ClightContext.context kind) := by
    cases kind <;> kernel_rfl
  cases Except.ok.inj (slotLowering.symm.trans lowering)
  have specMember : RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context kind ∈
      RuntimeHeaderClight.externalSpecs LP64ClightContext.context :=
    List.mem_append_right _
      (List.mem_map_of_mem (by cases kind <;> simp [OnceHeaderClight.ScalarOnceKind.all]))
  have certificate : ∀ inlineClosure : Bool,
      Nonempty (RuntimeHeaderClight.ExternalBoundaryCertificate LP64ClightContext.context
        (Config.lp64WithFacts inlineClosure).header
        (RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context kind))
    | false => Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _ _ specMember
        Config.lp64Facts.header_eq
    | true => GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs specMember (by cases kind <;> decide))
        Config.lp64InlineClosureFacts.header_eq
  obtain ⟨⟨identifier, identifier_eq, member⟩⟩ := certificate input.inlineClosure
  have member := input.mem_header (by cases kind <;> decide) identifier_eq member
  cases Option.some.inj identifier_eq
  have arguments :
      (RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context kind).arguments =
        OnceHeaderClight.typedParameterTypes (lp64OnceIds kind.onceName kind.onceColdName)
          (RuntimeHeaderClight.scalarOnceSlotType LP64ClightContext.context kind) := by
    cases kind <;> rfl
  refine ⟨ToClight.externalFunction LP64ClightContext.context kind.onceColdName
    (ToClight.externalSignature
      (RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context kind).arguments
      (RuntimeHeaderClight.scalarOnceSlotType LP64ClightContext.context kind)
      Clight.defaultCallingConvention), ⟨_, rfl⟩, ?_⟩
  rw [← arguments]
  exact input.programCertificate.headerDefinition_mem member

/--
One scalar once read `let x := c` of a chain of once reads at the head of the body of `input`
(`ScalarColdRead.chain`): the `let` `declaration` passes the kernel's check `onceReadCheck` of the
read of the closed term `name` through the scalar once read of `kind` (`lean_uint8_once` to
`lean_usize_once`, `lean_float32_once`, `lean_float_once`) with the identifiers `slot`, `cell` and
`init`, its IR type emits as the slot type `kind.surfaceType`, which lowers at the LP64 context to
`valueType`, and the lowered file defines the once read as its Clight1 body at `valueType`
(`onceDefined`) and `init` as the internal function `initFunction` (`initDefined`), both found by
`List.lookup`.
-/
structure ScalarColdRead (input : Input) where
  declaration : LetDecl .impure
  name : Name
  kind : OnceHeaderClight.ScalarOnceKind
  valueType : Clight.CType
  slot : Clight.Ident
  cell : Clight.Ident
  init : Clight.Ident
  initFunction : Clight.Function
  checked :
    input.onceReadCheck declaration name kind.onceName kind.onceColdName slot cell init = true
  surfaceEmission : Direct.ofImpureType declaration.type = .ok kind.surfaceType
  slotLowering : ToClight.ofType LP64ClightContext.context kind.surfaceType = .ok valueType
  onceDefined :
    input.evaluation.lowered.definitions.lookup
        (lp64OnceIds kind.onceName kind.onceColdName).once =
      some (.function (.internal
        (OnceHeaderClight.clight1TypedFunction (lp64OnceIds kind.onceName kind.onceColdName)
          valueType)))
  initDefined :
    input.evaluation.lowered.definitions.lookup init = some (.function (.internal initFunction))

namespace ScalarColdRead

/-- The entry `(name, slot, cell)` of the read in a table of once cells (`OnceStatics.cells`). -/
def entry (read : ScalarColdRead input) : Name × Clight.Ident × Clight.Ident :=
  (read.name, read.slot, read.cell)

/-- The body that runs the reads `reads` in order, each a `let`, and then `next`. -/
def chain : List (ScalarColdRead input) → Code .impure → Code .impure
  | [], next => next
  | read :: reads, next => .let read.declaration (chain reads next)

/-- Two reads of distinct cells: neither the slot nor the cell of `first` is the slot or the cell
of `second`. An `abbrev`, so `decide` finds its `Decidable` instance through the conjunction. -/
abbrev Apart (first second : ScalarColdRead input) : Prop :=
  first.slot ≠ second.slot ∧ first.slot ≠ second.cell ∧ first.cell ≠ second.slot ∧
    first.cell ≠ second.cell

/-- The blocks of `reserved` that the read keeps: neither the block of its slot nor that of its
cell in `Global.ofProgram input.program.input`, the two blocks that the read of a cold cell
writes. -/
abbrev outside (read : ScalarColdRead input) (reserved : Block → Prop) (block : Block) : Prop :=
  reserved block ∧ (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
    (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block

/-- The blocks of `reserved` that the reads `reads` keep, one read after the other
(`ScalarColdRead.outside`). -/
def keptBlocks : List (ScalarColdRead input) → (Block → Prop) → Block → Prop
  | [], reserved => reserved
  | read :: reads, reserved => keptBlocks reads (read.outside reserved)

/-- A block of `reserved` that is neither the slot nor the cell of a read of `reads` is kept by
the reads (`keptBlocks`). -/
theorem keptBlocks_of_forall {block : Block} :
    ∀ {reads : List (ScalarColdRead input)} {reserved : Block → Prop}, reserved block →
      (∀ read ∈ reads,
        (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
          (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block) →
      keptBlocks reads reserved block
  | [], _, kept, _ => kept
  | read :: reads, reserved, kept, apart =>
      keptBlocks_of_forall (reads := reads) (reserved := read.outside reserved)
        ⟨kept, apart read List.mem_cons_self⟩
        fun other member => apart other (List.mem_cons_of_mem _ member)

/-- The blocks `OnceStatics.OutsideCells` of the table of the reads `reads` are kept by them
(`keptBlocks`). -/
theorem keptBlocks_of_outsideCells {reads : List (ScalarColdRead input)}
    {value : Name → SourceValue} {reserved : Block → Prop} {block : Block}
    (outsideCells :
      (OnceStatics.mk (reads.map entry) value).OutsideCells input.program.input reserved block) :
    keptBlocks reads reserved block :=
  keptBlocks_of_forall outsideCells.1 fun read member =>
    outsideCells.2 (entry read) (List.mem_map_of_mem member)

/-- The readiness of the return types of a chain of reads gives that of the body after it. -/
theorem codeReady_chain {directContext : Direct.Context} {type : Expr} {next : Code .impure} :
    ∀ {reads : List (ScalarColdRead input)},
      ReturnTypeReadiness.CodeReady directContext type (chain reads next) →
        ReturnTypeReadiness.CodeReady directContext type next
  | [], ready => ready
  | _ :: _, ready => codeReady_chain ready.letDecl_next

/--
**A chain of scalar once reads of distinct cells, cold or warm.** In the model of the top-half
primitives whose calls of the names of `statics` read their stored values and whose calls of the
declaration of `input` run its body, at the runtime with the cold paths
`onceColdDispatcher input.program`, a recursive simulation `LocatedRecursiveWith` of the body
`next` at the root frame `⟨keptBlocks reads reserved, rootMemory, returnType⟩` extends to the
body `chain reads next` at the root frame `⟨reserved, rootMemory, returnType⟩`, when every read
of `reads` has its entry in `statics`, a stored value of the IR type of its `let` and an
initializer that returns it (`OnceInitRefines`), the reads are pairwise of distinct cells
(`Apart`), the table of the reads is cold or warm at `reserved` in `rootAllocation` and
`rootMemory` against the source cells `cells` (`OnceStatics.ColdOrWarm`), and every filled source
cell holds the stored value. Each read is `LocatedRecursiveWith.onceColdReadLet` from the frame of
the blocks kept so far to the frame without its slot and cell (`ScalarColdRead.outside`); the
cells of the later reads stay in that frame because the global symbols of a program name pairwise
distinct blocks (`Global.ofProgram_symbolsDistinct`).
-/
theorem located
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcher input.program))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcher input.program))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])) →
        ClightSemantics.State (clightModel input.program (onceColdDispatcher input.program)) →
          Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {rootMemory : Memory.State} {returnType : Expr} {next : Code .impure}
    (loweredFunction : lowered.function = input.function)
    (filled : ∀ name value, cells name = some value → value = statics.value name) :
    ∀ (reads : List (ScalarColdRead input)) (reserved : Block → Prop),
      (∀ read ∈ reads, read.entry ∈ statics.cells) →
      (∀ read ∈ reads, GeneratedValueType (statics.value read.name) read.declaration.type) →
      (∀ read ∈ reads,
        OnceInitRefines input.program read.initFunction (statics.value read.name)) →
      reads.Pairwise Apart →
      (OnceStatics.mk (reads.map entry) statics.value).ColdOrWarm input.program.input cells
        reserved rootAllocation rootMemory →
      LocatedRecursiveWith (some ⟨keptBlocks reads reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcher input.program)
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
        input.program (onceColdDispatcher input.program)
        ((Source.Model.prims.withWarmCells statics.stored).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation (chain reads next)
        clightTail root := by
  intro reads
  induction reads with
  | nil =>
      intro _ _ _ _ _ _ nextRecursive
      exact nextRecursive
  | cons read reads restLocated =>
      intro reserved members valueTyped initRefines apart related nextRecursive
      have head : read ∈ read :: reads := List.mem_cons_self
      obtain ⟨apartHead, apartRest⟩ := List.pairwise_cons.mp apart
      have facts := of_onceReadCheck read.checked
      obtain ⟨info, required, callMode, referenceMode, parameters, slotResolution,
        cellResolution, initResolution⟩ := facts.info
      have namesNodup : (input.program.input.definitions.map Prod.fst).Nodup :=
        input.programCertificate.definitionNamesNodup
      obtain ⟨_, named, coldMember⟩ := input.scalarOnceColdMember read.kind read.slotLowering
      have coldSeparated :
          (lp64OnceIds read.kind.onceName read.kind.onceColdName).onceCold ∉
            [(lp64OnceIds read.kind.onceName read.kind.onceColdName).slotParameter,
              (lp64OnceIds read.kind.onceName read.kind.onceColdName).cellParameter,
              (lp64OnceIds read.kind.onceName read.kind.onceColdName).initParameter] := by
        show LP64ClightContext.sourceIdentifier read.kind.onceColdName ∉
          [LP64ClightContext.sourceIdentifier "loc", LP64ClightContext.sourceIdentifier "tok",
            LP64ClightContext.sourceIdentifier "init"]
        generalize read.kind = kind
        cases kind <;> decide +kernel
      let initTarget :=
        (Laws.globalEnvironment input.program (dispatcher input.program)
          rootMemory).resolveFunctionMemberWithoutLocals namesNodup
          (input.lowered_function_mem read.initDefined)
      have distinct := Global.ofProgram_symbolsDistinct input.program.input
      have restRelated :
          (OnceStatics.mk (reads.map entry) statics.value).ColdOrWarm input.program.input cells
            (read.outside reserved) rootAllocation rootMemory := by
        intro other otherMember
        obtain ⟨second, secondMember, rfl⟩ := List.mem_map.mp otherMember
        obtain ⟨slotBlock, cellBlock, slotSymbol, slotReserved, cellSymbol, cellReserved,
          rest⟩ :=
          related (entry second) (List.mem_map_of_mem (List.mem_cons_of_mem _ secondMember))
        obtain ⟨slotSlot, slotCell, cellSlot, cellCell⟩ := apartHead second secondMember
        exact ⟨slotBlock, cellBlock, slotSymbol,
          ⟨slotReserved, fun found => slotSlot (distinct.injective _ _ _ found slotSymbol),
            fun found => cellSlot (distinct.injective _ _ _ found slotSymbol)⟩,
          cellSymbol,
          ⟨cellReserved, fun found => slotCell (distinct.injective _ _ _ found cellSymbol),
            fun found => cellCell (distinct.injective _ _ _ found cellSymbol)⟩,
          rest⟩
      simp only [chain]
      exact LocatedRecursiveWith.onceColdReadLet
        (ids := lp64OnceIds read.kind.onceName read.kind.onceColdName)
        (statics := OnceStatics.mk ((read :: reads).map entry) statics.value) (cells := cells)
        (kept := read.outside reserved)
        facts.valueShape (valueTyped read head) read.surfaceEmission read.slotLowering
        facts.readName facts.notCurrent required callMode referenceMode parameters rfl rfl
        slotResolution cellResolution initResolution (loweredFunction ▸ facts.notLocal)
        namesNodup (input.lowered_function_mem read.onceDefined)
        (lp64OnceIds_separated read.kind.onceName read.kind.onceColdName)
        (lp64OnceIds_stateOffset read.kind.onceName read.kind.onceColdName input.inlineClosure)
        ((valueTyped read head).mem_scalarColdPaths read.surfaceEmission) named coldMember
        coldSeparated initTarget.symbol initTarget.findFunction (initRefines read head).1
        (initRefines read head).2 (OnceColdRuntimeLayer.InitSilent.of_trace_eq fun _ => rfl)
        related (List.mem_map_of_mem head) rfl
        (fun filledValue filledCell => filled read.name filledValue filledCell)
        (fun _ kept => kept.1) (fun _ kept => kept.2)
        (fun call => by
          rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
          · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
              (OnceStatics.stored_of_mem (members read head)) prim
          · rw [List.mem_singleton] at dMember
            subst dMember
            exact absurd named.symm facts.notOwn)
        trivial
        (restLocated (read.outside reserved)
          (fun other member => members other (List.mem_cons_of_mem _ member))
          (fun other member => valueTyped other (List.mem_cons_of_mem _ member))
          (fun other member => initRefines other (List.mem_cons_of_mem _ member))
          apartRest restRelated nextRecursive)

end ScalarColdRead

/--
**The call of a body that starts with scalar once reads, from the simulation of the reads (the
claim of `CalleeEntryReady.onceColdReadsCallRefines` at any runtime).** For an input whose
`CalleeEntryReady` holds, the facts `body` of its body, extern links `links`, a body
`input.code = chain reads next` whose reads are unlinked, and a continuation `next` certified
over the generated callee at the runtime `runtime` (`CalleeBodyReady`), suppose that the reads
`locate` a recursive simulation of `next` at the root frame of the blocks `keptOf reserved` into
one of `chain reads next` at the root frame `reserved` from every root world in which the table
`table` is cold or warm against source cells holding its stored values. Then the call of
`input.function` at `runtime` refines the body over the stored values `value` of the reads from
every caller world in which `table` is cold or warm, and keeps the blocks that `keptOf` keeps of
`table.OutsideCells`. `CalleeEntryReady.onceColdReadsCallRefines` is its instance at
`onceColdDispatcher input.program` with `ScalarColdRead.located`.
-/
theorem CalleeEntryReady.onceReadsCallRun (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (shape : input.code = ScalarColdRead.chain reads next)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program runtime) next)
    (value : Name → SourceValue) {table : OnceStatics}
    {keptOf : (Block → Prop) → Block → Prop}
    (keptOutside :
      ∀ reserved block, table.OutsideCells input.program.input reserved block →
        keptOf reserved block)
    (locate :
      ∀ {cells : Name → Option SourceValue} {reserved : Block → Prop}
        {rootAllocation : BlockAllocation} {rootMemory : Memory.State} {returnType : Expr}
        {lowered : ToClight.LoweredFunction}
        {functionContinuation executionContinuation :
          ClightSemantics.Continuation (clightModel input.program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime)}
        {sourceJoins : JoinEnv}
        {sourceResult :
          ExecResult (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells
              (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
              [input.declaration]))}
        {resultRelation :
          ExecResult (CertiLean.Runtime.model
              ((Source.Model.prims.withWarmCells
                (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
                [input.declaration])) →
            ClightSemantics.State (clightModel input.program runtime) → Prop}
        {clightTail : List Clight.Statement} {root : Option LexicalRoot},
        lowered.function = input.function →
        (∀ name filledValue, cells name = some filledValue → filledValue = table.value name) →
        table.ColdOrWarm input.program.input cells reserved rootAllocation rootMemory →
        LocatedRecursiveWith (some ⟨keptOf reserved, rootMemory, returnType⟩) none
          input.program runtime
          ((Source.Model.prims.withWarmCells
            (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
            [input.declaration])
          dispatcherIds input.directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
          root →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
          input.program runtime
          ((Source.Model.prims.withWarmCells
            (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
            [input.declaration])
          dispatcherIds input.directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation sourceJoins sourceResult resultRelation
          (ScalarColdRead.chain reads next) clightTail root) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells
              (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
              [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells
              (OnceStatics.mk (reads.map ScalarColdRead.entry) value).stored).closeCalls
              [input.declaration]))
          .empty entryState input.code (.returned result bodyState) →
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
        (cells : Name → Option CertiLean.Runtime.Value) (argumentValues : List Value)
        (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
        (continuation : ClightSemantics.Continuation (clightModel input.program runtime))
        (temporary : Clight.Ident),
        AllocationStateRelation dispatcherIds reserved allocation state memory →
        (∀ block, reserved block → memory.validBlock block) →
        table.ColdOrWarm input.program.input cells reserved allocation memory →
        (∀ name filledValue, cells name = some filledValue → filledValue = table.value name) →
        allocation.ArgumentsRelation arguments argumentValues →
        ArgumentsCasted input.program runtime memory
          (input.function.parameters.map Prod.snd) argumentValues →
        ∃ resultValue finalMemory finalAllocation traces,
          ClightSemantics.Steps (clightModel input.program runtime)
            (Clight1FunctionEntry input.program runtime)
            (.calling (.internal input.function) argumentValues
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary resultValue) finalMemory) ∧
          allocation.Extends finalAllocation ∧
          memory.PreservesReservedBlocks (table.OutsideCells input.program.input reserved)
            finalMemory ∧
          AllocationStateRelation dispatcherIds reserved finalAllocation
            (Source.Model.leave state bodyState) finalMemory ∧
          finalAllocation.ValueRelation result resultValue ∧
          GeneratedValueType result input.declaration.type := by
  have warmReady := CalleeBodyReadyWith.withWarmCells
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
      ReturnTypeReadiness.CodeReady input.directContext input.declaration.type
        (ScalarColdRead.chain reads next) := by
    have returns := (ready.callee body input.program runtime).returnTypesReady
    change ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code
      at returns
    rw [shape] at returns
    exact returns
  have refined := ready.callsRefine_warmLinks linked runtime
    dispatcherIds (cells := reads.map ScalarColdRead.entry) value
    (by rw [List.all_map]; exact unlinked)
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory cells argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid coldOrWarm filled related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
      finalRelation, resultRelated, resultTyped⟩ :=
    (ready.callee body input.program runtime).callRun_kept
      (kept := keptOf reserved)
      (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
      (fun _ _ rootAllocation extension => by
        change LocatedRecursiveWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
        rw [shape]
        exact LocatedRecursiveWith.intro
          fun premises located sourceTyped _ rootExtension preserved sourceExecution =>
          (locate rfl filled
            (coldOrWarm.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
            (CalleeBodyReady.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call) refined
              (fun _ _ => CallsRefineWith.entries_of_unmapped
                (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined) warmReady
              (ScalarColdRead.codeReady_chain returns))).elim
            premises located sourceTyped trivial rootExtension preserved sourceExecution)
      bound
      (SourceStateTyped.of_bindParams
        (ready.callee body input.program runtime).parameterTypes
        typed (SourceStateTyped.enter _ state) bound)
      trivial execution relation reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound)
        (ready.callee body input.program runtime).parameters_length
        casted)
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension,
    kept.mono fun _ outsideCells => keptOutside reserved _ outsideCells,
    finalRelation, resultRelated, resultTyped⟩

/--
**The body of a declaration that starts with scalar once reads of distinct cells refines under
its closed calls from cold or warm cells (claim level 1 under the premises
`OnceStatics.ColdOrWarm` of the caller world and `OnceInitRefines` of each initializer).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name over
an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), a body `input.code = chain reads next` that starts with the scalar once reads
`reads` (`ScalarColdRead`: each `let` passes the kernel's check `onceReadCheck`, and the lowered
file defines its once read and its initializer), pairwise of distinct cells
(`ScalarColdRead.Apart`), none of whose names is a name of `links` (`unlinked`), and a continuation
`next` certified over the generated callee `ready.callee body` of the declaration for the top-half
primitives with the partial applications at the arities of the declaration and the function map of
the lookup of `links` (`CalleeBodyReady`), at the runtime with the cold paths
`onceColdDispatcher input.program`, then for all source values `value` whose value at the name of
each read has the IR type of its `let` (`GeneratedValueType`) and whose initializer returns a word
related to it (`OnceInitRefines`, a premise, which `OnceInitRefines.of_computes` gives from a
`Computes` run of the initializer), the Clight function `input.function` refines the
body over the table of the slots and cells of the reads whose stored values are `value` from every
cold or warm caller world (`OnceColdCallRefines`). The reads are `ScalarColdRead.located` at the
root frame of the caller's world, and the call is `GeneratedCallee.callRun_kept` at the blocks
`ScalarColdRead.keptBlocks`, which contain `OnceStatics.OutsideCells` of the table. The closed calls
refine over the lookup of `links` (`CalleeEntryReady.callsRefine_warmLinks`). A once read after the
head of the body, a second read of one cell, and `lean_obj_once` from a cold cell have no claim
here: the root frame of the simulation of the continuation is fixed, so a cell written by a cold
read leaves it.
-/
theorem CalleeEntryReady.onceColdReadsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise ScalarColdRead.Apart)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initRefines :
      ∀ read ∈ reads, OnceInitRefines input.program read.initFunction (value read.name)) :
    OnceColdCallRefines input.program ⟨reads.map ScalarColdRead.entry, value⟩ input.function
      input.declaration input.code :=
  ready.onceReadsCallRun body links linked shape unlinked bodyReady value
    (runtime := onceColdDispatcher input.program)
    (table := ⟨reads.map ScalarColdRead.entry, value⟩) (keptOf := ScalarColdRead.keptBlocks reads)
    (fun _ _ outsideCells => ScalarColdRead.keptBlocks_of_outsideCells outsideCells)
    fun loweredFunction filled coldOrWarm nextRecursive =>
      ScalarColdRead.located (statics := ⟨reads.map ScalarColdRead.entry, value⟩)
        loweredFunction filled reads _
        (fun _ member => List.mem_map_of_mem member) valueTyped initRefines apart coldOrWarm
        nextRecursive

/--
**The body of a declaration that reads a scalar once cell refines under its closed calls from a
cold or warm cell (claim level 1 under the premises `OnceStatics.ColdOrWarm` of the caller world
and `OnceInitRefines` of the initializer).** The one-read instance of
`CalleeEntryReady.onceColdReadsCallRefines`.

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a body
`input.code = let x := c; next` whose `let` passes the kernel's check `onceReadCheck` of the read
of `c` through the scalar once read of `kind` (`lean_uint8_once` to `lean_usize_once`,
`lean_float32_once`, `lean_float_once`) with the identifiers `slot`, `cell` and `init`, an IR type
of `c` that emits as the slot type `kind.surfaceType` and lowers at the LP64 context to
`valueType`, a lowered file that defines the once read as its Clight1 body at `valueType`
(`onceDefined`, found by `List.lookup`), and a continuation `next` certified over the generated
callee `ready.callee body` of the declaration (`CalleeBodyReady`) at the runtime with the cold
paths `onceColdDispatcher input.program`, then for every source value `value` of the IR type of
`c` (`GeneratedValueType`) and every internal function `initFunction` that the lowered file
defines at `init` (`initDefined`) whose calls return a word related to `value`
(`OnceInitRefines`, a premise), the Clight function `input.function` refines the body
over the one-entry table of `c` whose stored value is `value` from every cold or warm caller world
(`OnceColdCallRefines`), with no link.
-/
theorem CalleeEntryReady.onceColdCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {declaration : LetDecl .impure} {next : Code .impure}
    {name : Name} {kind : OnceHeaderClight.ScalarOnceKind} {valueType : Clight.CType}
    {slot cell init : Clight.Ident}
    (shape : input.code = .let declaration next)
    (checked :
      input.onceReadCheck declaration name kind.onceName kind.onceColdName slot cell init = true)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok kind.surfaceType)
    (slotLowering : ToClight.ofType LP64ClightContext.context kind.surfaceType = .ok valueType)
    (onceDefined :
      input.evaluation.lowered.definitions.lookup
          (lp64OnceIds kind.onceName kind.onceColdName).once =
        some (.function (.internal
          (OnceHeaderClight.clight1TypedFunction (lp64OnceIds kind.onceName kind.onceColdName)
            valueType))))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : SourceValue) (valueTyped : GeneratedValueType value declaration.type)
    (initFunction : Clight.Function)
    (initDefined :
      input.evaluation.lowered.definitions.lookup init = some (.function (.internal initFunction)))
    (initRefines : OnceInitRefines input.program initFunction value) :
    OnceColdCallRefines input.program (OnceStatics.mk [(name, slot, cell)] fun _ => value)
      input.function input.declaration input.code :=
  ready.onceColdReadsCallRefines body [] (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    (reads := [⟨declaration, name, kind, valueType, slot, cell, init, initFunction, checked,
      surfaceEmission, slotLowering, onceDefined, initDefined⟩])
    shape (.cons (fun _ member => nomatch member) .nil) rfl bodyReady (fun _ => value)
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; exact valueTyped)
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; exact initRefines)

/--
The once target of the body validator (`OnceTarget`) of `input` for the closed term `name` of the
IR type `.const typeName []`: its once read `once` with the cold path `onceCold` (identifiers
`lp64OnceIds once onceCold`), the Surface C type `surface` and the slot type `valueType` of the IR
type, and the identifiers `slot`, `cell` and `init` of its global, once cell and initializer. The
facts of the program come from the lowered file: it defines `once` as its Clight1 body at
`valueType` (`onceDefined`) and defines `init` (`initFound`), both found by `List.lookup`
(`Closing.Input.mem_program`); the parameters are pairwise distinct and the state of the cell
is at offset zero (`lp64OnceIds_separated`, `lp64OnceIds_stateOffset`).
-/
def onceTarget (input : Input) (name typeName : Name) (once onceCold : String)
    (surface : Surface.CType) (valueType : Clight.CType) (slot cell init : Clight.Ident)
    (surfaceEmission : Direct.ofImpureType (.const typeName []) = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName (.const typeName []) = some once)
    (onceDefined :
      input.evaluation.lowered.definitions.lookup (lp64OnceIds once onceCold).once =
        some (.function (.internal
          (OnceHeaderClight.clight1TypedFunction (lp64OnceIds once onceCold) valueType))))
    (initFound : (input.evaluation.lowered.definitions.lookup init).isSome = true) :
    OnceTarget input.program where
  name := name
  typeName := typeName
  once := once
  ids := lp64OnceIds once onceCold
  surface := surface
  valueType := valueType
  slot := slot
  cell := cell
  init := init
  surfaceEmission := surfaceEmission
  slotLowering := slotLowering
  readName := readName
  onceResolution := rfl
  cellIdentifiers := rfl
  onceMember := input.lowered_function_mem onceDefined
  separated := lp64OnceIds_separated once onceCold
  stateOffset := lp64OnceIds_stateOffset once onceCold input.inlineClosure
  initDefined := by
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp initFound
    exact List.mem_map_of_mem (f := Prod.fst)
      (input.mem_program (mem_of_lookup found))

/-- The kernel's check of a table `cells` of once cells of `input`: no name of an entry is the
declaration of `input`, and the emitter context of `input` calls none of them as a standard
extern. -/
def onceCellsCheck (input : Input) (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Bool :=
  cells.all fun entry =>
    decide (entry.1 ≠ input.declaration.name) &&
      (match Direct.requireFunction input.directContext entry.1 with
        | .ok info =>
            (match info.callMode with
              | .standardExtern _ => false
              | _ => true)
        | .error _ => true)

/-- `onceCellsCheck` is sound: the premises `notOwn` and `externs` of
`CalleeEntryReady.onceCellsCallRefines`. -/
theorem of_onceCellsCheck {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.onceCellsCheck cells = true) :
    (∀ entry ∈ cells, entry.1 ≠ input.declaration.name) ∧
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName := by
  rw [onceCellsCheck, List.all_eq_true] at checked
  refine ⟨fun entry member => ?_, fun entry member info cName required mode => ?_⟩
  · have entryChecked := checked entry member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at entryChecked
    exact entryChecked.1
  · have entryChecked := checked entry member
    simp [required, mode] at entryChecked

end Closing.Input

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/--
The profile `BodyProfile.dispatcher program globals` at the runtime with the cold paths of the
once reads, `EndToEnd.onceColdDispatcher program`: the same facts, with each layer of the runtime
lifted from `EndToEnd.dispatcher program` to its extension
(`DataRuntimeIncludes.lift` of `EndToEnd.dataRuntimeIncludes_dispatcher`, and the closure layer by
`EndToEnd.closureRuntimeIncludes_dispatcher`). The once route of certify validates the body after
a once read under it for the claim `OnceColdCallRefines`, on the witness of the warm claim.
-/
noncomputable def BodyProfile.onceCold (program : CheckedProgram) (globals : GlobalInfo) :
    BodyProfile program (EndToEnd.onceColdDispatcher program) EndToEnd.dispatcherIds
      EndToEnd.Config.lp64Facts.header (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.withLP64Header
    { literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
      boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
      littleEndian := some ⟨rfl⟩
      scalarBoxingLayer :=
        some ⟨((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).scalarBoxing⟩
      constructorLayer :=
        some ⟨((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).constructor⟩
      setterLayer := some ⟨((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).scalarSet⟩
      externCalls := some ⟨fun _ _ _ _ _ call => call⟩
      decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
      counts :=
        some ⟨⟨((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).refCount,
          EndToEnd.lp64OwnershipHeader⟩⟩
      closure :=
        some ⟨⟨(EndToEnd.closureRuntimeIncludes_dispatcher program).lift _,
          Clight1.RuntimeHeader.partialApplicationCertificate_of_build _ _ _
            EndToEnd.Config.lp64Facts.header_eq⟩⟩
      partialApplications :=
        some ⟨globals.functionArity, ⟨fun _ _ arity => fun application =>
          CertiLean.Runtime.PartialApplication.of_closurePartialApply arity application⟩⟩ }

end CertiLean.CompCert.V318.Concrete.Runtime
