/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.InitPlaced
import CertiLean.Simulation.Init.DirectInitialize
import CertiLean.CompCert.V318.Semantics.Unrebase

/-!
# A direct initialization of a static, run

The module initializer stores the result of the initializer of a static without parameters into
its global with the statement `name = initializer();` (`InitializationClight.directInitialize`,
lowered to `InitializationClight.directInitializeClight`). This file composes the run of that
statement with the sequence of initializer runs of `InitPlaced.lean`, for every program:

* `OnceColdRuntimeLayer.InitSilent.callReturn`: a silent function (`InitSilent`) whose call returns
  a value to a caller frame over `stop` returns the same value in the same memory, with the same
  empty traces, to every caller frame and continuation.
* `InitializerRun.cons_of_directInitializeRun`: one more static, from the Clight refinement of the
  source call of its initializer (`ClightCallRun`): the sequence of initializer runs extended with
  that static, and the call of the initializer, the l-value of its global, the cast and the
  assignment that the statement `name = initializer();` runs.
* `InitializerRun.cons_of_directInitialize`: the statement of one more static, run in the caller
  frame of the module initializer from the Clight refinement of the source call of its
  initializer (`ClightCallRun`), steps silently to the rest of the module initializer and extends
  the sequence of initializer runs with that static.
* `StaticCallRefinesAt.initialized`: after such a sequence, the call claim at the placement of the
  statics (`StaticCallRefinesAt`) holds for every caller world that extends the world and keeps
  the reserved blocks of the memory of the sequence, with no placement premise
  (`InitializedCallRefines`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

namespace OnceColdRuntimeLayer

/-- A call of the function `function`, without arguments, from a caller frame over `stop` that
returns `value` into the caller's result temporary in the memory `initialized` returns the same
value in the same memory from every caller frame, to every continuation of that frame. When
`function` is silent (`InitSilent`), the traces of these runs are empty. -/
theorem InitSilent.callReturn {program : CheckedProgram} {runtime : Runtime.Interface}
    {function : Clight.Function} (silent : InitSilent program runtime function)
    {caller : Clight.Function} {temporary : Clight.Ident}
    {callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory initialized : Memory.State} {traces : List runtime.Trace} {value : Value}
    (steps :
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) []
          (.call (some temporary) caller callerLocals callerTemps .stop) memory)
        traces
        (.executing caller .skip .stop callerLocals (callerTemps.set temporary value)
          initialized)) :
    ∃ silentTraces : List runtime.Trace, (∀ trace ∈ silentTraces, trace = runtime.emptyTrace) ∧
      ∀ (frame : Clight.Function) (result : Clight.Ident)
        (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) [] (.call (some result) frame locals temps continuation)
            memory)
          silentTraces
          (.executing frame .skip continuation locals (temps.set result value) initialized) := by
  obtain ⟨before, returned⟩ := ClightSemantics.Steps.returning_of_callReturn steps
  exact ⟨before ++ [(clightModel program runtime).emptyTrace],
    silent caller temporary callerLocals callerTemps memory _ _
      (returned.callReturn (some temporary) caller callerLocals callerTemps .stop),
    fun frame result locals temps continuation =>
      returned.callReturn (some result) frame locals temps continuation⟩

end OnceColdRuntimeLayer

open OnceColdRuntimeLayer (InitRun InitSilent)

namespace InitializerRun

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {contexts : List EmitC.Direct.Context} {value : Name → SourceValue} {reserved : Block → Prop}

/--
One more static, from the run of its initializer, with the hypotheses of
`cons_of_directInitialize` other than the continuation and the statement after the
initialization: the sequence of initializer runs goes on to the table with
`(name, identifier)` in front, in a memory `stored` and a world related to `finalState` with every
reserved block still valid and with the permissions of every reserved block of
`earlierMemory`, and the statement `name = initializer();` runs from these pieces
(`InitializationClight.directInitializeClight_steps`): the call of the initializer resolved by
`target` returns `word` into `temporary`, in the memory `initialized` and with the empty traces
`initTraces`, to every continuation of the frame of `caller`; the global `identifier` is the
l-value `block` at offset zero; the cast of `word` to `valueType` is `word`; and its assignment
to `block` in `initialized` gives `stored`.
-/
theorem cons_of_directInitializeRun {projectionIds : ProjectionHeaderClight.Identifiers}
    {entries : List (Name × Clight.Ident)} {name : Name}
    {identifier initIdentifier temporary : Clight.Ident}
    {block : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {type : Lean.Expr}
    {surface : Surface.CType} {valueType : Clight.CType}
    {allocation earlierAllocation : BlockAllocation} {memory earlierMemory : Memory.State}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (earlier :
      InitializerRun program runtime contexts value reserved entries allocation memory
        earlierAllocation earlierMemory)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel program runtime) locals temps
        earlierMemory initIdentifier [] valueType Clight.defaultCallingConvention)
    (called : target.calledFunction = .internal initFunction)
    (initRefines :
      ClightCallRun program runtime projectionIds initFunction resultTyped [] state finalState
        (value name))
    (initSilent : InitSilent program runtime initFunction)
    (parameters : initFunction.parameters = [])
    (valueTyped : GeneratedValueType (value name) type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (notLocal : locals identifier = none)
    (reservedBlock : reserved block)
    (apart : ∀ entry ∈ entries, (Global.ofProgram program.input).findSymbol entry.2 ≠ some block)
    (typed : ∀ context ∈ contexts, ∀ info,
      EmitC.Direct.requireFunction context name = .ok info →
        GeneratedValueType (value name) info.signature.type)
    (relation :
      AllocationStateRelation projectionIds reserved earlierAllocation state earlierMemory)
    (reservedValid : ∀ block, reserved block → earlierMemory.validBlock block)
    (writable :
      earlierMemory.validAccess (OnceStatics.slotChunk (value name)) block 0 .writable = true) :
    ∃ final initialized stored word initTraces,
      InitializerRun program runtime contexts value reserved ((name, identifier) :: entries)
        allocation memory final stored ∧
      AllocationStateRelation projectionIds reserved final finalState stored ∧
      (∀ block, reserved block → stored.validBlock block) ∧
      (∀ block, reserved block → ∀ chunk offset permission,
        stored.validAccess chunk block offset permission =
          earlierMemory.validAccess chunk block offset permission) ∧
      (∀ trace ∈ initTraces, trace = runtime.emptyTrace) ∧
      (∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling target.calledFunction []
            (.call (some temporary) caller locals temps continuation) earlierMemory)
          initTraces
          (.executing caller .skip continuation locals (temps.set temporary word) initialized)) ∧
      ClightSemantics.EvalLValue (clightModel program runtime) locals (temps.set temporary word)
        initialized (.variable identifier valueType) block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield ∧
      (clightModel program runtime).cast word valueType valueType initialized = some word ∧
      (clightModel program runtime).assign valueType initialized block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield word
        stored := by
  obtain ⟨word, initialized, final, stopTraces, stopSteps, extension, frame, finalRelation,
      related, -⟩ :=
    initRefines reserved earlierAllocation earlierMemory [] caller locals temps .stop temporary
      relation reservedValid .nil (by rw [parameters]; exact .nil)
  obtain ⟨initTraces, initEmpty, initSteps⟩ := initSilent.callReturn stopSteps
  have initFound : (clightModel program runtime).findFunction target.functionValue =
      some (.internal initFunction) := called ▸ target.findFunction
  have run : InitRun program runtime target.functionValue earlierMemory initialized word :=
    ⟨initFunction, caller, temporary, locals, temps, .stop, initTraces, initFound,
      initSteps caller temporary locals temps .stop, initEmpty⟩
  have writable' :
      initialized.validAccess (OnceStatics.slotChunk (value name)) block 0 .writable = true :=
    ((frame.agrees block reservedBlock).validAccess _ 0 .writable).symm.trans writable
  obtain ⟨stored, store⟩ := initialized.store_exists_of_validAccess _ block 0 word writable'
  have load : stored.load (OnceStatics.slotChunk (value name)) block 0 = some word := by
    rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical
        (valueTyped.accessMode_slotChunk surfaceEmission slotLowering)
        (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)]
    rfl
  have assign :
      Memory.assign program.composites valueType initialized block Offset.zero .full word
        stored := by
    unfold Memory.assign
    simp only [Memory.assignLocation, valueTyped.accessMode_slotChunk surfaceEmission slotLowering]
    exact (Memory.State.storePointer_eq _ _ _ _ _).trans store
  have cast : (clightModel program runtime).cast word valueType valueType initialized =
      some word :=
    Scalar.cast_canonical _
      (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)
  refine ⟨final, initialized, stored, word, initTraces,
    .cons earlier symbol reservedBlock apart typed run frame extension related store load,
    finalRelation.storeReserved reservedBlock store, fun other member => ?_,
    fun other member chunk offset permission =>
      (Memory.State.validAccess_store store chunk other offset permission).trans
        ((frame.agrees other member).validAccess chunk offset permission).symm,
    initEmpty,
    fun continuation => called ▸ initSteps caller temporary locals temps continuation,
    .global notLocal symbol, cast, assign⟩
  unfold Memory.State.validBlock
  rw [Memory.State.nextBlock_store store]
  exact frame.validBlock (reservedValid other member)

/--
One more static, initialized by its statement in the module initializer: when the table of
`entries` was initialized up to the world `earlierAllocation` and the memory `earlierMemory`,
related to the source state `state` with every reserved block valid, and the initializer
`initFunction` of `name`, without parameters, is the function that the call of `initIdentifier`
resolves to (`target`) and refines a source call from `state` that returned `value name` in
`finalState` (`ClightCallRun`) without emitting events (`InitSilent`), then the statement
`directInitializeClight identifier initIdentifier temporary valueType` (the lowering of
`name = initializer();`), followed by `suffix` in the frame of `caller` with the continuation
`continuation`, steps with empty traces to `suffix`, with the returned word in `temporary`, in a
memory `stored` where the sequence of initializer runs goes on to the table with
`(name, identifier)` in front, in a world related to `finalState` with every reserved block still
valid. The global of `identifier` is not shadowed by a local of the frame and is the reserved,
writable block `block`, apart from the globals of the earlier entries. The value is that of
`type`, which emits as `surface` and lowers to `valueType`.
-/
theorem cons_of_directInitialize {projectionIds : ProjectionHeaderClight.Identifiers}
    {entries : List (Name × Clight.Ident)} {name : Name}
    {identifier initIdentifier temporary : Clight.Ident}
    {block : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {state finalState : CertiLean.Runtime.State} {type : Lean.Expr}
    {surface : Surface.CType} {valueType : Clight.CType}
    {allocation earlierAllocation : BlockAllocation} {memory earlierMemory : Memory.State}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (earlier :
      InitializerRun program runtime contexts value reserved entries allocation memory
        earlierAllocation earlierMemory)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel program runtime) locals temps
        earlierMemory initIdentifier [] valueType Clight.defaultCallingConvention)
    (called : target.calledFunction = .internal initFunction)
    (initRefines :
      ClightCallRun program runtime projectionIds initFunction resultTyped [] state finalState
        (value name))
    (initSilent : InitSilent program runtime initFunction)
    (parameters : initFunction.parameters = [])
    (valueTyped : GeneratedValueType (value name) type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (notLocal : locals identifier = none)
    (reservedBlock : reserved block)
    (apart : ∀ entry ∈ entries, (Global.ofProgram program.input).findSymbol entry.2 ≠ some block)
    (typed : ∀ context ∈ contexts, ∀ info,
      EmitC.Direct.requireFunction context name = .ok info →
        GeneratedValueType (value name) info.signature.type)
    (relation :
      AllocationStateRelation projectionIds reserved earlierAllocation state earlierMemory)
    (reservedValid : ∀ block, reserved block → earlierMemory.validBlock block)
    (writable :
      earlierMemory.validAccess (OnceStatics.slotChunk (value name)) block 0 .writable = true)
    (suffix : Clight.Statement) :
    ∃ final stored word traces,
      InitializerRun program runtime contexts value reserved ((name, identifier) :: entries)
        allocation memory final stored ∧
      AllocationStateRelation projectionIds reserved final finalState stored ∧
      (∀ block, reserved block → stored.validBlock block) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller
          (.sequence
            (InitializationClight.directInitializeClight identifier initIdentifier temporary
              valueType)
            suffix)
          continuation locals temps earlierMemory)
        traces
        (.executing caller suffix continuation locals (temps.set temporary word) stored) := by
  obtain ⟨final, initialized, stored, word, initTraces, extended, finalRelation, valid, -,
      initEmpty, initSteps, lvalue, cast, assign⟩ :=
    cons_of_directInitializeRun earlier target called initRefines initSilent parameters valueTyped
      surfaceEmission slotLowering symbol notLocal reservedBlock apart typed relation reservedValid
      writable
  refine ⟨final, stored, word, _, extended, finalRelation, valid, ?_,
    InitializationClight.directInitializeClight_steps target initSteps lvalue cast assign suffix⟩
  intro trace member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with member | member
    · exact List.eq_of_mem_replicate member
    · exact initEmpty trace member
  · exact List.eq_of_mem_replicate member

end InitializerRun

end CertiLean.CompCert.V318.Concrete.Runtime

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

/--
`StaticCallRefinesAt` after the initializers of the statics ran: the Clight function `function`
refines the body `code` of `declaration` with its calls closed over the statics `statics`, with the
conclusion of `StaticCallRefinesAt`, for every caller world whose allocation extends `initialized`
and whose memory keeps the `reserved` blocks of `initializedMemory`
(`Memory.State.PreservesReservedBlocks`), in place of the premise that the caller placed the
statics (`StaticValues.PlacedAt`).
-/
def InitializedCallRefines (program : CheckedProgram) (statics : StaticValues)
    (reserved : Block → Prop) (initialized : BlockAllocation) (initializedMemory : Memory.State)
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
    ∀ (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      initialized.Extends allocation →
      initializedMemory.PreservesReservedBlocks reserved memory →
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (dispatcher program))
          (Clight1FunctionEntry program (dispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- After the initializers of the table `entries` ran (`InitializerRun`, from `allocation` and
`memory` to the world `initialized` and the memory `initializedMemory`), `StaticCallRefinesAt` at
a direct context of the run holds with no placement premise (`InitializedCallRefines`): the table
is placed there (`InitializerRun.placedAt`) and stays placed in every caller world that extends
`initialized` and keeps the reserved blocks of `initializedMemory`
(`StaticValues.PlacedAt.transport`). -/
theorem StaticCallRefinesAt.initialized {program : CheckedProgram} {runtime : Runtime.Interface}
    {contexts : List Direct.Context} {context : Direct.Context}
    {entries : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} {allocation initialized : BlockAllocation}
    {memory initializedMemory : Memory.State} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines :
      StaticCallRefinesAt program context (StaticValues.mk entries value) function declaration
        code)
    (member : context ∈ contexts)
    (run :
      InitializerRun program runtime contexts value reserved entries allocation memory
        initialized initializedMemory) :
    InitializedCallRefines program (StaticValues.mk entries value) reserved initialized
      initializedMemory function declaration code :=
  fun arguments state entryState result bodyState typed bound execution callerAllocation
      callerMemory argumentValues caller callerLocals callerTemps continuation temporary extends_
      preserves relation reservedValid argumentsRelated casted =>
    refines arguments state entryState result bodyState typed bound execution reserved
      callerAllocation callerMemory argumentValues caller callerLocals callerTemps continuation
      temporary relation reservedValid
      ((run.placedAt context member).transport extends_ preserves) argumentsRelated casted

end CertiLean.EndToEnd
