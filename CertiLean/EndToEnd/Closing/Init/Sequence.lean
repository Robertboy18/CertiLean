/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Init.Assign
public import CertiLean.Simulation.Init.Sequence

/-!
# The direct initializations of a list of statics, run

The module initializer initializes each static without parameters that is not itself an
initialization function, has no `[init]` (or `[builtin_init]`) initializer and is neither a closed
term nor a simple ground declaration by the call of its generated initializer, with the statement
`name = initializer();` (`InitializationClight.directInitialize`).
`InitializerRun.directInitializations` runs these statements for a list of statics (`DirectStatic`),
one after another in the frame of the module initializer, for every program: from the Clight
refinements of the source calls of their initializers in sequence (`InitializerCallsRun`), it
extends the sequence of initializer runs with every static of the list and gives the runs of their
statements in every continuation (`InitializationClight.DirectInitializationsRun`), which
`InitializationClight.DirectInitializationsRun.statementPrefix` makes one statement prefix.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

open OnceColdRuntimeLayer (InitSilent)

/-- A static without parameters that the module initializer initializes with the statement
`name = initializer();`: its Lean name `name`, the C names `cName` of its global and `initializer`
of its initializer, its Surface-C type `surface`, the Clight identifiers `identifier` of its global
and `initIdentifier` of its initializer, the block `block` of its global, the Clight function
`initFunction` of its initializer, its Lean type `type` and its Clight type `valueType`. -/
structure DirectStatic where
  name : Name
  cName : String
  initializer : String
  surface : Surface.CType
  identifier : Clight.Ident
  initIdentifier : Clight.Ident
  block : Block
  initFunction : Clight.Function
  type : Lean.Expr
  valueType : Clight.CType

/-- The program facts of a static `static` that `InitializerRun.cons_of_directInitializeRun` and
`InitializationClight.DirectInitializationsRun.cons` take and that no run changes, for the Clight
context `clightContext` and the locals `locals` of the frame of the module initializer: the
Surface-C type is not `void`, the context resolves both C names and translates the type to
`valueType`; the call of `initIdentifier` resolves to `initFunction` for all temporaries and
memories; the initializer is silent and has no parameters; the value of `name` has the type `type`,
which emits as `surface` and lowers to `valueType`; the global `identifier` is the reserved block
`block` and no local shadows it; and the value of `name` has the type of every signature of `name`
in `contexts`. -/
structure DirectStatic.Ready (program : CheckedProgram) (runtime : Runtime.Interface)
    (contexts : List EmitC.Direct.Context) (value : Name → SourceValue)
    (reserved : Block → Prop) (clightContext : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (static : DirectStatic) : Prop where
  nonvoid : static.surface ≠ .void
  nameIdentifier : clightContext.identifier static.cName = some static.identifier
  initializerIdentifier : clightContext.identifier static.initializer = some static.initIdentifier
  typeTranslation : ToClight.ofType clightContext static.surface = .ok static.valueType
  target : ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (memory : Memory.State),
    ∃ target : GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel program runtime)
        locals temps memory static.initIdentifier [] static.valueType
        Clight.defaultCallingConvention,
      target.calledFunction = .internal static.initFunction
  initSilent : InitSilent program runtime static.initFunction
  parameters : static.initFunction.parameters = []
  valueTyped : GeneratedValueType (value static.name) static.type
  surfaceEmission : Direct.ofImpureType static.type = .ok static.surface
  slotLowering : ToClight.ofType LP64ClightContext.context static.surface = .ok static.valueType
  symbol : (Global.ofProgram program.input).findSymbol static.identifier = some static.block
  notLocal : locals static.identifier = none
  reservedBlock : reserved static.block
  typed : ∀ context ∈ contexts, ∀ info,
    EmitC.Direct.requireFunction context static.name = .ok info →
      GeneratedValueType (value static.name) info.signature.type

/-- The initializers of `statics` refine, in order, source calls that return the values `value` of
their statics: the first from the source state `state`, each next one from the state that the one
before it returned in, the last returning in `final` (`ClightCallRun`). -/
inductive InitializerCallsRun (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (value : Name → SourceValue) :
    List DirectStatic → CertiLean.Runtime.State → CertiLean.Runtime.State → Prop
  /-- No initializer. -/
  | nil (state : CertiLean.Runtime.State) :
      InitializerCallsRun program runtime projectionIds value [] state state
  /-- The initializer of `static` from `state` to `middle`, then those of `statics`. -/
  | cons {static : DirectStatic} {statics : List DirectStatic}
      {state middle final : CertiLean.Runtime.State}
      {resultTyped : CertiLean.Runtime.Value → Prop}
      (refines :
        ClightCallRun program runtime projectionIds static.initFunction resultTyped [] state
          middle (value static.name))
      (rest : InitializerCallsRun program runtime projectionIds value statics middle final) :
      InitializerCallsRun program runtime projectionIds value (static :: statics) state final

namespace InitializerRun

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {contexts : List EmitC.Direct.Context} {value : Name → SourceValue} {reserved : Block → Prop}

/--
The statements `name = initializer();` of the statics `statics`, run one after another in the
frame of `caller` with the locals `locals`, for every program: when the table of `entries` was
initialized up to the world `earlierAllocation` and the memory `earlierMemory`, related to the
source state `state` with every reserved block valid, each static of `statics` has the program
facts of `DirectStatic.Ready` and a writable slot in `earlierMemory`, the blocks of the statics are
pairwise distinct and apart from the globals of `entries`, the Clight context gives a fresh
temporary at every index, and the initializers of `statics` refine source calls from `state` to
`finalState` (`InitializerCallsRun`), then the sequence of initializer runs goes on to the table
with the statics of `statics` in front, last first, in a world related to `finalState` with every
reserved block still valid, and the statements of `statics` run
(`InitializationClight.DirectInitializationsRun`) from the lowering state `loweringState`, the
temporaries `temps` and `earlierMemory` to the memory of that sequence, in every continuation.
-/
theorem directInitializations {projectionIds : ProjectionHeaderClight.Identifiers}
    {clightContext : ToClight.Context} {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {statics : List DirectStatic} {state finalState : CertiLean.Runtime.State}
    {entries : List (Name × Clight.Ident)}
    {allocation earlierAllocation : BlockAllocation} {memory earlierMemory : Memory.State}
    (calls : InitializerCallsRun program runtime projectionIds value statics state finalState)
    (ready : ∀ static ∈ statics,
      static.Ready program runtime contexts value reserved clightContext locals)
    (blocksApart : (statics.map DirectStatic.block).Nodup)
    (apart : ∀ static ∈ statics, ∀ entry ∈ entries,
      (Global.ofProgram program.input).findSymbol entry.2 ≠ some static.block)
    (fresh : ∀ index, ∃ temporary, clightContext.freshIdentifier index = some temporary)
    (earlier :
      InitializerRun program runtime contexts value reserved entries allocation memory
        earlierAllocation earlierMemory)
    (relation :
      AllocationStateRelation projectionIds reserved earlierAllocation state earlierMemory)
    (reservedValid : ∀ block, reserved block → earlierMemory.validBlock block)
    (writable : ∀ static ∈ statics,
      earlierMemory.validAccess (OnceStatics.slotChunk (value static.name)) static.block 0
        .writable = true)
    (loweringState : ToClight.State)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    ∃ final finalMemory finalLowering finalTemps,
      InitializerRun program runtime contexts value reserved
        ((statics.map fun static => (static.name, static.identifier)).reverse ++ entries)
        allocation memory final finalMemory ∧
      AllocationStateRelation projectionIds reserved final finalState finalMemory ∧
      (∀ block, reserved block → finalMemory.validBlock block) ∧
      ∀ continuation, InitializationClight.DirectInitializationsRun clightContext
        (Clight1FunctionEntry program runtime) caller continuation locals
        (statics.map fun static => (static.cName, static.surface, static.initializer))
        loweringState temps earlierMemory finalLowering finalTemps finalMemory := by
  induction calls generalizing entries earlierAllocation earlierMemory loweringState temps with
  | nil state =>
      exact ⟨earlierAllocation, earlierMemory, loweringState, temps, by simpa using earlier,
        relation, reservedValid, fun _ => .nil _ _ _⟩
  | @cons static statics state middle final resultTyped refines _ restRun =>
      have staticReady := ready static (.head _)
      have restReady : ∀ other ∈ statics,
          other.Ready program runtime contexts value reserved clightContext locals :=
        fun other member => ready other (.tail _ member)
      rw [List.map_cons, List.nodup_cons] at blocksApart
      obtain ⟨notMember, restApart⟩ := blocksApart
      obtain ⟨target, called⟩ := staticReady.target temps earlierMemory
      obtain ⟨temporary, freshTemporary⟩ := fresh loweringState.nextFresh
      obtain ⟨middleAllocation, initialized, stored, word, initTraces, extended, middleRelation,
          middleValid, keeps, -, initSteps, lvalue, cast, assign⟩ :=
        cons_of_directInitializeRun (temporary := temporary) (caller := caller) earlier target
          called refines staticReady.initSilent staticReady.parameters staticReady.valueTyped
          staticReady.surfaceEmission staticReady.slotLowering staticReady.symbol
          staticReady.notLocal staticReady.reservedBlock (apart static (.head _))
          staticReady.typed relation reservedValid (writable static (.head _))
      obtain ⟨final', finalMemory, finalLowering, finalTemps, finalRun, finalRelation, finalValid,
          rest⟩ :=
        restRun (entries := (static.name, static.identifier) :: entries)
          (earlierAllocation := middleAllocation) (earlierMemory := stored)
          (loweringState :=
            InitializationClight.afterDirectInitialize loweringState temporary static.valueType)
          (temps := temps.set temporary word) (ready := restReady) (blocksApart := restApart)
          (apart := fun other member entry entryMember => by
            cases entryMember with
            | head =>
                intro equal
                have same : static.block = other.block :=
                  Option.some.inj (staticReady.symbol.symm.trans equal)
                exact notMember (by rw [same]; exact List.mem_map.mpr ⟨other, member, rfl⟩)
            | tail _ entryMember => exact apart other (.tail _ member) entry entryMember)
          (earlier := extended) (relation := middleRelation) (reservedValid := middleValid)
          (writable := fun other member => by
            rw [keeps other.block (restReady other member).reservedBlock]
            exact writable other (.tail _ member))
      refine ⟨final', finalMemory, finalLowering, finalTemps, ?_, finalRelation, finalValid,
        fun continuation => .cons staticReady.nonvoid staticReady.nameIdentifier
          staticReady.initializerIdentifier staticReady.typeTranslation freshTemporary target
          initSteps lvalue cast assign (rest continuation)⟩
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using finalRun

end InitializerRun

end CertiLean.CompCert.V318.Concrete.Runtime
