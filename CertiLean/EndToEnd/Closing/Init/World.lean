/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Init.Sequence
public import CertiLean.EndToEnd.Closing.Once.Cold

/-!
# Statics initialized from the initial memory

`StaticCallRefinesAt` takes the premise that the caller placed the statics of its table
(`StaticValues.PlacedAt`). The module initializer places them: it runs the initializer of each
static and stores its result into the global of the static
(`InitializationClight.directInitialize`). This file starts that sequence at the initial memory
of the program, for every program:

* `Global.SymbolBlock`: the blocks of the global symbols of a program, the reserved blocks of the
  claims at its initial memory.
* `InitializerRun.ofInitialMemory`: in the initial memory, related to the initial source state (no
  object) in the world `BlockAllocation.entry` at its frontier, the direct initializations of a
  list of statics whose initializers refine source calls in sequence (`InitializerCallsRun`), and
  whose globals are writable variables of the program at the chunks of their values, run to a world
  in which the table of the statics is initialized (`InitializerRun`).
* `StaticInitializedRefines`: the claim of a body over a table of statics at such a world, which
  holds at every caller world that extends it, with no placement premise.
* `StaticCallRefinesAt.initializedRefines`: `StaticCallRefinesAt` gives it.
* `InitializerCallsRun.of_initRefines`: the initializer calls of statics whose initializers each
  take no parameter and return the value of their static with the source state unchanged
  (`OnceInitRefines`, which `OnceInitRefines.of_computes` proves from a `Computes` run), from every
  source state back to it.
* `DirectStatic.target_of_mem`: the field `target` of `DirectStatic.Ready` for an initializer that
  the program defines, takes no parameter and returns the type of its static.

What stays an input: the Clight runs of the initializers in the program of the caller
(`InitializerCallsRun`), each refining the source call of the body of its static, and the program
facts of each static (`DirectStatic.Ready`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Global

/-- The block `block` is the block of a global symbol of the program `input`. -/
def SymbolBlock (input : Clight.ProgramInput) (block : Block) : Prop :=
  ∃ identifier, (ofProgram input).findSymbol identifier = some block

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/--
**The direct initializations of a list of statics from the initial memory**, for every program
with uniquely named definitions and initial memory `memory`: when each static of `statics` has the
program facts of `DirectStatic.Ready` with the blocks of the global symbols reserved
(`Global.SymbolBlock`), the blocks of the statics are pairwise distinct, the Clight context gives a
fresh temporary at every index, the global of each static is a variable of the program that is
neither read-only nor volatile and whose initializers take the bytes of the chunk of the value of
the static, and the initializers of `statics` refine source calls from the initial source state
with no object to `finalState` (`InitializerCallsRun`), then the initializers of `statics` run from
`memory` in the world `BlockAllocation.entry` at its frontier (`InitializerRun`) to a world related
to `finalState` with every reserved block valid.
-/
theorem InitializerRun.ofInitialMemory {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {contexts : List EmitC.Direct.Context}
    {value : Name → SourceValue} {clightContext : ToClight.Context}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {statics : List DirectStatic} {finalState : CertiLean.Runtime.State} {memory : Memory.State}
    {digits : DigitTable} (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (initialized : Global.initialMemory program.input = some memory)
    (calls :
      InitializerCallsRun program runtime projectionIds value statics
        (GroundStatics.initialSource 0 fun _ => "") finalState)
    (ready : ∀ static ∈ statics,
      static.Ready program runtime contexts value (Global.SymbolBlock program.input) clightContext
        locals)
    (blocksApart : (statics.map DirectStatic.block).Nodup)
    (fresh : ∀ index, ∃ temporary, clightContext.freshIdentifier index = some temporary)
    (defined : ∀ static ∈ statics, ∃ slot : Clight.GlobVar Clight.CType,
      (static.identifier, .variable slot) ∈ program.input.definitions ∧
        Global.initDataListSize slot.initializers =
          Int.ofNat (Memory.chunkSize (OnceStatics.slotChunk (value static.name))) ∧
        slot.readonly = false ∧ slot.volatile = false) :
    ∃ final finalMemory,
      InitializerRun program runtime contexts value (Global.SymbolBlock program.input)
        (statics.map fun static => (static.name, static.identifier)).reverse
        (BlockAllocation.entry memory.nextBlock digits) memory final finalMemory ∧
      AllocationStateRelation projectionIds (Global.SymbolBlock program.input) final finalState
        finalMemory ∧
      ∀ block, Global.SymbolBlock program.input block → finalMemory.validBlock block := by
  obtain ⟨final, finalMemory, -, -, run, relation, valid, -⟩ :=
    InitializerRun.directInitializations (entries := [])
      (caller := ⟨.void, {}, [], [], [], .skip⟩) calls ready blocksApart
      (fun _ _ _ member => nomatch member) fresh
      (.nil (BlockAllocation.entry memory.nextBlock digits) memory)
      (AllocationStateRelation.ofInitialSource (fun _ below => absurd below (Nat.not_lt_zero _))
        rfl _)
      (fun _ ⟨_, symbol⟩ =>
        Global.initialMemory_findSymbol_validBlock namesNodup initialized symbol)
      (fun static member => by
        obtain ⟨slot, definition, size, readonly, volatile⟩ := defined static member
        obtain ⟨block, symbol, -, writable⟩ :=
          Global.initialMemory_validAccess_writable program.input memory static.identifier slot
            _ size (by simp [Memory.aligned]) readonly volatile namesNodup definition initialized
        obtain rfl : block = static.block :=
          Option.some.inj (symbol.symm.trans (ready static member).symbol)
        exact writable)
      {} fun _ => none
  exact ⟨final, finalMemory, by simpa using run, relation, valid⟩

/-- **The call target of an initializer that the program defines**, for every program, runtime,
frame and memory: when the definitions of `program` have distinct names and contain the internal
function `static.initFunction` at `static.initIdentifier`, no local of the frame shadows that
identifier, and the function has the type of a call with no argument returning `static.valueType`,
the call of `static.initIdentifier` resolves to `static.initFunction` (the field `target` of
`DirectStatic.Ready`). -/
theorem DirectStatic.target_of_mem {program : CheckedProgram} {runtime : Runtime.Interface}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {static : DirectStatic} (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member :
      (static.initIdentifier, .function (.internal static.initFunction)) ∈
        program.input.definitions)
    (notLocal : locals static.initIdentifier = none)
    (functionType :
      ClightSemantics.fundefType (.internal static.initFunction) =
        .function [] static.valueType Clight.defaultCallingConvention)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) :
    ∃ target : GeneratedMainSimulation.ResolvedGlobalCallTarget (clightModel program runtime)
        locals temps memory static.initIdentifier [] static.valueType
        Clight.defaultCallingConvention,
      target.calledFunction = .internal static.initFunction :=
  ⟨.ofProgramResolution
      ((Laws.globalEnvironment program runtime memory).resolveFunctionMemberWithoutLocals
        namesNodup member)
      notLocal functionType ((Laws.functionClassification program runtime).classifyFunctionType
        _ _ _),
    rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
The claim of a body over the statics `statics` after their initializers ran from the initial
memory of the program: `program` has an initial memory `memory`, from which, for every table of
digits, the initializers of the
table ran in the world `BlockAllocation.entry` at its frontier, with the blocks of the global
symbols reserved (`Global.SymbolBlock`), to a world `initialized` and a memory `initializedMemory`
related to a source state, with every reserved block valid, and the Clight function `function`
refines the body `code` of `declaration` over the table, as `StaticCallRefinesAt` states, from
every caller world that extends `initialized` and keeps the reserved blocks of
`initializedMemory`, with no placement premise (`InitializedCallRefines`).
-/
def StaticInitializedRefines (program : CheckedProgram) (contexts : List Direct.Context)
    (statics : StaticValues) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∀ digits, ∃ (initialized : BlockAllocation) (initializedMemory : Memory.State)
      (state : CertiLean.Runtime.State),
      InitializerRun program (dispatcher program) contexts statics.value
          (Global.SymbolBlock program.input) statics.pointers
          (BlockAllocation.entry memory.nextBlock digits) memory initialized initializedMemory ∧
        AllocationStateRelation dispatcherIds (Global.SymbolBlock program.input) initialized state
          initializedMemory ∧
        (∀ block, Global.SymbolBlock program.input block → initializedMemory.validBlock block) ∧
        InitializedCallRefines program statics (Global.SymbolBlock program.input) initialized
          initializedMemory function declaration code

/--
**`StaticCallRefinesAt` from the initial memory**, for every program with uniquely named
definitions and an initial memory: the call claim over the table of the statics `statics`, last
first, at the placement of a direct context of `contexts`, holds after the initializers of
`statics` ran from the initial memory (`StaticInitializedRefines`), with the premises of
`InitializerRun.ofInitialMemory`.
-/
theorem StaticCallRefinesAt.initializedRefines {program : CheckedProgram}
    {contexts : List Direct.Context} {context : Direct.Context} {value : Name → SourceValue}
    {clightContext : ToClight.Context}
    {locals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program))}
    {statics : List DirectStatic} {finalState : CertiLean.Runtime.State}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      StaticCallRefinesAt program context
        (StaticValues.mk (statics.map fun static => (static.name, static.identifier)).reverse
          value) function declaration code)
    (member : context ∈ contexts)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (memory : ∃ memory, Global.initialMemory program.input = some memory)
    (calls :
      InitializerCallsRun program (dispatcher program) dispatcherIds value statics
        (GroundStatics.initialSource 0 fun _ => "") finalState)
    (ready : ∀ static ∈ statics,
      static.Ready program (dispatcher program) contexts value (Global.SymbolBlock program.input)
        clightContext locals)
    (blocksApart : (statics.map DirectStatic.block).Nodup)
    (fresh : ∀ index, ∃ temporary, clightContext.freshIdentifier index = some temporary)
    (defined : ∀ static ∈ statics, ∃ slot : Clight.GlobVar Clight.CType,
      (static.identifier, .variable slot) ∈ program.input.definitions ∧
        Global.initDataListSize slot.initializers =
          Int.ofNat (Memory.chunkSize (OnceStatics.slotChunk (value static.name))) ∧
        slot.readonly = false ∧ slot.volatile = false) :
    StaticInitializedRefines program contexts
      (StaticValues.mk (statics.map fun static => (static.name, static.identifier)).reverse value)
      function declaration code := by
  obtain ⟨memory, initialized⟩ := memory
  refine ⟨memory, initialized, fun digits => ?_⟩
  obtain ⟨final, finalMemory, run, relation, valid⟩ :=
    InitializerRun.ofInitialMemory (digits := digits) namesNodup initialized calls ready blocksApart
      fresh defined
  exact ⟨final, finalMemory, finalState, run, relation, valid,
    StaticCallRefinesAt.initialized refines member run⟩

/-- **Initializer calls that leave the source state unchanged**, for every program: when the
initializer of each static of `statics` takes no parameter and its call refines, from every source
state, a run that returns the value `value` of its static and leaves the state unchanged
(`OnceInitRefines`), the initializers of `statics` refine their source calls in sequence from
every source state `state` back to `state` (`InitializerCallsRun`). -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.InitializerCallsRun.of_initRefines
    {program : CheckedProgram} {value : Name → SourceValue} {statics : List DirectStatic}
    (initRefines : ∀ static ∈ statics,
      OnceInitRefines program static.initFunction (value static.name))
    (state : CertiLean.Runtime.State) :
    InitializerCallsRun program (dispatcher program) dispatcherIds value statics state state := by
  induction statics with
  | nil => exact .nil state
  | cons static statics rest =>
    exact .cons ((initRefines static (List.mem_cons_self ..)).2 state)
      (rest fun other member => initRefines other (List.mem_cons_of_mem _ member))

end CertiLean.EndToEnd
