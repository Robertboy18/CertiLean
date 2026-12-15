/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted
import CertiLean.EndToEnd.Closing.GroundValueWorld

/-!
# The counts of the initial world with no statics

The counted claims (`EntryCountedRefines` and its module forms) hold from every caller whose
memory is `CountsReady` at the headroom: the `m_rc` word of every object of the source heap
encodes its count, has room for the increments, and is a writable `int32` location. The objects
of string and constructor statics are uncounted with the word `0`, but they live in `const`
globals, whose bytes are not writable (`Program.Certificate.hasPermission_writable_of_const`). So
`CountsReady` fails at an initial world that holds a static object.

With an empty table of statics the initial world has no object below its frontier, so its source
heap is empty and `CountsReady` holds at every headroom (`GroundValueInitialWorld.countsReady_nil`).
Every closing input has such a world at the initial memory of its program
(`Closing.Input.emptyInitialWorld`). So a counted claim `EntryCountedRefines` gives the run from
the initial memory and the empty source heap with no premise about the caller
(`EntryCountedRefines.initialRuns`, `EntryCountedInitialRuns`). That world has no object, so every
heap argument of these runs is an address with no object.

The module forms `ModuleEntryCountedRefinesWith` and `ModuleEntryCountedRefinesAt` hold from the
same world at every runtime and projection identifiers (`ModuleEntryCountedRefinesWith.initialRuns`,
`ModuleEntryCountedInitialRunsWith`): the empty source heap is related at every projection
identifiers (`GroundValueInitialWorld.allocationStateRelation_ids`).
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

/-- In the initial world with an empty table of statics, the source state
`GroundStatics.initialSourceOf` of the objects is `CountsReady` at every headroom: every source
address below the frontier of the world is the address of a name of the empty table, so the source
heap has no object. -/
theorem GroundValueInitialWorld.countsReady_nil {program : CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation
      objects)
    (headroom : Nat) :
    CountsReady headroom allocation (GroundStatics.initialSourceOf allocation.sourceNext objects)
      memory := by
  intro source object lookup
  have below : source < allocation.sourceNext :=
    Nat.lt_of_not_le fun above => by
      simp [GroundStatics.initialSourceOf, Nat.not_lt.mpr above] at lookup
  obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
  exact nomatch member

/-- **The initial memory of every closing input has a world with no statics.** The initial memory
`memory` of the program of `input` exists and, at some source addresses `address`, world
`allocation` and objects `objects`, `GroundValueInitialWorld` holds with no declarations, an empty
table of statics and no strings: `Closing.Input.groundValueInitialWorld` at the empty table, whose
checks hold, and whose facts about the names of the table hold for the empty table. -/
theorem Closing.Input.emptyInitialWorld (input : Closing.Input) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld input.program [] [] [] memory address allocation objects := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    Closing.Input.groundValueInitialWorld (input := input) (names := []) (strings := []) rfl
      (by simp [Closing.Input.groundReadCheck]) (by simp [Closing.Input.groundValueCheck])
  obtain ⟨placed, valid, avoids, frontier, related, -, onto⟩ := world
  refine ⟨memory, initialized, address, allocation, objects, ?_⟩
  unfold GroundValueInitialWorld
  refine ⟨placed, valid, avoids, frontier, related, (fun _ member => nomatch member), ?_⟩
  intro source below
  obtain ⟨entry, member, _⟩ := onto source below
  exact nomatch member

/--
`EntryCountedInitialRuns program function declaration code globals`: the Clight function `function`
of the checked program `program` refines the impure LCNF body `code` of the declaration
`declaration` from the initial memory of the program and the empty source heap. The program has an
initial memory `memory` with a world `GroundValueInitialWorld` of no statics at some source
addresses `address`, world `allocation` and objects `objects`. Every terminating run of `code`,
in the model of `EntryCountedRefines` at the arities `globals`, entered with arguments of the
parameter types of `declaration` bound in the frame `Source.Model.enter` of the source state
`GroundStatics.initialSourceOf` of that world (which has no object), to `result` in `bodyState`,
gives, from argument values related to the arguments that are not void and cast to the parameter
types of `function`, and from every caller frame, a run of the call of `function` in
`clightModel program (dispatcher program)` from `memory` to the caller's frame with the result in
the temporary, in a memory with the contents and permissions of the pointer blocks of the empty
table, related to `Source.Model.leave` of the state in a world extending `allocation`, with the
result value related to `result`, which has the generated type of the result type of
`declaration`.

Its runs are those of `EntryCountedRefines` at that world. The source heap of that world is
empty, so every heap argument of such a run is an address with no object.
-/
def EntryCountedInitialRuns (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure)
    (globals : GlobalInfo := GlobalInfo.ofDecls [declaration]) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program [] [] [] memory address allocation objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams
            (CertiLean.Runtime.model
              ((Source.Model.prims.withPartialApply globals).withApplyClosure
                Source.Model.prims.applyClosure))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec
            (CertiLean.Runtime.model
              ((Source.Model.prims.withPartialApply globals).withApplyClosure
                Source.Model.prims.applyClosure))
            .empty entryState code (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals :
            ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
          (continuation :
            ClightSemantics.Continuation (clightModel program (dispatcher program)))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
            argumentValues →
          ArgumentsCasted program (dispatcher program) memory
            (function.parameters.map Prod.snd) argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program (dispatcher program))
              (Clight1FunctionEntry program (dispatcher program))
              (.calling (.internal function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks
              ((GroundStatics.mk [] address).PointerBlock program.input) finalMemory ∧
            AllocationStateRelation dispatcherIds
              ((GroundStatics.mk [] address).PointerBlock program.input) finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- **A counted claim holds from the initial memory and the empty source heap.** From a world of
no statics at the initial memory of the program, `EntryCountedRefines` at any headroom gives
`EntryCountedInitialRuns`: the world gives `AllocationStateRelation` and the validity of the
(no) pointer blocks, and its empty source heap is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady_nil`). With `Closing.Input.emptyInitialWorld` the world
exists for the program of every closing input. -/
theorem EntryCountedRefines.initialRuns {program : CheckedProgram} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat} {globals : GlobalInfo}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : EntryCountedRefines program function declaration code headroom globals) :
    EntryCountedInitialRuns program function declaration code globals := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary world.2.2.2.2.1
    (world.countsReady_nil headroom) world.2.1 related casted

/-- In the initial world with an empty table of statics, the source heap of
`GroundStatics.initialSourceOf` of the objects has no object at any address: every source address
below the frontier of the world is the address of a name of the empty table. -/
theorem GroundValueInitialWorld.heap_eq_none {program : CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation
      objects)
    (source : SourceAddress) :
    (GroundStatics.initialSourceOf allocation.sourceNext objects).heap source = none := by
  cases lookup : (GroundStatics.initialSourceOf allocation.sourceNext objects).heap source with
  | none => rfl
  | some object =>
    have below : source < allocation.sourceNext :=
      Nat.lt_of_not_le fun above => by
        simp [GroundStatics.initialSourceOf, Nat.not_lt.mpr above] at lookup
    obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
    exact nomatch member

/-- In the initial world with an empty table of statics, `AllocationStateRelation` holds at every
projection identifiers `projectionIds`, not only at the `dispatcherIds` of the world: its only
field that reads the identifiers relates the constructor objects of the source heap, and that heap
has no object (`GroundValueInitialWorld.heap_eq_none`). -/
theorem GroundValueInitialWorld.allocationStateRelation_ids {program : CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : Memory.State} {address : Name → SourceAddress} {allocation : BlockAllocation}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation
      objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation projectionIds
      ((GroundStatics.mk [] address).PointerBlock program.input) allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
  have related := world.2.2.2.2.1
  { sourceNext_eq := related.sourceNext_eq
    targetNext_eq := related.targetNext_eq
    sourceWellFormed := related.sourceWellFormed
    avoidsReserved := related.avoidsReserved
    constructors := fun source _ _ _ _ lookup _ => by
      rw [world.heap_eq_none source] at lookup
      exact nomatch lookup }

/--
`ModuleEntryCountedInitialRunsWith program runtime projectionIds globals P function declaration
code`: the module form of `EntryCountedInitialRuns`. The Clight function `function` of the checked
program `program` refines the impure LCNF body `code` of the declaration `declaration`, with the
calls of the module `P` closed at the arities `globals` (`Primitives.closeCallsAt globals P`, as in
`ModuleEntryCountedRefinesWith`), from the initial memory of the program and the empty source heap.
The program has an initial memory `memory` with a world `GroundValueInitialWorld` of no statics at
some source addresses `address`, world `allocation` and objects `objects`. Every terminating run
of `code` entered with arguments of the parameter types of `declaration` bound in the frame
`Source.Model.enter` of the source state `GroundStatics.initialSourceOf` of that world, to `result`
in `bodyState`, gives, from argument values related to the arguments that are not void and cast to
the parameter types of `function`, and from every caller frame, a run of the call of `function` in
`clightModel program runtime` from `memory` to the caller's frame with the result in the temporary,
in a memory with the contents and permissions of the pointer blocks of the empty table, related at
`projectionIds` to `Source.Model.leave` of the state in a world extending `allocation`, with the
result value related to `result`, which has the generated type of the result type of
`declaration`.

Its runs are those of `ModuleEntryCountedRefinesWith` at that world. The source heap of that world
is empty, so every heap argument of such a run is an address with no object.
-/
def ModuleEntryCountedInitialRunsWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program [] [] [] memory address allocation objects ∧
      ∀ arguments entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P))
            declaration.params.toList arguments
            (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
          some entryState →
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P)) .empty
            entryState code (.returned result bodyState) →
        ∀ (argumentValues : List Value) (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (temporary : Clight.Ident),
          allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
            argumentValues →
          ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
            argumentValues →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.calling (.internal function) argumentValues
                (.call (some temporary) caller callerLocals callerTemps continuation) memory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            allocation.Extends finalAllocation ∧
            memory.PreservesReservedBlocks
              ((GroundStatics.mk [] address).PointerBlock program.input) finalMemory ∧
            AllocationStateRelation projectionIds
              ((GroundStatics.mk [] address).PointerBlock program.input) finalAllocation
              (Source.Model.leave (GroundStatics.initialSourceOf allocation.sourceNext objects)
                bodyState) finalMemory ∧
            finalAllocation.ValueRelation result resultValue ∧
            GeneratedValueType result declaration.type

/-- **A module counted claim holds from the initial memory and the empty source heap.** From a
world of no statics at the initial memory of the program, `ModuleEntryCountedRefinesWith` at any
runtime, projection identifiers and headroom gives `ModuleEntryCountedInitialRunsWith`: the world
gives `AllocationStateRelation` at the projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`) and the validity of the (no) pointer
blocks, and its empty source heap is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady_nil`). -/
theorem ModuleEntryCountedRefinesWith.initialRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : ModuleEntryCountedRefinesWith program runtime projectionIds globals P function
      declaration code headroom) :
    ModuleEntryCountedInitialRunsWith program runtime projectionIds globals P function
      declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ := found
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro arguments entryState result bodyState typed bound execution argumentValues caller
    callerLocals callerTemps continuation temporary related casted
  exact refines arguments _ entryState result bodyState typed bound execution _ allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary
    (world.allocationStateRelation_ids projectionIds) (world.countsReady_nil headroom) world.2.1
    related casted

/-- **The `At` module counted claim holds from the initial memory and the empty source heap.**
`ModuleEntryCountedRefinesAt` (and so `ModuleEntryCountedRefines`, its form at the dispatcher) is
`ModuleEntryCountedRefinesWith` at the arities `GlobalInfo.ofDecls P` by definition, so
`ModuleEntryCountedRefinesWith.initialRuns` gives `ModuleEntryCountedInitialRunsWith` at those
arities. -/
theorem ModuleEntryCountedRefinesAt.initialRuns {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : ModuleEntryCountedRefinesAt program runtime projectionIds P function declaration
      code headroom) :
    ModuleEntryCountedInitialRunsWith program runtime projectionIds (GlobalInfo.ofDecls P) P
      function declaration code :=
  ModuleEntryCountedRefinesWith.initialRuns found refines

/-- **The `ModuleEntryCountedRefines` claim holds from the initial memory and the empty source
heap.** `ModuleEntryCountedRefines` is `ModuleEntryCountedRefinesAt` at the runtime
`dispatcher program` and the identifiers `dispatcherIds` by definition, so
`ModuleEntryCountedRefinesAt.initialRuns` gives `ModuleEntryCountedInitialRunsWith` there. -/
theorem ModuleEntryCountedRefines.initialRuns {program : CheckedProgram}
    {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {headroom : Nat}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : ModuleEntryCountedRefines program P function declaration code headroom) :
    ModuleEntryCountedInitialRunsWith program (dispatcher program) dispatcherIds
      (GlobalInfo.ofDecls P) P function declaration code :=
  ModuleEntryCountedRefinesAt.initialRuns found refines

/-- The initial world with an empty table of statics at the initial memory of the program of an
input evaluated with the inline-closure header, checked against that header
(`Closing.Input.headerProgram`): that program is `input.program`
(`Closing.Input.program_eq_headerProgram`), so `Closing.Input.emptyInitialWorld` gives it. -/
theorem Closing.Input.emptyInitialWorld_header (input : Closing.Input)
    (inline : input.inlineClosure = true) :
    ∃ memory, Global.initialMemory (input.headerProgram inline).input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld (input.headerProgram inline) [] [] [] memory address allocation
          objects :=
  input.program_eq_headerProgram inline ▸ input.emptyInitialWorld

/-- Whether every parameter of `parameters` has a scalar type (`Initialization.isScalarType`:
`Float`, `Float32`, `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`). True for no parameter.
One pass over the parameters; each test reads the UTF-8 bytes of the name of the type. -/
def scalarParameters (parameters : List (Param .impure)) : Bool :=
  parameters.all fun parameter => Initialization.isScalarType parameter.type

/-- A value of the generated type of a scalar type is a scalar: an object value (a tagged scalar
or a heap address) has a type that emits as `lean_object *`, which no scalar type does. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.GeneratedValueType.scalar_of_isScalarType
    {value : CertiLean.Runtime.Value} {type : Expr}
    (typed : GeneratedValueType value type)
    (scalar : Initialization.isScalarType type = true) : ∃ s, value = .scalar s := by
  cases typed with
  | scalar s => exact ⟨s, rfl⟩
  | tagged _ _ emission | heap _ _ emission =>
      unfold Initialization.isScalarType at scalar
      unfold Direct.ofImpureType Direct.ofImpureType? at emission
      supported_cases at scalar emission
      all_goals first
        | (cases scalar; done)
        | simp [Surface.CType.leanObjectPointer] at emission

/-- Arguments of the generated types of parameters that all have scalar types
(`scalarParameters`) are scalars: none is a tagged scalar or a heap address. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped.scalar_of_scalarParameters
    {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    (typed : ParametersTyped parameters arguments)
    (scalars : scalarParameters parameters = true) :
    ∀ argument ∈ arguments, ∃ s, argument = .scalar s := by
  induction typed with
  | nil => intro _ member; cases member
  | cons head _ ih =>
      simp only [scalarParameters, List.all_cons, Bool.and_eq_true] at scalars
      intro argument member
      cases member with
      | head => exact head.scalar_of_isScalarType scalars.1
      | tail _ member => exact ih scalars.2 argument member

/-- **A claim at an entry with scalar parameters.** `claim` holds and every parameter of
`declaration` has a scalar type (`scalarParameters`). The arguments of the parameter types of such
an entry are then scalars (`ParametersTyped.scalar_of_scalarParameters`): no argument is the
address of an object, so a claim from the initial memory and the empty source heap
(`EntryCountedInitialRuns`, `ModuleEntryCountedInitialRunsWith`) restricts no argument of the
calls it covers. -/
def ScalarEntry (declaration : Decl .impure) (claim : Prop) : Prop :=
  scalarParameters declaration.params.toList = true ∧ claim

end CertiLean.EndToEnd
