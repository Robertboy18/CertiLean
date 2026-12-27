/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.EndToEnd.Closing.Ground.ValueWorld

/-!
# The counts of the initial world

The counted claims (`EntryCountedRefines` and its module forms) hold from every caller whose
memory is `CountsReady` at the headroom: the `m_rc` word of every object of the source heap
encodes its count and has room for the increments, and that of every counted object is a writable
`int32` location. The objects of string and constructor statics are uncounted; they live in
`const` globals, whose bytes are not writable
(`Program.Certificate.hasPermission_writable_of_const`), and their count words are `0`. So
`CountsReady` holds at every headroom at every initial world of ground statics
(`GroundValueInitialWorld.countsReady`): the count word of a ground string object is the word `0`
of its bytes (`StringObject.countAt_of_bytesReadback`), and that of a constructor object is given
by the constructor heap relation of the world. Every object of the world is persistent
(`GroundValueInitialWorld.persistent_below`).

With an empty table of statics the initial world has no object below its frontier, so its source
heap is empty. Every closing input has such a world at the initial memory of its program
(`Closing.Input.emptyInitialWorld`). So a counted claim `EntryCountedRefines` gives the run from
the initial memory and the empty source heap with no premise about the caller
(`EntryCountedRefines.initialRuns`, `EntryCountedInitialRuns`). That world has no object, so every
heap argument of these runs is an address with no object.

The module forms `ModuleEntryCountedRefinesWith` and `ModuleEntryCountedRefinesAt` hold from the
same world at every runtime and projection identifiers (`ModuleEntryCountedRefinesWith.initialRuns`,
`ModuleEntryCountedInitialRunsWith`): the source state of every ground initial world is related at
every projection identifiers (`AllocationStateRelation.withIds`,
`GroundValueInitialWorld.allocationStateRelation_ids`): the relation reads object fields at a
pointer type, whose access does not depend on the identifiers.
-/

@[expose] public section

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

/-- **The count word of a ground string static.** A block whose bytes from offset 0 are the bytes
`StringObject.bytes` of a ground string object (`StringObject.isGround`, so `m_rc = 0`) holds the
count word 0 at offset 0: the first four bytes of `StringObject.bytes` are the little-endian bytes of
`m_rc`. -/
theorem _root_.CertiLean.EmitC.ToClight.StringObject.countAt_of_bytesReadback
    {memory : Memory.State} {block : Block} {object : ToClight.StringObject}
    (ground : object.isGround = true)
    (readback : Global.BytesReadback memory block object.bytes) :
    DecRef.CountAt memory block Offset.zero 0 := by
  have zero : object.referenceCount = 0 := by
    simp only [ToClight.StringObject.isGround, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ground
    exact ground.1.1.1.1.1.1.1
  have first : (object.bytes.drop 0).take 4 = Memory.bytesOfNat 4 0 := by
    rw [List.drop_zero, ToClight.StringObject.bytes, ← zero]
    simp only [List.append_assoc]
    exact List.take_left' (Memory.bytesOfNat_length 4 _)
  have within : 0 + 4 ≤ object.bytes.length := by
    simp only [ToClight.StringObject.bytes, List.length_append, Memory.bytesOfNat_length]
    omega
  have loaded := Memory.State.load_of_loadBytes (chunk := .int32)
    (readback.loadBytes_sub (skip := 0) (count := 4) within) rfl
  rw [first] at loaded
  unfold DecRef.CountAt
  refine loaded.trans ?_
  simp only [Memory.decode, Memory.projectBytes_injectBytes,
    Memory.natOfBytes_bytesOfNat_of_lt 4 0 (by decide)]
  rfl

/-- **The counts of the initial world.** In the world `GroundValueInitialWorld`, the source state
`GroundStatics.initialSourceOf` of the world is `CountsReady` at every headroom `headroom`: every
object of that state is the uncounted object of a static (`GroundValueAt`), whose count fits every
increment and of which `CountsReady` asks no writable count word. The count word of a ground string
object is the word 0 of its bytes (`StringObject.countAt_of_bytesReadback`); that of a constructor
object of a constructor static is given by the constructor heap relation of the world
(`ConstructorHeaderRelation.rcRead`). -/
theorem GroundValueInitialWorld.countsReady {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (headroom : Nat) :
    CountsReady headroom allocation (GroundStatics.initialSourceOf allocation.sourceNext objects)
      memory := by
  intro source object lookup
  have below : source < allocation.sourceNext :=
    Nat.lt_of_not_le fun above => by
      simp [GroundStatics.initialSourceOf, Nat.not_lt.mpr above] at lookup
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  have stored := lookup
  rw [GroundStatics.initialSourceOf_heap below] at stored
  rcases world.2.2.2.2.2.1 entry member with
    ⟨string, -, -, heap, static, ground, -, -, readback, -⟩ |
      ⟨static, -, -, tag, fields, -, heap⟩
  · rw [heap] at stored
    obtain rfl := Option.some.inj stored
    exact ⟨⟨0, ToClight.StringObject.countAt_of_bytesReadback ground readback, rfl⟩, trivial,
      fun counted => (counted rfl).elim⟩
  · rw [heap] at stored
    obtain rfl := Option.some.inj stored
    exact ⟨(world.2.2.2.2.1.constructors _ _ (fields.map (StaticField.value address)) [] []
        lookup rfl).headerRead.rcRead, trivial, fun counted => (counted rfl).elim⟩

/-- **In the initial world of a module with ground statics every object is persistent**: each is a
string or a constructor object with an uncounted header. -/
theorem GroundValueInitialWorld.persistent_below {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) {source : SourceAddress} (below : source < allocation.sourceNext) :
    (GroundStatics.initialSourceOf allocation.sourceNext objects).Persistent (.heap source) := by
  intro found same
  cases same
  refine ⟨_, ite_eq_left below, ?_⟩
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  rcases world.2.2.2.2.2.1 entry member with
    ⟨text, -, -, heap, -⟩ | ⟨static, -, -, tag, fields, -, heap⟩ <;> rw [heap] <;> rfl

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
`EntryCountedStaticInitialRuns program function declaration code declarations pointers strings
globals`: the Clight function `function` of the checked program `program` refines the impure LCNF
body `code` of the declaration `declaration` from the initial memory of the program and the source
heap of the statics of the table `pointers`. The program has an initial memory `memory` with a
world `GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the
strings `strings` at some source addresses `address`, world `allocation` and objects `objects`.
Every terminating run of `code`, in the model of `EntryCountedRefines` at the arities `globals`,
entered with arguments of the parameter types of `declaration` bound in the frame
`Source.Model.enter` of the source state `GroundStatics.initialSourceOf` of that world, to `result`
in `bodyState`, gives, from argument values related to the arguments that are not void and cast to
the parameter types of `function`, and from every caller frame, a run of the call of `function` in
`clightModel program (dispatcher program)` from `memory` to the caller's frame with the result in
the temporary, in a memory with the contents and permissions of the pointer blocks of the table,
related to `Source.Model.leave` of the state in a world extending `allocation`, with the result
value related to `result`, which has the generated type of the result type of `declaration`.

The source heap of that world holds the objects of the statics of the table, so an object argument
of such a run may be the address of a static.
-/
def EntryCountedStaticInitialRuns (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (globals : GlobalInfo := GlobalInfo.ofDecls [declaration]) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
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
          ClightCallReturns program (dispatcher program) dispatcherIds
              ((GroundStatics.mk pointers address).PointerBlock program.input)
              ((GroundStatics.mk pointers address).PointerBlock program.input) function
              argumentValues caller callerLocals callerTemps continuation temporary memory
              allocation (GeneratedValueType · declaration.type)
              (Source.Model.leave
                (GroundStatics.initialSourceOf allocation.sourceNext objects) bodyState)
              result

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
empty, so every heap argument of such a run is an address with no object. It is
`EntryCountedStaticInitialRuns` at the empty table of statics.
-/
abbrev EntryCountedInitialRuns (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure)
    (globals : GlobalInfo := GlobalInfo.ofDecls [declaration]) : Prop :=
  EntryCountedStaticInitialRuns program function declaration code [] [] [] globals

/-- **A counted claim holds from the initial memory and the empty source heap.** From a world of
no statics at the initial memory of the program, `EntryCountedRefines` at any headroom gives
`EntryCountedInitialRuns`: the world gives `AllocationStateRelation` and the validity of the
(no) pointer blocks, and its empty source heap is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady`). With `Closing.Input.emptyInitialWorld` the world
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
    (world.countsReady headroom) world.2.1 related casted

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

/-- `AllocationStateRelation` at the projection identifiers `ids` holds at every projection
identifiers `other`: the identifiers enter it only through the pointer type at which the object
fields of the constructor blocks are read, and every pointer type is read as a 64-bit word. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.AllocationStateRelation.withIds
    {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {source : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (other : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation other reserved allocation source memory :=
  { relation with
    constructors := fun address object objectFields usizeFields scalarBytes lookup payload =>
      have block := relation.constructors address object objectFields usizeFields scalarBytes
        lookup payload
      { layout :=
          { validBlock := block.layout.validBlock
            tagFits := block.layout.tagFits
            tagRead := block.layout.tagRead
            objectFieldRead := block.layout.objectFieldRead }
        objectFieldsAllocated := block.objectFieldsAllocated
        headerRead := block.headerRead } }

/-- In every ground initial world `AllocationStateRelation` holds at every projection identifiers
`projectionIds`, not only at the `dispatcherIds` of the world (`AllocationStateRelation.withIds`),
for every table of statics. -/
theorem GroundValueInitialWorld.allocationStateRelation_ids {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation projectionIds
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory :=
  world.2.2.2.2.1.withIds projectionIds

/--
`ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
declaration code declarations pointers strings`: the module form of
`EntryCountedStaticInitialRuns`. The program has an initial memory `memory` with a world
`GroundValueInitialWorld` of the declarations `declarations`, the table `pointers` and the strings
`strings`; every terminating run of `code` in the model with the calls of the module `P` closed at
the arities `globals`, entered with arguments of the parameter types bound in the frame of the
source state of that world, gives, from related argument values cast to the parameter types of
`function` and from every caller frame, a run of the call of `function` in
`clightModel program runtime` from `memory`, related at `projectionIds` to the state after the
body in a world extending that of the statics, with the result related.

Its runs are those of `ModuleEntryCountedRefinesWith` at that world. At the empty table it is
`ModuleEntryCountedInitialRunsWith` (`moduleEntryCountedStaticInitialRunsWith_nil`).
-/
def ModuleEntryCountedStaticInitialRunsWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String)) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
        objects ∧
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
          ClightCallReturns program runtime projectionIds
              ((GroundStatics.mk pointers address).PointerBlock program.input)
              ((GroundStatics.mk pointers address).PointerBlock program.input) function
              argumentValues caller callerLocals callerTemps continuation temporary memory
              allocation (GeneratedValueType · declaration.type)
              (Source.Model.leave
                (GroundStatics.initialSourceOf allocation.sourceNext objects) bodyState)
              result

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
is empty, so every heap argument of such a run is an address with no object. It is
`ModuleEntryCountedStaticInitialRunsWith` at the empty table of statics.
-/
abbrev ModuleEntryCountedInitialRunsWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ModuleEntryCountedStaticInitialRunsWith program runtime projectionIds globals P function
    declaration code [] [] []

/-- **A module counted claim holds from the initial memory and the empty source heap.** From a
world of no statics at the initial memory of the program, `ModuleEntryCountedRefinesWith` at any
runtime, projection identifiers and headroom gives `ModuleEntryCountedInitialRunsWith`: the world
gives `AllocationStateRelation` at the projection identifiers
(`GroundValueInitialWorld.allocationStateRelation_ids`) and the validity of the (no) pointer
blocks, and its empty source heap is `CountsReady` at the headroom
(`GroundValueInitialWorld.countsReady`). -/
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
    (world.allocationStateRelation_ids projectionIds) (world.countsReady headroom) world.2.1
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
