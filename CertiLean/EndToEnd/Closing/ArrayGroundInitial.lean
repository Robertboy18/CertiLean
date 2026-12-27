/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing.GroundStringTie
public import CertiLean.EndToEnd.Closing.ArrayGround

/-!
# The run of a body with `Array` calls that reads ground string statics, at the initial memory

`ArrayGroundCallRefines` states the run of a body under the tie of the array route
(`RouteTie`) from every caller world that places the table of its ground statics and satisfies
the tie. At the world of the initial memory (`GroundStringInitialWorld`) the source state
`GroundStatics.initialSource` holds only string objects, so the tie holds there as soon as the
block of every source address below the frontier holds a string object of the text at that
address (`Tactic.Certify.ArrayCall.RouteTie.initialSource`); the run then needs no premise about
the caller world.
The claim is a call refinement, not the startup of the whole program: from that world, memory
and source state, every terminating source run of the body from arguments of the parameter types
(bound in the entry frame) gives, for argument values related to those arguments and cast to the
parameter types of the C function, a Clight run of the call (`ArrayGroundCallRefinesFrom`). No
theorem here identifies that world with a run of the program's initializers, nor gives a source
run or arguments for a call.

* `ArrayGroundCallRefinesFrom`: the conclusion of `ArrayGroundCallRefines` from one caller world,
  memory and source state, for every argument values related to the arguments.
* `ArrayGroundCallRefines.from_placed`: `ArrayGroundCallRefines` gives it at every world that
  places the table, whose reserved blocks are valid, and that is related to the source state and
  satisfies the tie there.
* `ArrayGroundStringInitialRuns`: the run from the world of the initial memory and the source
  state `GroundStatics.initialSource` of the texts of that world.
* `GroundStringInitialWorld.objects`: in the world of the initial memory the block of every
  source address below the frontier holds a string object of its text, since that address is the
  address of a static (`ToClight.StringObject.stringRep_holds`).
* `ArrayGroundCallRefines.arrayGroundStringInitialRuns`: `ArrayGroundCallRefines` at the source
  addresses of a world of the initial memory gives `ArrayGroundStringInitialRuns`.
* `ArrayGroundStringInitialRefines.initialRuns`: the claim at the initial memory
  (`ArrayGroundStringInitialRefines`) gives the claim from the initial source state
  (`ArrayGroundStringInitialRuns`), which has no premise about the caller world.

## Scope

Every program, every table of ground string statics and every body: the theorems are not about one
example.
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
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (stringRep)
open CertiLean.Tactic.Certify.ArrayCall (RouteTie StringsDefined)

/--
`ArrayGroundCallRefines` from one caller world: at every ghost, every terminating run of the body
`code` of `declaration` over the ground statics `statics` with the `Array` calls, entered with
arguments of the parameter types of `declaration`, bound in the frame `Source.Model.enter state`,
to `result` in `bodyState`, gives for every argument values that the world `allocation` relates to
the arguments and that are cast to the parameter types of `function` the run of the call of
`function` in `clightModel program (arrayRuntime program ghost)` from `memory`, with the reserved
blocks `reserved`: the final world extends `allocation`, the reserved blocks are preserved, the
final world is related to `Source.Model.leave state bodyState` and the final memory at the
projection identifiers `dispatcherIds` and satisfies the tie of the array route
(`RouteTie (StringsDefined program)`) there, and the returned value is related to `result`, which
has the generated type of the result type of `declaration`.
-/
def ArrayGroundCallRefinesFrom (program : CheckedProgram) (statics : GroundStatics)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (state : CertiLean.Runtime.State) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost, ∀ arguments entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).withArrayCalls.closeCalls
            [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withGroundStatics statics.staticAddress).withArrayCalls.closeCalls
            [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (arrayRuntime program ghost)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (arrayRuntime program ghost)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (arrayRuntime program ghost)))
      (temporary : Clight.Ident),
      allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
        argumentValues →
      ArgumentsCasted program (arrayRuntime program ghost) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (arrayRuntime program ghost))
          (Clight1FunctionEntry program (arrayRuntime program ghost))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        RouteTie (StringsDefined program) finalAllocation (Source.Model.leave state bodyState)
          finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- `ArrayGroundCallRefines` gives `ArrayGroundCallRefinesFrom` at every caller world whose
reserved blocks are valid, that places the statics, and that is related to the source state and
satisfies the tie of the array route there. -/
theorem ArrayGroundCallRefines.from_placed {program : CheckedProgram} {statics : GroundStatics}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ArrayGroundCallRefines program statics function declaration code)
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {state : CertiLean.Runtime.State}
    (valid : ∀ block, reserved block → memory.validBlock block)
    (placed : statics.Placed program.input reserved allocation memory)
    (relation : AllocationStateRelation dispatcherIds reserved allocation state memory)
    (tie : RouteTie (StringsDefined program) allocation state memory) :
    ArrayGroundCallRefinesFrom program statics reserved allocation memory state function
      declaration code :=
  fun ghost arguments entryState result bodyState typed bound execution argumentValues caller
      callerLocals callerTemps continuation temporary related casted =>
    refines ghost arguments state entryState result bodyState typed bound execution reserved
      allocation memory argumentValues caller callerLocals callerTemps continuation temporary
      relation tie valid placed related casted

/--
The run of a body with `Array` calls that reads ground string statics, at the initial memory of
the program: `program` has an initial memory `memory`, and for some source addresses `address` of
the names of `pointers`, world `allocation` and text `text` the facts of the world of the initial
memory with the values of the statics hold (`GroundStringInitialWorld`), and the Clight function
`function` runs the body `code` of `declaration` over the ground statics at those addresses with
the `Array` calls from that world, with the pointer blocks of the table as the reserved set, and
the source state `GroundStatics.initialSource` of those texts (`ArrayGroundCallRefinesFrom`): no
premise about the caller world is left.
-/
def ArrayGroundStringInitialRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (text : SourceAddress → String),
      GroundStringInitialWorld program declarations pointers strings memory address allocation
          text ∧
        ArrayGroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          (GroundStatics.initialSource allocation.sourceNext text) function declaration code

/-- **The string objects of the world of the initial memory.** In the world of the initial memory
with the values of the string statics (`GroundStringInitialWorld`), the block of every source
address below the frontier holds a string object of the text at that address (`stringRep`): the
address is that of a name of the table, whose block holds the bytes of a ground string object of
its string (`ToClight.StringObject.stringRep_holds`), and the text there is that string, since the
source state `GroundStatics.initialSource` holds the ground string object of both
(`CertiLean.Runtime.stringRuntimeBytes_inj`). -/
theorem GroundStringInitialWorld.objects {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {text : SourceAddress → String}
    (world : GroundStringInitialWorld program declarations pointers strings memory address
      allocation text) :
    ∀ source, source < allocation.sourceNext →
      stringRep.holds memory (text source)
        (.pointer (allocation.embedding source) Offset.zero) := by
  intro source below
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  obtain ⟨string, -, -, heap, object, ground, data, -, readback, -⟩ :=
    world.2.2.2.2.2.1 entry member
  have same := Option.some.inj ((GroundStatics.initialSource_heap below).symm.trans heap)
  have textEq : text (address entry.1) = string :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp
      (congrArg (fun object : CertiLean.Runtime.HeapObject => match object.payload with
        | .string _ _ _ bytes => bytes
        | _ => []) same)
  rw [textEq, ← data]
  exact ToClight.StringObject.stringRep_holds ground readback

/-- **The run at the initial memory.** `ArrayGroundCallRefines` at the source addresses `address`
of a world `allocation` of the initial memory `memory` (`GroundStringInitialWorld`) gives
`ArrayGroundStringInitialRuns`: the block of every source address below the frontier holds a
string object of the text at that address (`GroundStringInitialWorld.objects`), so the source
state `GroundStatics.initialSource` satisfies the tie of the array route in that world
(`RouteTie.initialSource`). -/
theorem ArrayGroundCallRefines.arrayGroundStringInitialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {text : SourceAddress → String}
    (initialized : Global.initialMemory program.input = some memory)
    (world : GroundStringInitialWorld program declarations pointers strings memory address
      allocation text)
    (refines : ArrayGroundCallRefines program ⟨pointers, address⟩ function declaration code) :
    ArrayGroundStringInitialRuns program declarations pointers strings function declaration
      code :=
  ⟨memory, initialized, address, allocation, text, world,
    refines.from_placed world.2.1 world.1 world.2.2.2.2.1
      (Tactic.Certify.ArrayCall.RouteTie.initialSource world.objects)⟩

/--
**The claim at the initial memory gives the run from the initial source state.** The world of
`ArrayGroundStringInitialRefines` is a world of the initial memory with the values of the string
statics, and `ArrayGroundCallRefines` at its source addresses runs from it and the source state
`GroundStatics.initialSource` of its texts (`ArrayGroundCallRefines.arrayGroundStringInitialRuns`).
-/
theorem ArrayGroundStringInitialRefines.initialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ArrayGroundStringInitialRefines program declarations pointers strings function
      declaration code) :
    ArrayGroundStringInitialRuns program declarations pointers strings function declaration
      code := by
  obtain ⟨memory, initialized, address, allocation, text, world, refines⟩ := refines
  exact refines.arrayGroundStringInitialRuns initialized world

end CertiLean.EndToEnd
