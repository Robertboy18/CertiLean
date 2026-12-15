/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.GroundConstructor
import CertiLean.EndToEnd.Closing.GroundString
import CertiLean.Source.Claim.ObjectCall

/-!
# Clight arguments of the ground routes

`GroundReturnAt` and `GroundReadReturnFrom` (`EndToEnd.Closing.GroundRun`) take the Clight argument
values of the call as a premise: values that the world relates to the source arguments
(`ArgumentsRelation`) and that the casts to the parameter types of the Clight function fix
(`ArgumentsCasted`). This module
constructs them for immediate arguments (`Source.Claim.Immediate`: a scalar, or a natural number
below the small-`Nat` bound as the tagged value `lean_box(n)`), the arguments of the parameters
that the entry check of the callee route accepts (`Closing.CalleeParameterReady`: a scalar of one
of the five integer rows `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize`, or an object):

* `Closing.CalleeParameterReady.canonicalFor`, `argumentsCasted_of_calleeParametersReady`: the
  casts to the C parameter types of parameters that pass the entry check fix every Clight values
  that a world relates to arguments of the parameter types, in every program, runtime interface
  and memory;
* `GroundReturnAt.immediates`: `GroundReturnAt` with the Clight arguments constructed: for
  immediate arguments of the parameter types, the call with their Clight values
  `Source.Claim.Immediate.clight` returns; `GroundReadReturnFrom.immediates` is its instance;
* `Closing.Input.CalleeEntryReady.parametersReady`: the parameters of an input whose
  `CalleeEntryReady` holds pass `CalleeParameterReady` for the parameters of its Clight function;
* `GroundStringInitialRuns.immediates`: under `GroundStringInitialRuns`, the call from the initial
  memory with the Clight values of immediate arguments of the parameter types returns the pointer
  to a block that holds, in the initial memory and in the final memory, the bytes of the ground
  string object of the string of the static the body returns;
* `GroundCallRefinesFrom.casesImmediates`: from a world that places the statics, under
  `GroundCallRefinesFrom` of a body that cases on a parameter and in the arm selected by the tag of
  its argument returns a static (`casesReturn?`) whose object is uncounted, the call with the
  Clight values of immediate arguments of the parameter types returns the pointer to the block of
  the address of that static;
* `GroundConstructorInitialRefines.casesImmediates`: under `GroundConstructorInitialRefines` of a
  body that cases on a parameter and in the arm selected by the tag of its argument returns a
  constructor static (`casesReturn?`), the call from the initial memory with the Clight values of
  immediate arguments of the parameter types returns the pointer to the block of the address of
  that static, whose uncounted constructor object the block represents.

Open: heap arguments, whose Clight pointers a world relates only to addresses of its source
state.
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
open CertiLean.Source.Claim (Immediate argumentsRelation_immediates)

/-- The cast to the C parameter type of a parameter that passes the entry check of the callee
route (`CalleeParameterReady`) fixes every Clight value that a block map relates to an argument of
the type of the parameter: the value is canonical for the C type of the scalar row of a scalar
parameter, and for `lean_object *` of an object parameter. -/
theorem Closing.CalleeParameterReady.canonicalFor {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameter : Param .impure}
    {target : Clight.Ident × Clight.CType}
    (ready : Closing.CalleeParameterReady directContext locals parameter target)
    {argument : CertiLean.Runtime.Value} (typed : GeneratedValueType argument parameter.type)
    {blocks : SourceAddress → Block} {value : Value}
    (related : ValueRelation blocks argument value) :
    Scalar.CanonicalFor target.2 value := by
  rcases ready with ⟨row, _, _, parameterType, _, _, _, _, _, _, targetType⟩ |
    ⟨_, _, _, objectParameter, _, _, _, _, _, targetType⟩
  · rw [targetType]
    rw [parameterType] at typed
    exact typed.canonicalFor row.ofImpureType_eq row.ofType_eq related
  · rw [targetType]
    exact typed.canonicalFor (Direct.ofImpureType_of_isObjectType _ objectParameter)
      ofType_leanObjectPointer related

/-- The casts to the C parameter types of parameters that pass the entry check of the callee
route (`CalleeParameterReady`) fix the Clight values `values` that a world relates to arguments
of the parameter types, in every program, runtime interface and memory
(`CalleeParameterReady.canonicalFor`). -/
theorem argumentsCasted_of_calleeParametersReady {program : CheckedProgram}
    {runtime : Runtime.Interface} {memory : Memory.State} {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {allocation : BlockAllocation} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)}
      {arguments : List CertiLean.Runtime.Value} {values : List Value},
      List.Forall₂ (Closing.CalleeParameterReady directContext locals) parameters targets →
      ParametersTyped parameters arguments →
      allocation.ArgumentsRelation arguments values →
      ArgumentsCasted program runtime memory (targets.map Prod.snd) values
  | _, _, _, _, .nil, .nil, .nil => .nil
  | _, _, _, _, .cons ready readyTail, .cons typed typedTail, .cons related relatedTail =>
    .cons (Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
        (ready.canonicalFor typed related.representation))
      (argumentsCasted_of_calleeParametersReady readyTail typedTail relatedTail)

/--
`GroundReturnAt` with the Clight arguments constructed: for parameters of `declaration` that pass
the entry check of the callee route for the parameters of `function` (`CalleeParameterReady`) and
immediate arguments `arguments` of the parameter types that fit, the call of `function` from
`memory` with their Clight values (`Immediate.clight`) returns to the caller a value that the
final world relates to `result`, with the other conclusions of `GroundReturnAt`. Every world
relates the arguments to these values (`argumentsRelation_immediates`), and the casts to the
parameter types fix them (`argumentsCasted_of_calleeParametersReady`).
-/
theorem GroundReturnAt.immediates {program : CheckedProgram} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} {state : CertiLean.Runtime.State}
    {function : Clight.Function} {declaration : Decl .impure} {arguments : List Immediate}
    {result : CertiLean.Runtime.Value}
    (runs :
      GroundReturnAt program reserved allocation memory state function declaration
        (arguments.map Immediate.source) result)
    {directContext : Direct.Context} {locals : List ToClight.LocalBinding}
    (ready :
      List.Forall₂ (Closing.CalleeParameterReady directContext locals)
        declaration.params.toList function.parameters)
    (fits : ∀ argument ∈ arguments, argument.Fits)
    (typed : ParametersTyped declaration.params.toList (arguments.map Immediate.source))
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program (dispatcher program))
        (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal function) (arguments.map Immediate.clight)
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  runs _ caller callerLocals callerTemps continuation temporary
    (argumentsRelation_immediates allocation arguments fits)
    (argumentsCasted_of_calleeParametersReady ready typed
      (argumentsRelation_immediates allocation arguments fits))

/-- `GroundReadReturnFrom` with the Clight arguments constructed: `GroundReturnAt.immediates` at
the immediate arguments `arguments` of the parameter types. -/
theorem GroundReadReturnFrom.immediates {program : CheckedProgram} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State} {state : CertiLean.Runtime.State}
    {function : Clight.Function} {declaration : Decl .impure}
    {result : CertiLean.Runtime.Value}
    (runs :
      GroundReadReturnFrom program reserved allocation memory state function declaration result)
    {directContext : Direct.Context} {locals : List ToClight.LocalBinding}
    (ready :
      List.Forall₂ (Closing.CalleeParameterReady directContext locals)
        declaration.params.toList function.parameters)
    {arguments : List Immediate} (fits : ∀ argument ∈ arguments, argument.Fits)
    (typed : ParametersTyped declaration.params.toList (arguments.map Immediate.source))
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident) :
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program (dispatcher program))
        (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal function) (arguments.map Immediate.clight)
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type :=
  (runs _ typed).immediates ready fits typed caller callerLocals callerTemps continuation temporary

/-- The parameters of the declaration of an input whose `CalleeEntryReady` holds and none of whose
parameters has the void type (`nonvoid`) pass the entry check of the callee route
(`CalleeParameterReady`) for the parameters of its Clight function, in the lowering locals of its
parameters. -/
theorem Closing.Input.CalleeEntryReady.parametersReady {input : Closing.Input}
    (ready : input.CalleeEntryReady)
    (nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false) :
    ∃ locals, List.Forall₂ (Closing.CalleeParameterReady input.directContext locals)
      input.declaration.params.toList input.function.parameters := by
  obtain ⟨_, parameterState, _, parametersReady, _⟩ := ready.entry
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid nonvoid
  rw [keep] at parametersReady
  exact ⟨parameterState.locals, parametersReady⟩

/--
**The call of a function that returns a ground string static, from the initial memory, on
immediate arguments (claim level 1).**

Under `GroundStringInitialRuns` of a body that reads a ground string static and returns it, for
parameters of `declaration` that pass the entry check of the callee route for the parameters of
`function` (`CalleeParameterReady`, which `Closing.Input.CalleeEntryReady.parametersReady` gives)
and immediate arguments `arguments` of the parameter types that fit: the program has an initial
memory `memory`; the body returns the static of an entry of `pointers`, whose declaration among
`declarations` denotes a string of `strings`; in `memory` a valid block holds the bytes of a
ground string object of that string (`Global.BytesReadback`); and the call of `function` from
`memory` with the Clight values of the arguments (`Immediate.clight`) returns the pointer to that
block to the caller (`GroundReadReturnFrom.immediates`) in a final memory `finalMemory` whose
block still holds those bytes (`RunsKeepBytes` at `dispatcher_preservesReadOnlyBlocks`).
-/
theorem GroundStringInitialRuns.immediates {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (runs : GroundStringInitialRuns program declarations pointers strings function declaration
      code)
    {directContext : Direct.Context} {locals : List ToClight.LocalBinding}
    (ready :
      List.Forall₂ (Closing.CalleeParameterReady directContext locals)
        declaration.params.toList function.parameters)
    {arguments : List Immediate} (fits : ∀ argument ∈ arguments, argument.Fits)
    (typed : ParametersTyped declaration.params.toList (arguments.map Immediate.source))
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident) :
    ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ entry ∈ pointers, readReturn? code = some entry.1 ∧
        ∃ string, (entry.1, string) ∈ strings ∧
          (∃ static ∈ declarations, static.name = entry.1 ∧ stringLiteral? static = some string) ∧
          ∃ (object : ToClight.StringObject) (block : Block), object.isGround = true ∧
            object.data = string ∧ memory.validBlock block ∧
            Global.BytesReadback memory block object.bytes ∧
            ∃ finalMemory traces,
              ClightSemantics.Steps (clightModel program (dispatcher program))
                (Clight1FunctionEntry program (dispatcher program))
                (.calling (.internal function) (arguments.map Immediate.clight)
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary (.pointer block Offset.zero)) finalMemory) ∧
              Global.BytesReadback finalMemory block object.bytes := by
  obtain ⟨memory, initialized, address, allocation, text, ⟨-, -, -, -, related, values, -⟩, entry,
    member, returns, from_⟩ := runs
  obtain ⟨string, stringMember, literal, heap, object, ground, data, valid, readback, keep⟩ :=
    values entry member
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, -, -,
    valueRelated, -⟩ :=
    from_.immediates ready fits typed caller callerLocals callerTemps continuation temporary
  obtain ⟨-, resultEq⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
  have sameBlock :
      finalAllocation.embedding.toBlock (address entry.1) =
        allocation.embedding.toBlock (address entry.1) :=
    extended.toBlock_eq (related.heapAddressBelow heap)
  rw [resultEq, sameBlock] at steps
  exact ⟨memory, initialized, entry, member, returns, string, stringMember, literal, object, _,
    ground, data, valid, readback, finalMemory, traces, steps,
    keep _ (dispatcher_preservesReadOnlyBlocks program) _ _ traces rfl steps⟩

/--
**The call of a function whose body cases on a parameter and returns a ground static from the
selected arm, from a placing world, on immediate arguments (claim level 1).**

For the table `pointers` at the source addresses `address`, placed (`GroundStatics.Placed`) by the
world `allocation` in `memory` with the pointer blocks of the table reserved, a source state
`GroundStatics.initialSourceOf` of the objects `objects` in `AllocationStateRelation` with that
world, `GroundCallRefinesFrom` of the body `code` from that world, parameters of `declaration` that
pass the entry check of the callee route for the parameters of `function`
(`CalleeParameterReady`), immediate arguments `arguments` of the parameter types that fit, a body
that cases on the parameter at position `index` and in the arm selected for `tag` reads the static
`name` of the entry `(name, identifier)` of `pointers` and returns it (`casesReturn?`), an uncounted
object at the address of `name`, and an argument at position `index` with the tag `tag` in every
state: the call of `function` from `memory` with the Clight values of the arguments
(`Immediate.clight`) returns the pointer to the block of the address of `name` to the caller
(`GroundCallRefinesFrom.groundReturnAt_cases`, `GroundReturnAt.immediates`).
-/
theorem GroundCallRefinesFrom.casesImmediates {program : CheckedProgram}
    {pointers : List (Name × Clight.Ident)} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {memory : Memory.State} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (placed :
      (GroundStatics.mk pointers address).Placed program.input
        ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory)
    (related :
      AllocationStateRelation dispatcherIds
        ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
        (GroundStatics.initialSourceOf allocation.sourceNext objects) memory)
    (refines :
      GroundCallRefinesFrom program ⟨pointers, address⟩
        ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
        function declaration code)
    {directContext : Direct.Context} {locals : List ToClight.LocalBinding}
    (ready :
      List.Forall₂ (Closing.CalleeParameterReady directContext locals)
        declaration.params.toList function.parameters)
    {arguments : List Immediate} (fits : ∀ argument ∈ arguments, argument.Fits)
    (typed : ParametersTyped declaration.params.toList (arguments.map Immediate.source))
    {tag index : Nat} {name : Name}
    (returns : casesReturn? declaration.params.toList tag code = some (index, name))
    {identifier : Clight.Ident} (member : (name, identifier) ∈ pointers)
    (uncounted : (objects (address name)).header.references = .uncounted)
    {discriminant : Immediate} (argument : arguments[index]? = some discriminant)
    (tagged : ∀ state, discriminant.source.caseTag? state = some tag)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident) :
    ∃ finalMemory traces,
      ClightSemantics.Steps (clightModel program (dispatcher program))
        (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal function) (arguments.map Immediate.clight)
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary
            (.pointer (allocation.embedding.toBlock (address name)) Offset.zero))
          finalMemory) := by
  obtain ⟨_, _, _, below, _⟩ := placed (name, identifier) member
  have heap := GroundStatics.initialSourceOf_heap (objects := objects) below
  have sourceArgument : (arguments.map Immediate.source)[index]? = some discriminant.source := by
    rw [List.getElem?_map, argument]
    rfl
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, -, -,
    valueRelated, -⟩ :=
    (refines.groundReturnAt_cases (statics := ⟨pointers, address⟩) related typed returns member
      sourceArgument (tagged _) heap uncounted).immediates ready fits typed caller callerLocals
      callerTemps continuation temporary
  obtain ⟨-, resultEq⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
  have sameBlock :
      finalAllocation.embedding.toBlock (address name) =
        allocation.embedding.toBlock (address name) :=
    extended.toBlock_eq (related.heapAddressBelow heap)
  rw [resultEq, sameBlock] at steps
  exact ⟨finalMemory, traces, steps⟩

/--
**The call of a function whose body cases on a parameter and returns a constructor static from
the selected arm, from the initial memory, on immediate arguments (claim level 1).**

Under `GroundConstructorInitialRefines` of a body that, for the tag `tag`, cases on the parameter
at position `index` and in the arm selected for `tag` reads the static `name` of the entry
`(name, identifier)` of `pointers` and returns it (`casesReturn?`), for parameters of
`declaration` that pass the entry check of the callee route for the parameters of `function`
(`CalleeParameterReady`, which `Closing.Input.CalleeEntryReady.parametersReady` gives) and
immediate arguments `arguments` of the parameter types that fit, whose argument at position
`index` has the tag `tag` in every state: the program has an initial memory `memory`, and for some
source addresses of the names of `pointers`, world `allocation` and objects at the source
addresses, the source state `GroundStatics.initialSourceOf` of these objects is in
`AllocationStateRelation` with the world and `memory` (so the block of the address of `name`
represents its object), the object at the address of `name` is an uncounted constructor object
whose object fields are boxed scalars and that has no `size_t` field and no scalar byte, and the
call of `function` from `memory` with the Clight values of the arguments (`Immediate.clight`)
returns the pointer to the block of that address to the caller
(`GroundCallRefinesFrom.casesImmediates`).
-/
theorem GroundConstructorInitialRefines.casesImmediates {program : CheckedProgram}
    {pointers : List (Name × Clight.Ident)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : GroundConstructorInitialRefines program pointers function declaration code)
    {directContext : Direct.Context} {locals : List ToClight.LocalBinding}
    (ready :
      List.Forall₂ (Closing.CalleeParameterReady directContext locals)
        declaration.params.toList function.parameters)
    {arguments : List Immediate} (fits : ∀ argument ∈ arguments, argument.Fits)
    (typed : ParametersTyped declaration.params.toList (arguments.map Immediate.source))
    {tag index : Nat} {name : Name}
    (returns : casesReturn? declaration.params.toList tag code = some (index, name))
    {identifier : Clight.Ident} (member : (name, identifier) ∈ pointers)
    {discriminant : Immediate} (argument : arguments[index]? = some discriminant)
    (tagged : ∀ state, discriminant.source.caseTag? state = some tag)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident) :
    ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        AllocationStateRelation dispatcherIds
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
        (objects (address name)).header.references = .uncounted ∧
        (∃ payloads : List Nat, (objects (address name)).payload =
          .constructor (payloads.map CertiLean.Runtime.Value.tagged) [] []) ∧
        ∃ finalMemory traces,
          ClightSemantics.Steps (clightModel program (dispatcher program))
            (Clight1FunctionEntry program (dispatcher program))
            (.calling (.internal function) (arguments.map Immediate.clight)
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary
                (.pointer (allocation.embedding.toBlock (address name)) Offset.zero))
              finalMemory) := by
  obtain ⟨memory, initialized, address, allocation, objects, placed, -, -, -, related, values,
    from_⟩ := refines
  obtain ⟨uncounted, payloads⟩ := values (name, identifier) member
  exact ⟨memory, initialized, address, allocation, objects, related, uncounted, payloads,
    GroundCallRefinesFrom.casesImmediates placed related from_ ready fits typed returns member
      uncounted argument tagged caller callerLocals callerTemps continuation temporary⟩

end CertiLean.EndToEnd
