/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.StringWritable
public import CertiLean.EndToEnd.Closing.ArrayGroundInitial
public import CertiLean.EndToEnd.Closing.Ground.Literal

/-!
# The array route at string and constructor statics, at the initial memory

`ArrayGroundStringInitialRuns` runs a body of the array route from the world of the initial memory
when every ground static it reads is a string. A body that compares a `String` argument with closed
strings and returns closed constructor objects (`Option.some` of an enumeration value, say) reads
statics of both kinds. Its source state at the initial memory holds, at the address of each static,
either the ground string object of the static's string or the uncounted constructor object of its
constructor static, whose fields are boxed scalars or the addresses of closed terms. No such object
is an array, and the block of each string object holds a string
object of memory, so the source state satisfies the tie of the array route
(`Tactic.Certify.ArrayCall.RouteTie.initialSourceOf`) and the run needs no premise about the caller
world. As for `ArrayGroundStringInitialRuns`, the claim is a call refinement from that world, not
the startup of the whole program: every terminating source run of the body from typed arguments
gives a Clight run of the call from argument values related to them (`ArrayGroundCallRefinesFrom`).

* `GroundValueAt`: the object at the address of one static is a ground string of its declaration,
  with the bytes of a ground string object in its block, or the constructor object of the
  constructor static of its declaration (`constructorStatic?`, `constructorStaticObject`), at the
  addresses of the closed terms that its fields name. A constructor literal, whose fields are all
  boxed scalars, is the case `GroundValueAt.literal`.
* `GroundValueInitialWorld`: the world of the initial memory with these objects.
* `GroundValueInitialWorld.payload_ne`, `GroundValueInitialWorld.notArray`,
  `GroundValueInitialWorld.notThunk`, `GroundValueInitialWorld.strings`: no object below the
  frontier has a payload that no ground string and no constructor object has, so none is an array
  or a forced thunk, and the block of every string object holds a string object of memory.
* `GroundValueInitialWorld.writable`: every object below the frontier has its writable string
  bytes at the count of its header (`Tactic.Certify.StringCall.StringWritableObject`), since a
  ground string object is uncounted and a constructor object is no string.
* `ArrayGroundValueInitialRuns`: the run from the world of the initial memory and the source state
  `GroundStatics.initialSourceOf` of these objects.
* `ArrayGroundCallRefines.arrayGroundValueInitialRuns`: `ArrayGroundCallRefines` at the source
  addresses of such a world gives `ArrayGroundValueInitialRuns`.
* `GroundStringInitialWorld.groundValueInitialWorld` and
  `ArrayGroundStringInitialRuns.groundValueInitialRuns`: the world and the run at string statics
  are instances, with the ground string object of the text at every address.

## Scope

Every program, every table of string and constructor statics and every body: the theorems are not
about one example.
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
The object at the address of the static `entry` in the world `allocation` of `memory`: either the
declaration of its name among `declarations` denotes a string of `strings` (`stringLiteral?`), the
object is the ground string object of that string (`HeapObject.groundString`), and the block of the
address holds the bytes `StringObject.bytes` of a ground string object with that data, in `memory`
and at the end of every Clight run from it over a runtime whose external calls preserve the
read-only blocks (`RunsKeepBytes`); or the declaration of its name denotes a constructor static
(`constructorStatic?`) and the object is its constructor object at the source addresses `address`
of the closed terms (`constructorStaticObject`).
-/
def GroundValueAt (program : CheckedProgram) (declarations : List (Decl .impure))
    (strings : List (Name × String)) (memory : Memory.State) (address : Name → SourceAddress)
    (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
    (entry : Name × Clight.Ident) : Prop :=
  (∃ string, (entry.1, string) ∈ strings ∧
      (∃ static ∈ declarations, static.name = entry.1 ∧ stringLiteral? static = some string) ∧
      objects (address entry.1) = CertiLean.Runtime.HeapObject.groundString string ∧
      ∃ object : ToClight.StringObject, object.isGround = true ∧ object.data = string ∧
        memory.validBlock (allocation.embedding.toBlock (address entry.1)) ∧
        Global.BytesReadback memory (allocation.embedding.toBlock (address entry.1))
          object.bytes ∧
        RunsKeepBytes program memory (allocation.embedding.toBlock (address entry.1))
          object.bytes) ∨
    ∃ static ∈ declarations, static.name = entry.1 ∧
      ∃ tag fields, constructorStatic? static = some (tag, fields) ∧
        objects (address entry.1) = constructorStaticObject address tag fields

/-- The object at the address of the static `entry` is that of a constructor static
(`GroundValueAt`) when the declaration of its name denotes a constructor literal
(`constructorLiteral?`) and the object is its constructor object (`constructorLiteralObject`): the
constructor static whose fields are the boxed scalars of the payloads
(`constructorLiteral?_eq_some`, `constructorStaticObject_scalar`). -/
theorem GroundValueAt.literal {program : CheckedProgram} {declarations : List (Decl .impure)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    {entry : Name × Clight.Ident} {static : Decl .impure} (member : static ∈ declarations)
    (name : static.name = entry.1) {tag : Nat} {payloads : List Nat}
    (literal : constructorLiteral? static = some (tag, payloads))
    (object : objects (address entry.1) = constructorLiteralObject tag payloads) :
    GroundValueAt program declarations strings memory address allocation objects entry :=
  Or.inr ⟨static, member, name, tag, payloads.map .scalar, constructorLiteral?_eq_some.mp literal,
    object.trans (constructorStaticObject_scalar address tag payloads).symm⟩

/--
The facts of the world of the initial memory `memory` with the objects `objects` of string and
constructor statics: at the source addresses `address` and the world `allocation`, the table
`pointers` is placed in `memory` with its pointer blocks as the reserved set
(`GroundStatics.Placed`), the pointer blocks are valid blocks of `memory`, the world avoids them
and its frontier is that of `memory`, the source state `GroundStatics.initialSourceOf` of the
objects is in `AllocationStateRelation` with the world and `memory`, the object at the address of
every name of `pointers` is that of a string or a constructor static (`GroundValueAt`), and every
source address below the frontier of the world is the address of a name of `pointers`.
-/
def GroundValueInitialWorld (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (memory : Memory.State) (address : Name → SourceAddress) (allocation : BlockAllocation)
    (objects : SourceAddress → CertiLean.Runtime.HeapObject) : Prop :=
  (GroundStatics.mk pointers address).Placed program.input
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory ∧
    (∀ block, (GroundStatics.mk pointers address).PointerBlock program.input block →
      memory.validBlock block) ∧
    allocation.embedding.Avoids ((GroundStatics.mk pointers address).PointerBlock program.input) ∧
    allocation.targetNext = memory.nextBlock ∧
    AllocationStateRelation dispatcherIds
      ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
    (∀ entry ∈ pointers,
      GroundValueAt program declarations strings memory address allocation objects entry) ∧
    ∀ source, source < allocation.sourceNext → ∃ entry ∈ pointers, address entry.1 = source

/-- The initial world with statics is one at every table of digits. -/
theorem GroundValueInitialWorld.withDigits {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) (digits : DigitTable) :
    GroundValueInitialWorld program declarations pointers strings memory address
      (allocation.withDigits digits) objects :=
  ⟨world.1, world.2.1, world.2.2.1, world.2.2.2.1, world.2.2.2.2.1.withDigits digits,
    world.2.2.2.2.2⟩

/-- In the world `GroundValueInitialWorld` no object below the frontier has the payload `payload`
when neither a ground string object nor a constructor object of a constructor static has it: each
object below the frontier is the object of a static, a ground string or a constructor object. -/
theorem GroundValueInitialWorld.payload_ne {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) {payload : CertiLean.Runtime.Payload}
    (string : ∀ text, (CertiLean.Runtime.HeapObject.groundString text).payload ≠ payload)
    (constructor : ∀ tag fields, (constructorStaticObject address tag fields).payload ≠ payload) :
    ∀ source, source < allocation.sourceNext → (objects source).payload ≠ payload := by
  intro source below
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  rcases world.2.2.2.2.2.1 entry member with
    ⟨text, -, -, heap, -⟩ | ⟨static, -, -, tag, fields, -, heap⟩
  · exact heap ▸ string text
  · exact heap ▸ constructor tag fields

/-- In the world `GroundValueInitialWorld` no object below the frontier is an array: each is the
object of a static, a ground string or a constructor object. -/
theorem GroundValueInitialWorld.notArray {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ∀ source, source < allocation.sourceNext → ∀ size capacity elements,
      (objects source).payload ≠ .array size capacity elements :=
  fun source below _ _ _ =>
    world.payload_ne (fun _ same => by cases same) (fun _ _ same => by cases same) source below

/-- In the world `GroundValueInitialWorld` no object below the frontier is a forced thunk: each is
the object of a static, a ground string or a constructor object. -/
theorem GroundValueInitialWorld.notThunk {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ∀ source, source < allocation.sourceNext → ∀ value closure,
      (objects source).payload ≠ .thunk (some value) closure :=
  fun source below _ _ =>
    world.payload_ne (fun _ same => by cases same) (fun _ _ same => by cases same) source below

/-- **The string objects of the world of the initial memory with string and constructor
statics.** In the world `GroundValueInitialWorld`, the block of every source address below the
frontier whose object has a string payload with the bytes `bytes` holds a string object
(`stringRep`) of a string whose UTF-8 bytes and terminator are `bytes`: the object is that of a
string static, whose block holds the bytes of a ground string object of its string
(`ToClight.StringObject.stringRep_holds`); a constructor object has no string payload. -/
theorem GroundValueInitialWorld.strings {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ∀ source, source < allocation.sourceNext → ∀ size capacity length bytes,
      (objects source).payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        stringRep.holds memory text (.pointer (allocation.embedding source) Offset.zero) := by
  intro source below size capacity length bytes payload
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  rcases world.2.2.2.2.2.1 entry member with
    ⟨string, -, -, heap, object, ground, data, -, readback, -⟩ |
      ⟨static, -, -, tag, fields, -, heap⟩
  · rw [heap] at payload
    cases payload
    refine ⟨string, rfl, ?_⟩
    rw [← data]
    exact ToClight.StringObject.stringRep_holds ground readback
  · rw [heap] at payload
    cases payload

/-- **The writable string bytes of the world of the initial memory with string and constructor
statics.** In the world `GroundValueInitialWorld`, every object below the frontier has its writable
string bytes at the count of its header: a ground string object is uncounted, and a constructor
object has no string payload. -/
theorem GroundValueInitialWorld.writable {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects) :
    ∀ source, source < allocation.sourceNext →
      Tactic.Certify.StringCall.StringWritableObject (·.header.references) (objects source) memory
        (allocation.embedding source) := by
  intro source below size capacity length bytes payload single
  obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
  rcases world.2.2.2.2.2.1 entry member with
    ⟨string, -, -, heap, -⟩ | ⟨static, -, -, tag, fields, -, heap⟩
  · obtain ⟨n, same⟩ := single
    rw [heap] at same
    first
      | cases same
      | simp [CertiLean.Runtime.HeapObject.groundString,
          CertiLean.Runtime.HeapObject.withReferences] at same
  · rw [heap] at payload
    cases payload

/--
The run of a body with `Array` calls that reads string and constructor statics, at the initial
memory of the program: `program` has an initial memory `memory`, and for some source addresses
`address` of the names of `pointers`, world `allocation` and objects `objects` the facts of the
world of the initial memory with these objects hold (`GroundValueInitialWorld`), and the Clight
function `function` runs the body `code` of `declaration` over the ground statics at those
addresses with the `Array` calls from that world, with the pointer blocks of the table as the
reserved set, and the source state `GroundStatics.initialSourceOf` of those objects
(`ArrayGroundCallRefinesFrom`): no premise about the caller world is left.
-/
def ArrayGroundValueInitialRuns (program : CheckedProgram) (declarations : List (Decl .impure))
    (pointers : List (Name × Clight.Ident)) (strings : List (Name × String))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      GroundValueInitialWorld program declarations pointers strings memory address allocation
          objects ∧
        ArrayGroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          (GroundStatics.initialSourceOf allocation.sourceNext objects) function declaration code

/-- **The run at the initial memory with string and constructor statics.**
`ArrayGroundCallRefines` at the source addresses `address` of a world `allocation` of the initial
memory `memory` (`GroundValueInitialWorld`) gives `ArrayGroundValueInitialRuns`: the source state
`GroundStatics.initialSourceOf` of the objects holds no array, and the block of each of its string
objects holds a string object of memory (`GroundValueInitialWorld.notArray`,
`GroundValueInitialWorld.strings`), and none is a forced thunk (`GroundValueInitialWorld.notThunk`),
so it satisfies the tie of the array route in that world
(`RouteTie.initialSourceOf`). -/
theorem ArrayGroundCallRefines.arrayGroundValueInitialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (initialized : Global.initialMemory program.input = some memory)
    (world : GroundValueInitialWorld program declarations pointers strings memory address
      allocation objects)
    (refines : ArrayGroundCallRefines program ⟨pointers, address⟩ function declaration code) :
    ArrayGroundValueInitialRuns program declarations pointers strings function declaration
      code :=
  ⟨memory, initialized, address, allocation, objects, world,
    refines.from_placed world.2.1 world.1 world.2.2.2.2.1
      (Tactic.Certify.ArrayCall.RouteTie.initialSourceOf world.notArray world.strings
        world.notThunk)⟩

/-- The world of the initial memory with the values of string statics
(`GroundStringInitialWorld`) is a world with string and constructor statics
(`GroundValueInitialWorld`) whose object at every address is the ground string object of the text
there: every static takes the string case of `GroundValueAt`. -/
theorem GroundStringInitialWorld.groundValueInitialWorld {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {memory : Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {text : SourceAddress → String}
    (world : GroundStringInitialWorld program declarations pointers strings memory address
      allocation text) :
    GroundValueInitialWorld program declarations pointers strings memory address allocation
      fun source => CertiLean.Runtime.HeapObject.groundString (text source) := by
  obtain ⟨placed, valid, avoids, frontier, relation, entries, onto⟩ := world
  refine ⟨placed, valid, avoids, frontier, relation, fun entry member => ?_, onto⟩
  obtain ⟨string, stringMember, literal, heap, rest⟩ := entries entry member
  by_cases below : address entry.1 < allocation.sourceNext
  · exact Or.inl ⟨string, stringMember, literal,
      Option.some.inj ((GroundStatics.initialSource_heap below).symm.trans heap), rest⟩
  · simp only [GroundStatics.initialSource, GroundStatics.initialSourceOf, below, ↓reduceIte,
      reduceCtorEq] at heap

/-- The run at string statics (`ArrayGroundStringInitialRuns`) is the run at string and
constructor statics (`ArrayGroundValueInitialRuns`) whose object at every address is the ground
string object of the text there (`GroundStringInitialWorld.groundValueInitialWorld`). -/
theorem ArrayGroundStringInitialRuns.groundValueInitialRuns {program : CheckedProgram}
    {declarations : List (Decl .impure)} {pointers : List (Name × Clight.Ident)}
    {strings : List (Name × String)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (runs : ArrayGroundStringInitialRuns program declarations pointers strings function
      declaration code) :
    ArrayGroundValueInitialRuns program declarations pointers strings function declaration
      code := by
  obtain ⟨memory, initialized, address, allocation, text, world, runs⟩ := runs
  exact ⟨memory, initialized, address, allocation, _, world.groundValueInitialWorld, runs⟩

end CertiLean.EndToEnd
