/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.String
public import CertiLean.Contract.Rows.StringSize
public import CertiLean.Contract.String.Byte
public import CertiLean.Contract.String.ByteSize
public import CertiLean.Contract.String.DecEq
public import CertiLean.Contract.String.Get
public import CertiLean.Contract.String.Memcmp
public import CertiLean.Contract.String.Position
public import CertiLean.Simulation.Concrete.Call.External
public import CertiLean.Simulation.Concrete.Data.LetCall
public import CertiLean.Simulation.Contract.Route

/-!
# The calls of the `String` operations of the table as external call runs

The block-world relation `AllocationStateRelation` says nothing of the string objects of the
source heap. `StringTie` is their tie: every string object of the heap, with the bytes `bytes`, is
at the block of its address a string object of memory (`Source.Claim.stringRep`) of a string whose
UTF-8 bytes followed by the terminator are `bytes`. It is the invariant `good` of
`ExternalCallRunAt` at the call of `lean_string_utf8_byte_size`.

* `size_sub_one_eq`: the size of a tied string object less one is the UTF-8 size of its string.
* `stringRep_holds_ofAgreesAt`: a string object of a block is one of every memory that agrees at
  the block.
* `StringTie.preserveTarget`, `StringTie.write`, `StringTie.heap`, `StringTie.freeList`,
  `StringTie.allocateConstructor`: the tie survives every memory that
  preserves the existing blocks, the write of a source local with the assignment of a local block,
  a change of the state that keeps its heap, the release of the local blocks at a return and the
  allocation of a constructor object, as `ArrayTie` does; `StringTie.keeps`: these are the laws of
  `TieKeeps`, so the tie goes beside the array tie (`TieKeeps.and`).
* `StringTie.replace`: the tie survives the replacement of an object by one that, if it is a string,
  is a string object of the memory at its block, in a memory that agrees outside that block;
  `StringTie.replaceObject`, `StringTie.allocate`: the replacement of an object by one that is no
  string (the store of `lean_array_push`), and the allocation of an object that is no string, in a
  memory that preserves the existing blocks (`lean_mk_empty_array_with_capacity`).
* `MeasureStep measure`: a source step of a string measure `measure`: on a string object of size
  `size` with the bytes `bytes`, the state kept, and for every string whose UTF-8 bytes and
  terminator are the `size` bytes `bytes`, its measure is below `2 ^ 63` and the result is its
  tagged measure; `byteSize_measureStep` and `length_measureStep`: the steps of
  `String.utf8ByteSize` and `String.length` are such steps.
* `measureExternal_callRunAt`: **the external call step of a string measure.** At every runtime
  that includes the contract `Contract.stringMeasureEntry name measure`, every `MeasureStep
  measure` has an `ExternalCallRunAt good` of the C function `name` at every invariant `good` of
  the world that gives the string tie: the call returns the boxed measure, in the same memory and
  the same world (at `lean_string_utf8_byte_size` and `lean_string_length`).
* `decEqExternal_callRunAt`: **the external call step of `String.decEq`.** At every runtime that
  includes the contract of `lean_string_dec_eq`, every source step of `String.decEq`
  (`Source.Model.ArrayOp.Step .decEq`: on two string objects, the `UInt8` 1 when their bytes are
  equal and 0 otherwise, the state kept) has an `ExternalCallRunAt good` of `lean_string_dec_eq`
  at every invariant `good` of the world that gives the string tie: the call returns the C
  `uint8_t` 1 when the two strings are equal and 0 otherwise, in the same memory and the same
  world.
* `memcmpExternal_callRunAt`: **the external call step of a comparison of string slices.** At
  every runtime that includes the contract `Contract.stringMemcmpEntry symbol code`, every source
  call on two string objects of `text` and `text'`, tagged positions `i`, `j` and a tagged length
  `n` below `2 ^ 63` whose slices fit in the strings, which keeps the state and returns the
  `UInt8` `sourceCode` of `memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n`, has an `ExternalCallRunAt
  good` of `symbol` at every invariant `good` of the world that gives the string tie, when `code`
  is `sourceCode` as a `uint32_t`: the call returns that code, in the same memory and the same
  world (the steps of `memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`,
  `Source.Model.ArrayOp.MemcmpStep`).
* `stringReadExternal_callRunAt`: **the external call step of a read of a string.** At every
  runtime that includes the contract `Contract.stringReadEntry symbol resultType read` of a read
  of a string at a position, every source call on a string object of `text` and a tagged position
  `n < 2 ^ 63` at which `read text n` is a C value, which keeps the state and returns a result
  related to that value, has an `ExternalCallRunAt good` of `symbol` on the string and the position
  at every invariant `good` of the world that gives the string tie: the call returns that value, in
  the same memory and the same world. It is the call step of `String.Pos.Raw.get`
  (`Source.Model.ArrayOp.Step .utf8Get`: at a valid position of `text` or at or past its end, the
  `UInt32` code point of `String.Pos.Raw.get text ⟨n⟩`, returned as a `uint32_t` by
  `lean_string_utf8_get`), of `String.getUTF8Byte`
  (`Source.Model.ArrayOp.Step .utf8Byte`: at a position before the end of `text`, the `UInt8` byte
  `text.getUTF8Byte ⟨n⟩ _`, returned as a `uint8_t` by `lean_string_get_byte_fast`), of
  `String.decodeChar` (`Source.Model.ArrayOp.Step .decodeChar`: at a position where
  `ByteArray.utf8DecodeChar?` decodes a character, the `UInt32` code point of
  `text.decodeChar n _`, returned as a `uint32_t` by `lean_string_utf8_get_fast`), of
  `String.Pos.next` (`Source.Model.ArrayOp.Step .posNext`: at a position of `text` that is not
  its end, the tagged byte index of the next position, returned as a boxed scalar by
  `lean_string_utf8_next_fast`), of `String.Pos.Raw.atEnd`
  (`Source.Model.ArrayOp.Step .atEnd`: at every byte index, `String.Pos.Raw.atEnd text ⟨n⟩` as a
  `uint8_t`, returned by `lean_string_utf8_at_end`), of `String.Pos.Raw.next'`
  (`Source.Model.ArrayOp.Step .rawNextFast`: at a valid position of `text` before its end, the
  tagged byte index of `String.Pos.Raw.next' text ⟨n⟩ _`, returned as a boxed scalar by
  `lean_string_utf8_next_fast`) and of `String.Pos.Raw.get'`
  (`Source.Model.ArrayOp.Step .rawGetFast`: at a valid position of `text` before its end, the
  `UInt32` code point of `String.Pos.Raw.get' text ⟨n⟩ _`, returned as a `uint32_t` by
  `lean_string_utf8_get_fast`).
* `positionExternal_callRunAt`: the step under `stringReadExternal_callRunAt`: a call on a
  string object of the heap and a tagged position that keeps the state has an
  `ExternalCallRunAt good` of every external function that the runtime calls on every string
  object of the same string and the scalar object of the position, with a related result and the
  memory unchanged.
* `stringPositionExternal_callRunAt`: **the external call step of a position operation `op`.**
  `stringReadExternal_callRunAt` at the contract `Contract.stringPositionEntry symbol op` of the C
  function of `op`, the member `Contract.stringPositionRead op` of the family (once for
  `String.Pos.Raw.next`, `lean_string_utf8_next`, and `String.Pos.Raw.prev`,
  `lean_string_utf8_prev`) on the arguments of `String.Pos.Raw.get` whose result position
  `op text ⟨n⟩` is below `2 ^ 63` (the source steps `Source.Model.ArrayOp.Step .utf8Next` and
  `.utf8Prev`): the call returns that result position boxed, in the same memory and the same
  world.

## Scope

For every program, every runtime that includes the contracts and every string of the heap tied by
`StringTie`. The array route of `certilean` lowers the calls of `String.utf8ByteSize`,
`String.decEq`, `String.Pos.Raw.get` and `String.Pos.Raw.next` by them
(`Tactic.Certify.ArrayCall.callee_callRunAt`, under `RouteTie`).
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.StringCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep stringObjectRep)

/-- **The string tie.** Every string object of the source heap of `state` with the bytes `bytes`
is, at the block of its address in the world `allocation`, a string object of `memory`
(`ObjectReading.strings`: `stringRep` when no other reading is named) of a string whose UTF-8 bytes
and terminator are `bytes` (`CertiLean.Runtime.stringRuntimeBytes`). -/
def StringTie [ObjectReading] (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  ∀ address object size capacity length bytes, state.heap address = some object →
    object.payload = .string size capacity length bytes →
    ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
      ObjectReading.strings.holds memory text (.pointer (allocation.embedding address) Offset.zero)

/-- A string object of a block is one of every memory that agrees with `memory` at the block. -/
theorem stringRep_holds_ofAgreesAt [ObjectReading] {memory later : Memory.State} {block : Block}
    {text : String} (holds : ObjectReading.strings.holds memory text (.pointer block Offset.zero))
    (agreement : memory.AgreesAt later block) :
    ObjectReading.strings.holds later text (.pointer block Offset.zero) :=
  ObjectReading.transfer (fun _ _ _ => (agreement.load _ _).symm) (agreement.loadBytes _ _).symm
    holds

/-- The tie of a heap related to `memory` survives every memory `later` that preserves the
existing blocks of `memory`, in every world that extends `allocation`. -/
theorem StringTie.preserveTarget [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : StringTie allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    StringTie laterAllocation state later := by
  intro address object size capacity length bytes found payload
  obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes found payload
  refine ⟨text, encoded, ?_⟩
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact Tactic.Header.StringSize.stringRep_holds_preserved preservation
    (relation.heapBlockValid found) holds

/-- The tie survives the write of a source local with the assignment of a local block of the
generated function: the write keeps the heap, and the block of an allocated source address is not
a local block, so the assignment keeps it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem StringTie.write [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value} {identifier : Clight.Ident}
    {block : Block} {localType assignedType : Clight.CType} {offset : Offset}
    {bitfield : Bitfield} {assigned : Value}
    (tie : StringTie allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    StringTie allocation (state.write fvarId value) laterMemory := by
  intro address object size capacity length bytes finalLookup payload
  have found := finalLookup
  rw [CertiLean.Runtime.State.write_heap] at found
  obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes found payload
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved finalLookup
      (by rw [equal]; exact laterRelation.localBlock lookup)
  exact ⟨text, encoded, stringRep_holds_ofAgreesAt holds
    (Memory.assignLocation_agreesAt_of_ne different assignment)⟩

/-- The tie reads the source state only through its heap. -/
theorem StringTie.heap [ObjectReading] {allocation : BlockAllocation}
    {state later : CertiLean.Runtime.State}
    {memory : Memory.State} (tie : StringTie allocation state memory)
    (same : later.heap = state.heap) : StringTie allocation later memory :=
  fun address object size capacity length bytes found =>
    tie address object size capacity length bytes (same ▸ found)

/-- The tie survives the release of blocks of `reserved` (`Memory.State.freeList`) at a source heap
related to the released memory, whose world avoids `reserved`: the release of the local blocks of
a generated function at its return. -/
theorem StringTie.freeList [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    StringTie allocation state freed := by
  intro address object size capacity length bytes found payload
  obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes found payload
  exact ⟨text, encoded, stringRep_holds_ofAgreesAt holds (memory.freeList_agreesAt_of_blocks_ne
    (fun range member equal => relation.avoidsReserved address (relation.heapAddressBelow found)
      (by rw [equal]; exact freedReserved range member)) freedEquation)⟩

/-- The tie survives the allocation of a constructor object and the write of a source local, at
every later world and every memory that keeps the block of each allocated source address
(`agrees`): the new object holds a constructor payload, which is no string, and every older string
keeps its block and its memory. -/
theorem StringTie.allocateConstructor [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List CertiLean.Runtime.Value}
    {fvarId : Lean.FVarId} {value : CertiLean.Runtime.Value}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address)) :
    StringTie laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
      laterMemory := by
  intro address object size capacity length bytes found payload
  by_cases fresh : address = state.next
  · subst fresh
    have allocated :
        (state.allocateConstructor info fields).1.heap state.next = some object := found
    rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
    cases allocated
    simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
  · have old : state.heap address = some object :=
      (CertiLean.Runtime.State.allocate_preserves_lookup state
        (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
        fresh).symm.trans found
    obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes old payload
    refine ⟨text, encoded, ?_⟩
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact stringRep_holds_ofAgreesAt holds (agrees old)

/-- **The string tie survives the replacement of a heap object.** At a source heap related to
`memory`, the replacement of the object `o` at `a` by `replacement` keeps the string tie in every
memory `later` that agrees with `memory` at every block other than that of `a` (`agree`), when
`replacement`, if it is a string with the bytes `bytes`, is a string object of `later` at the block
of `a` of a string whose UTF-8 bytes and terminator are `bytes` (`held`): every other string keeps
its block, apart from that of `a` by the injectivity of the world below `next`. -/
theorem StringTie.replace [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o replacement : CertiLean.Runtime.HeapObject}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block)
    (held :
      ∀ size capacity length bytes, replacement.payload = .string size capacity length bytes →
        ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
          ObjectReading.strings.holds later text (.pointer (allocation.embedding a) Offset.zero)) :
    StringTie allocation (state.replaceObject a replacement) later := by
  intro address object size capacity length bytes found' payload'
  by_cases here : address = a
  · subst here
    dsimp only [CertiLean.Runtime.State.replaceObject] at found'
    rw [CertiLean.Runtime.Heap.insert_self] at found'
    cases found'
    exact held size capacity length bytes payload'
  · have old : state.heap address = some object := by
      dsimp only [CertiLean.Runtime.State.replaceObject] at found'
      rwa [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found'
    obtain ⟨text, encoded, holds⟩ := tie address object size capacity length bytes old payload'
    exact ⟨text, encoded, stringRep_holds_ofAgreesAt holds (agree _ fun same => here
      (allocation.embedding.injective_below (relation.heapAddressBelow old)
        (relation.heapAddressBelow found) same))⟩

/-- The tie survives the replacement of the object at a source address `a` by one with a payload
that is no string, in every memory that agrees with `memory` at every block other than that of
`a` (the store of `lean_array_push` into its array): `StringTie.replace`. -/
theorem StringTie.replaceObject [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {payload : CertiLean.Runtime.Payload}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (found : state.heap a = some o)
    (notString : ∀ size capacity length bytes, payload ≠ .string size capacity length bytes)
    (agree : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt later block) :
    StringTie allocation (state.replaceObject a { o with payload := payload }) later :=
  tie.replace relation found agree fun size capacity length bytes same =>
    absurd same (notString size capacity length bytes)

/-- The tie survives the allocation of an object whose payload is no string, in every memory that
preserves the existing blocks of `memory` and every world that extends `allocation` (the
allocation of `lean_mk_empty_array_with_capacity`): the new object is no string, and every older
string keeps its block (`StringTie.preserveTarget`). -/
theorem StringTie.allocate [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State}
    {object : CertiLean.Runtime.HeapObject}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (notString :
      ∀ size capacity length bytes, object.payload ≠ .string size capacity length bytes) :
    StringTie laterAllocation (state.allocate object).1 later := by
  intro address object' size capacity length bytes found payload
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    exact absurd payload (notString size capacity length bytes)
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact tie.preserveTarget relation preservation extension address object' size capacity length
      bytes found payload

/-- The tie survives the allocation of a fresh string object of `text`
(`HeapObject.initialString text`), in every memory that preserves the existing blocks of `memory`
and every world that extends `allocation` and maps the new address to a block that holds a string
object of `text` in the later memory (the allocation of `lean_string_utf8_extract_fast`): the new
object is that string, and every older string keeps its block (`StringTie.preserveTarget`). -/
theorem StringTie.allocateString [ObjectReading] {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State} {text : String}
    {block : Block}
    (tie : StringTie allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preservation : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation)
    (mapped : laterAllocation.embedding allocation.sourceNext = block)
    (holds : stringRep.holds later text (.pointer block Offset.zero)) :
    StringTie laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialString text)).1 later := by
  intro address object' size capacity length bytes found payload
  by_cases fresh : address = state.next
  · subst fresh
    rw [CertiLean.Runtime.State.allocate_lookup] at found
    cases found
    simp only [CertiLean.Runtime.HeapObject.initialString] at payload
    injection payload with _ _ _ encoded
    refine ⟨text, encoded, ?_⟩
    rw [relation.sourceNext_eq, mapped]
    exact ObjectReading.ofRep holds
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at found
    exact tie.preserveTarget relation preservation extension address object' size capacity length
      bytes found payload

/-- A string object of size `size` whose bytes are the UTF-8 bytes of `text` and the terminator
has `size - 1 = text.utf8ByteSize`. -/
theorem size_sub_one_eq {text : String} {size : Nat} {bytes : List UInt8}
    (encoded : CertiLean.Runtime.stringRuntimeBytes text = bytes) (sized : bytes.length = size) :
    size - 1 = text.utf8ByteSize := by
  rw [← sized, ← encoded, CertiLean.Runtime.stringRuntimeBytes_length, Nat.add_sub_cancel]

/-- **A source step of the string measure `measure`** on `arguments` from `state` to
`finalState`: the one argument is a string object of size `size` with the bytes `bytes`, the state
is kept, and for every string `text` whose UTF-8 bytes and terminator are `bytes`, `size` of them,
`measure text < 2 ^ 63` and the result is the tagged `measure text`. -/
def MeasureStep (measure : String → Nat) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∃ a o size capacity length bytes, arguments = [.heap a] ∧ state.heap a = some o ∧
    o.payload = .string size capacity length bytes ∧ finalState = state ∧
    ∀ text, CertiLean.Runtime.stringRuntimeBytes text = bytes → bytes.length = size →
      measure text < Source.Model.bound ∧ result = .tagged (measure text)

/-- Every source step of `String.utf8ByteSize` is a step of the measure `String.utf8ByteSize`. -/
theorem byteSize_measureStep {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.ArrayOp.Step .utf8ByteSize arguments state finalState result) :
    MeasureStep String.utf8ByteSize arguments state finalState result := by
  obtain ⟨a, o, size, capacity, length, bytes, rfl, found, payload, small, rfl, rfl⟩ := step
  refine ⟨a, o, size, capacity, length, bytes, rfl, found, payload, rfl,
    fun text encoded sized => ?_⟩
  rw [← size_sub_one_eq encoded sized]
  exact ⟨small, rfl⟩

/-- Every source step of `String.length` is a step of the measure `String.length`. -/
theorem length_measureStep {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.ArrayOp.Step .length arguments state finalState result) :
    MeasureStep String.length arguments state finalState result := by
  obtain ⟨a, o, size, capacity, length, bytes, text, rfl, found, payload, encoded, small, rfl,
    rfl⟩ := step
  refine ⟨a, o, size, capacity, length, bytes, rfl, found, payload, rfl, fun text' encoded' _ => ?_⟩
  obtain rfl : text' = text :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp (encoded'.trans encoded.symm)
  exact ⟨small, rfl⟩

/-- **The external call step of a string measure.** At every runtime that includes the contract
`Contract.stringMeasureEntry name measure` (`ContractLayer.IncludesOf`), every source step of the
measure `measure` (`MeasureStep`) on `arguments` from `state` to `finalState` with a result that
satisfies `resultTyped` has an `ExternalCallRunAt good` of the C function `name` on `arguments`, at
every list of parameter types and every invariant `good` of the world that gives the string tie
(`strings`; `StringTie` itself, or `RouteTie`): from every memory related to `state` in a world
of `good`, the runtime call returns the boxed measure, related to the result, in the same memory
and the same world. -/
theorem measureExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    {name : String} {measure : String → Nat}
    (includes : ContractLayer.IncludesOf [Contract.stringMeasureEntry name measure] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : MeasureStep measure arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.stringMeasureEntry name measure).external parameterTypes resultTyped arguments
      state finalState result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨a, o, size, capacity, length, bytes, rfl, found, payload, rfl, reads⟩ := step
  obtain ⟨target, rfl, pointer⟩ : ∃ target, argumentValues = [target] ∧
      allocation.ValueRelation (.heap a) target := by
    cases related with
    | cons head rest => cases rest; exact ⟨_, rfl, head⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨text, encoded, holds⟩ := strings tie a o size capacity length bytes found payload
  have objectValid := relation.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at objectValid
  obtain ⟨small, rfl⟩ := reads text encoded objectValid.2.2.2.2.2
  exact ⟨_, _, memory, allocation, includes.exact (List.mem_singleton_self _)
    ⟨_, text, rfl, ObjectReading.object holds, small, rfl, rfl⟩,
      BlockAllocation.Extends.refl allocation,
    Memory.State.PreservesReservedBlocks.refl _ _, relation, tie,
    ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact small), trivial⟩, typed⟩

/-- **The external call step of `String.decEq`.** At every runtime that includes the contract of
`lean_string_dec_eq` (`ContractLayer.IncludesOf`), every source step of `String.decEq` on
`arguments` from `state` to `finalState` with a result that satisfies `resultTyped` has an
`ExternalCallRunAt good` of `lean_string_dec_eq` on `arguments`, at every list of parameter types
and every invariant `good` of the world that gives the string tie (`strings`; `StringTie` itself,
or `RouteTie`): from every memory related to `state` in a world of `good`, the runtime call
returns the C `uint8_t` 1 when the two strings are equal and 0 otherwise, related to the result,
in the same memory and the same world. -/
theorem decEqExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    (includes : ContractLayer.IncludesOf [Contract.stringDecEqEntry] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.ArrayOp.Step .decEq arguments state finalState result)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      Contract.stringDecEqEntry.external parameterTypes resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨a, b, o, o', size, capacity, length, bytes, size', capacity', length', bytes', rfl,
    found, payload, found', payload', rfl, rfl⟩ := step
  obtain ⟨target, target', rfl, pointer, pointer'⟩ : ∃ target target',
      argumentValues = [target, target'] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation (.heap b) target' := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons head' rest' => cases rest'; exact ⟨_, _, rfl, head, head'⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer'
  obtain ⟨text, encoded, holds⟩ := strings tie a o size capacity length bytes found payload
  obtain ⟨text', encoded', holds'⟩ := strings tie b o' size' capacity' length' bytes' found' payload'
  have same : bytes = bytes' ↔ text = text' := by
    rw [← encoded, ← encoded', CertiLean.Runtime.stringRuntimeBytes_inj]
  have value : (if text = text' then (1 : UInt32) else 0) =
      (if bytes = bytes' then (1 : UInt8) else 0).toUInt32 := by
    by_cases equal : text = text'
    · rw [ite_eq_left equal, ite_eq_left (same.mpr equal)]
      rfl
    · rw [ite_eq_right equal, ite_eq_right (mt same.mp equal)]
      rfl
  refine ⟨_, _, memory, allocation, includes.exact (List.mem_singleton_self _)
    ⟨_, _, text, text', rfl, ObjectReading.object holds, ObjectReading.object holds', rfl, rfl⟩,
      BlockAllocation.Extends.refl allocation,
    Memory.State.PreservesReservedBlocks.refl _ _, relation, tie, ⟨?_, trivial⟩, typed⟩
  rw [value]
  exact .uint8 _

/-- **The external call step of a comparison of string slices.** At every runtime that includes
the contract `Contract.stringMemcmpEntry symbol code` (`ContractLayer.IncludesOf`;
`Contract.stringMemcmpEqEntry`, `Contract.stringMemcmpLtEntry` and
`Contract.stringMemcmpCompareEntry` for `memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`), every
source call on two string objects of the heap whose bytes are those of `text` and `text'`
(`encoded`, `encoded'`), tagged positions `i`, `j` and a tagged length `n` below `2 ^ 63` whose
slices fit in the strings (`left`, `right`), which keeps the state and returns the `UInt8`
`sourceCode` of `memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n` (with `resultTyped` of it), has an
`ExternalCallRunAt good` of `symbol`, at every list of parameter types and every invariant `good`
of the world that gives the string tie (`strings`), when `code` is `sourceCode` as a `uint32_t`
(`codes`): the call returns the code of the `compare` of the two byte slices, which is that of
`memcmpStrCompare` (`memcmpStrCompare_eq_compare`), in the same memory and the same world. -/
theorem memcmpExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    {symbol : String} {code : Ordering → UInt32} {sourceCode : Ordering → UInt8}
    (codes : ∀ o, (sourceCode o).toUInt32 = code o)
    (includes : ContractLayer.IncludesOf [Contract.stringMemcmpEntry symbol code] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a b : CertiLean.Runtime.Address}
    {o o' : CertiLean.Runtime.HeapObject} {size capacity length size' capacity' length' : Nat}
    {bytes bytes' : List UInt8} {text text' : String} {i j n : Nat}
    (found : state.heap a = some o) (payload : o.payload = .string size capacity length bytes)
    (found' : state.heap b = some o')
    (payload' : o'.payload = .string size' capacity' length' bytes')
    (encoded : CertiLean.Runtime.stringRuntimeBytes text = bytes)
    (encoded' : CertiLean.Runtime.stringRuntimeBytes text' = bytes')
    (smallLeft : i < Source.Model.bound) (smallRight : j < Source.Model.bound)
    (smallLength : n < Source.Model.bound)
    (left : (⟨i⟩ : String.Pos.Raw).increaseBy n ≤ text.rawEndPos)
    (right : (⟨j⟩ : String.Pos.Raw).increaseBy n ≤ text'.rawEndPos)
    (typed : resultTyped (.scalar (.uint8 (sourceCode
      (String.Slice.Pattern.Internal.memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n left right))))) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.stringMemcmpEntry symbol code).external parameterTypes resultTyped
      [.heap a, .heap b, .tagged i, .tagged j, .tagged n] state state
      (.scalar (.uint8 (sourceCode
        (String.Slice.Pattern.Internal.memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n left right)))) := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨target, target', wordI, wordJ, wordN, rfl, pointer, pointer', boxedI, boxedJ, boxedN⟩ :
      ∃ target target' wordI wordJ wordN,
        argumentValues = [target, target', wordI, wordJ, wordN] ∧
          allocation.ValueRelation (.heap a) target ∧
          allocation.ValueRelation (.heap b) target' ∧
          allocation.ValueRelation (.tagged i) wordI ∧
          allocation.ValueRelation (.tagged j) wordJ ∧
          allocation.ValueRelation (.tagged n) wordN := by
    cases related with
    | cons first rest =>
        cases rest with
        | cons second rest =>
            cases rest with
            | cons third rest =>
                cases rest with
                | cons fourth rest =>
                    cases rest with
                    | cons fifth rest =>
                        cases rest
                        exact ⟨_, _, _, _, _, rfl, first, second, third, fourth, fifth⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer'
  have unboxed : ∀ {k : Nat} {word : Value}, allocation.ValueRelation (.tagged k) word →
      word = .long (taggedWord k) := fun boxed => by
    obtain ⟨representation, -⟩ := boxed
    cases representation with
    | tagged _ _ => rfl
  obtain rfl := unboxed boxedI
  obtain rfl := unboxed boxedJ
  obtain rfl := unboxed boxedN
  obtain ⟨text₁, encoded₁, holds⟩ := strings tie a o size capacity length bytes found payload
  obtain rfl : text = text₁ :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp (encoded.trans encoded₁.symm)
  obtain ⟨text₂, encoded₂, holds'⟩ :=
    strings tie b o' size' capacity' length' bytes' found' payload'
  obtain rfl : text' = text₂ :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp (encoded'.trans encoded₂.symm)
  refine ⟨_, _, memory, allocation, includes.exact (List.mem_singleton_self _)
    ⟨_, _, text, text', i, j, n, rfl, ObjectReading.object holds, ObjectReading.object holds',
      smallLeft, smallRight, smallLength, left,
      right, rfl, rfl⟩, BlockAllocation.Extends.refl allocation,
    Memory.State.PreservesReservedBlocks.refl _ _, relation, tie, ⟨?_, trivial⟩, typed⟩
  rw [← codes, String.Slice.Pattern.Internal.memcmpStrCompare_eq_compare]
  exact .uint8 _

/-- **The external call step of a position operation on strings.** Every source call on a string
object of the heap whose bytes are those of `text` (`encoded`) and on the tagged position `n`,
which keeps the state and returns `result` (with `resultTyped result`), has an
`ExternalCallRunAt good` of `external` at every list of parameter types and every invariant `good`
of the world that gives the string tie (`strings`), when the runtime calls `external` on every
string object of `text` of a memory and the scalar object of `n` with a result related to
`result` in every world and the memory unchanged (`call`): the argument values are the pointer to
the string object of the address and the scalar object of `n`, and the call keeps the memory and
the world. The step under `stringReadExternal_callRunAt`. -/
theorem positionExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    {external : Clight.ExternalFunction} {parameterTypes : List Clight.CType}
    {resultTyped : CertiLean.Runtime.Value → Prop} {state : CertiLean.Runtime.State}
    {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject}
    {size capacity length : Nat} {bytes : List UInt8} {text : String} {n : Nat}
    {result : CertiLean.Runtime.Value}
    (found : state.heap a = some o) (payload : o.payload = .string size capacity length bytes)
    (encoded : CertiLean.Runtime.stringRuntimeBytes text = bytes)
    (call : ∀ memory x, ObjectReading.strings.holds memory text x → ∃ trace resultValue,
      runtime.externalCall external [x, .long (taggedWord n)] memory trace resultValue memory ∧
        ∀ allocation : BlockAllocation, allocation.ValueRelation result resultValue)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds external parameterTypes resultTyped
      [.heap a, .tagged n] state state result := by
  intro reserved allocation memory argumentValues relation tie _reservedValid related _casted
  obtain ⟨target, word, rfl, pointer, boxed⟩ : ∃ target word,
      argumentValues = [target, word] ∧ allocation.ValueRelation (.heap a) target ∧
        allocation.ValueRelation (.tagged n) word := by
    cases related with
    | cons head rest =>
        cases rest with
        | cons head' rest' => cases rest'; exact ⟨_, _, rfl, head, head'⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  obtain ⟨representation, -⟩ := boxed
  obtain rfl : word = .long (taggedWord n) := by
    cases representation with
    | tagged _ _ => rfl
  obtain ⟨text', encoded', holds⟩ := strings tie a o size capacity length bytes found payload
  obtain rfl : text' = text :=
    CertiLean.Runtime.stringRuntimeBytes_inj.mp (encoded'.trans encoded.symm)
  obtain ⟨trace, resultValue, called, resultRelated⟩ := call memory _ holds
  exact ⟨trace, resultValue, memory, allocation, called, BlockAllocation.Extends.refl allocation,
    Memory.State.PreservesReservedBlocks.refl _ _, relation, tie, resultRelated allocation, typed⟩

/-- **The external call step of a read of a string.** At every runtime that includes the contract
`Contract.stringReadEntry symbol resultType read` of the C function `symbol` of a read `read` of a
string at a position (`ContractLayer.IncludesOf`; `Contract.stringUtf8GetEntry` for
`String.Pos.Raw.get`, `Contract.stringGetByteEntry` for `String.getUTF8Byte`,
`Contract.stringDecodeCharEntry` for `String.decodeChar`, `Contract.stringNextFastEntry` for
`String.Pos.next`, `Contract.stringAtEndEntry` for `String.Pos.Raw.atEnd`), every source call
on a string object of the heap whose bytes are those of `text` (`encoded`) and on a tagged position
`n < 2 ^ 63` at which `read text n` is the C value `value`, which keeps the state and returns a
result related to `value` at every allocation (with `resultTyped` of it), has an
`ExternalCallRunAt good` of `symbol` on the string object and the position, at every list of
parameter types and every invariant `good` of the world that gives the string tie (`strings`;
`StringTie` itself, or `RouteTie`): from every memory related to the state in a world of `good`,
the runtime call returns `value`, related to the result, in the same memory and the same world. -/
theorem stringReadExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    {symbol : String} {resultType : Clight.CType} {read : String → Nat → Option Value}
    (includes : ContractLayer.IncludesOf [Contract.stringReadEntry symbol resultType read] runtime
      ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity length : Nat} {bytes : List UInt8}
    {text : String} {n : Nat} {value : Value} {result : CertiLean.Runtime.Value}
    (found : state.heap a = some o) (payload : o.payload = .string size capacity length bytes)
    (encoded : CertiLean.Runtime.stringRuntimeBytes text = bytes)
    (small : n < Source.Model.bound) (reads : read text n = some value)
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (typed : resultTyped result) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.stringReadEntry symbol resultType read).external parameterTypes resultTyped
      [.heap a, .tagged n] state state result :=
  positionExternal_callRunAt strings found payload encoded (fun _ x holds =>
    ⟨_, _, includes.exact (List.mem_singleton_self _)
      ⟨x, text, n, rfl, ObjectReading.object holds, small, reads, rfl⟩, related⟩) typed

/-- **The external call step of a position operation on strings.** At every runtime that includes
the contract `Contract.stringPositionEntry symbol op` of the C function `symbol` of a position
operation `op` (`ContractLayer.IncludesOf`; `Contract.stringUtf8NextEntry` for
`String.Pos.Raw.next`, `Contract.stringUtf8PrevEntry` for `String.Pos.Raw.prev`), every source call
on a string object of the heap whose bytes are those of `text` (`encoded`) and on a tagged position
`n` below `2 ^ 63` that is a valid position of `text` or at least its UTF-8 size, and whose result
position `op text ⟨n⟩` is below `2 ^ 63`, which keeps the state and returns the tagged result
position (with `resultTyped` of it), has an `ExternalCallRunAt good` of `symbol`, at every list of
parameter types and every invariant `good` of the world that gives the string tie (`strings`;
`StringTie` itself, or `RouteTie`): from every memory related to the state in a world of `good`,
the runtime call returns the boxed result position, related to the result, in the same memory and
the same world. -/
theorem stringPositionExternal_callRunAt [ObjectReading] {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (strings : ∀ {allocation state memory}, good allocation state memory →
      StringTie allocation state memory)
    {symbol : String} {op : String → String.Pos.Raw → String.Pos.Raw}
    (includes : ContractLayer.IncludesOf [Contract.stringPositionEntry symbol op] runtime ghost)
    {parameterTypes : List Clight.CType} {resultTyped : CertiLean.Runtime.Value → Prop}
    {state : CertiLean.Runtime.State} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {size capacity length : Nat} {bytes : List UInt8}
    {text : String} {n : Nat}
    (found : state.heap a = some o) (payload : o.payload = .string size capacity length bytes)
    (encoded : CertiLean.Runtime.stringRuntimeBytes text = bytes)
    (small : n < Source.Model.bound) (fits : (op text ⟨n⟩).byteIdx < Source.Model.bound)
    (valid : (⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n)
    (typed : resultTyped (.tagged (op text ⟨n⟩).byteIdx)) :
    ExternalCallRunAt good program runtime projectionIds
      (Contract.stringPositionEntry symbol op).external parameterTypes resultTyped
      [.heap a, .tagged n] state state (.tagged (op text ⟨n⟩).byteIdx) :=
  stringReadExternal_callRunAt strings includes found payload encoded small
    (Contract.stringPositionRead_of_position valid fits)
    (fun _ => ⟨.tagged _ (by rw [CertiLean.Runtime.smallNatBound_lean64]; exact fits), trivial⟩)
    typed

/-- The string tie has the laws of `TieKeeps`: `StringTie.preserveTarget`, `StringTie.write`,
`StringTie.freeList`, `StringTie.heap` and `StringTie.allocateConstructor`, so it goes beside the
array tie (`TieKeeps.and`). -/
theorem StringTie.keeps [ObjectReading] (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds StringTie where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved =>
    tie.preserveTarget relation preserved extension
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment =>
    tie.write laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation =>
    tie.freeList relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same => tie.heap same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agrees =>
    tie.allocateConstructor relation extension fun _ _ found => (agrees found).agrees _ rfl

end CertiLean.Tactic.Certify.StringCall
