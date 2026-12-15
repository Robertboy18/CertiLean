/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Program.Ground.Layout
import CertiLean.Program.Ground.Name
import CertiLean.Runtime.Box
import CertiLean.Runtime.Release
import CertiLean.Source.Claim.ArrayCall
import CertiLean.Source.Claim.ByteArrayCall

/-!
# The value of a ground body in the source semantics

`GroundValue` (`Program.Ground.Represents`) is what the static objects of a simple ground
declaration hold. This module says what a run of the impure LCNF body of such a declaration
returns, in the semantics of impure LCNF over the concrete runtime (`Exec` at `Runtime.model`).

`SourceGround functions heap value ground`: in the heap `heap` of the source semantics, the value
`value` is the ground value `ground`: the boxed scalar `.tagged n` is `.boxed n`; a heap object with
the payload of the string literal `data` is `.string data`; a constructor object with the tag `tag`,
object fields that are the ground values `objects`, `size_t` fields `usizes` and scalar bytes
`bytes` is `.constructor tag objects (usizes ++ wordsOfBytes bytes)`; an array object whose elements
are the ground values `elements` is `.array elements`; a closure object of the function `f` of
arity `n` with fixed arguments that are the ground values `fixed` is `.closure c n fixed` when
`functions f = some (c, n)`; a scalar array object of one-byte elements with the bytes `bytes` is
`.byteArray bytes`. `functions` maps a function to the C name and the arity that the C of its
partial applications writes. The reference count of an object and the capacity of an array are not
part of it.

`groundOf? functions refs locals code` reads a ground value from a body, for the data-only cases of
Lean 4.35's `compileToSimpleGroundExpr` (`Compiler/LCNF/SimpleGroundExpr.lean`): `let`s of natural
literals below `2 ^ 63`, string literals, scalar literals, the erased value, calls `c` with no
argument of the names that `refs` gives a ground value, calls of the functions that build a `Name`
on ground arguments (`nameCall?`), boxes of scalars and constructors without
fields (`groundLet?`); then a constructor whose object fields are ground, followed by `sset` and
`uset` of its scalar and `size_t` fields; or an empty array (`Array.mkEmpty`,
`Array.emptyWithCapacity`) followed by one `Array.push` of a ground local per element, with `let`s
of `groundLet?` between the pushes (the reads of constants `c` that `refs` gives a ground value, as
the compiler emits each element of an `Array UInt64` literal, or boxes of scalars), and either the
`return` of the array or, when every element is a boxed byte, a `ByteArray.mk` of it and the
`return` of the byte array, read as `.byteArray`; a partial application of a function `f` that
`functions` maps to `(c, n)` to ground locals, read as `.closure c n fixed`; persistent `inc`s; and
the `return`.

* `groundOf?_returns_withAllocated`: for every runtime whose literals, boxes and byte order are
  those of the 64-bit little-endian runtime, whose calls of the names of `refs` and of the
  functions that build a `Name` on ground arguments keep the locals and every object of the heap
  and return their ground values in the objects of the heap of their arguments and the objects
  that they allocated (`GroundCallsIn`, `withAllocated`), whose calls of `Array.mkEmpty`,
  `Array.emptyWithCapacity` and `Array.push` are their source steps (`ArraySteps`), whose calls
  of `ByteArray.mk` are its source step (`ByteArrayMkSteps`), and whose partial applications of
  the functions of `functions` allocate their closure at the arity of `functions` (`GroundPaps`),
  every run of a body for which `groundOf?` reads `ground`, from a state whose heap lies below its
  next address and whose locals hold the ground values of `locals` in a heap `heap` whose objects
  the state has, returns a value that is `ground` in the objects of `heap` and those that the run
  allocated. `groundOf?_returns` is its case where `heap` is the heap of the state: the value is
  `ground` in the final heap.
* `GroundCall` asks of a call only a result that is ground in its final heap; `GroundCallIn` asks
  for one that is ground in the objects of the heap of its arguments and those that it allocated,
  and implies `GroundCall` (`GroundCallIn.groundCall`). The reads above need `GroundCallIn`: the
  source model pushes on an array in place, and a call between the pushes with only `GroundCall`
  may return the array that they build. `groundLet?_eval` needs only `GroundCalls` at the heap of
  the state.

It holds for every program, every body and every state. Together with
`Certificate.pointerGroundValue?_represents`: when the kernel computes
`groundOf? functions refs [] body = some V` for the body of a simple ground declaration, where `V`
is the value that `pointerGroundValue?` reads from its C, every run of that body in the source
semantics returns a value that is `V`, and in the initial memory of the program the pointer global
of the declaration points to a static object graph that represents `V`; no `GroundLayout` instance
is involved.
-/

namespace CertiLean.EmitC.ToClight

open Lean
open Lean.Compiler.LCNF
open CertiLean.Runtime (Value Scalar HeapObject Heap)
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)

mutual

/--
`SourceGround functions heap value ground`: the value `value` is the ground value `ground` in the
heap `heap`: a boxed scalar `.tagged n` is `.boxed n`; an object whose payload is that of the string
literal `data` (`HeapObject.initialString`) is `.string data`; a constructor object with the tag
`tag`, object fields `fields` that are the ground values `objects` (`SourceFields`), `size_t` fields
`usizes` and scalar bytes `bytes` is the constructor with the tag `tag`, the object fields `objects`
and the words `usizes` followed by the little-endian words of `bytes` (`wordsOfBytes`); an object
whose payload is an array of the values `elements` (of size their number, any capacity) that are the
ground values `grounds` is the array `grounds`; an object whose payload is the closure of `function`
of arity `arity` with the fixed arguments `fixedArgs`, which are the ground values `fixed`, is the
closure `.closure cFunction arity fixed` when `functions function = some (cFunction, arity)`; an
object whose payload is a scalar array of one-byte elements with the bytes `bytes` (of size their
number, any capacity) is the byte array of `bytes`.
-/
inductive SourceGround (functions : Name → Option (String × Nat)) (heap : Heap) :
    Value → GroundValue → Prop where
  /-- A boxed scalar. -/
  | boxed (number : Nat) : SourceGround functions heap (.tagged number) (.boxed number)
  /-- A string object. -/
  | string {address : CertiLean.Runtime.Address} {object : HeapObject} (data : String)
      (lookup : heap address = some object)
      (payload_eq : object.payload = (HeapObject.initialString data).payload) :
      SourceGround functions heap (.heap address) (.string data)
  /-- A constructor object. -/
  | constructor {address : CertiLean.Runtime.Address} {object : HeapObject} {tag : Nat}
      {fields : List Value} {usizes : List UInt64} {bytes : List UInt8}
      {objects : List GroundValue}
      (lookup : heap address = some object)
      (tag_eq : object.header.tag = tag)
      (payload_eq : object.payload = .constructor fields usizes bytes)
      (fieldsGround : SourceFields functions heap fields objects) :
      SourceGround functions heap (.heap address)
        (.constructor tag objects (usizes.map UInt64.toNat ++ wordsOfBytes (bytes.map UInt8.toNat)))
  /-- An array object. -/
  | array {address : CertiLean.Runtime.Address} {object : HeapObject} {capacity : Nat}
      {elements : List Value} {grounds : List GroundValue}
      (lookup : heap address = some object)
      (payload_eq : object.payload = .array elements.length capacity elements)
      (elementsGround : SourceFields functions heap elements grounds) :
      SourceGround functions heap (.heap address) (.array grounds)
  /-- A closure object of a function to which `functions` gives the C name `cFunction` and the
  arity `arity`. -/
  | closure {address : CertiLean.Runtime.Address} {object : HeapObject} {function : Name}
      {cFunction : String} {arity : Nat} {fixedArgs : List Value} {fixed : List GroundValue}
      (lookup : heap address = some object)
      (function_eq : functions function = some (cFunction, arity))
      (payload_eq : object.payload = .closure function arity fixedArgs)
      (fixedGround : SourceFields functions heap fixedArgs fixed) :
      SourceGround functions heap (.heap address) (.closure cFunction arity fixed)
  /-- A byte array object. -/
  | byteArray {address : CertiLean.Runtime.Address} {object : HeapObject} {capacity : Nat}
      {bytes : List UInt8}
      (lookup : heap address = some object)
      (payload_eq : object.payload = .scalarArray 1 bytes.length capacity bytes) :
      SourceGround functions heap (.heap address) (.byteArray (bytes.map UInt8.toNat))

/-- `SourceFields functions heap fields objects`: the values `fields` are the ground values
`objects` in the heap `heap`, pointwise (`SourceGround`). -/
inductive SourceFields (functions : Name → Option (String × Nat)) (heap : Heap) :
    List Value → List GroundValue → Prop where
  /-- No field. -/
  | nil : SourceFields functions heap [] []
  /-- A first field and the others. -/
  | cons {value : Value} {ground : GroundValue} {values : List Value}
      {grounds : List GroundValue}
      (head : SourceGround functions heap value ground)
      (tail : SourceFields functions heap values grounds) :
      SourceFields functions heap (value :: values) (ground :: grounds)

end

variable {functions : Name → Option (String × Nat)}

mutual

/-- A ground value stays ground in a heap that keeps every object of the heap. -/
theorem SourceGround.mono {heap heap' : Heap}
    (grows : ∀ address object, heap address = some object → heap' address = some object) :
    {value : Value} → {ground : GroundValue} → SourceGround functions heap value ground →
      SourceGround functions heap' value ground
  | _, _, .boxed number => .boxed number
  | _, _, .string data lookup payload_eq => .string data (grows _ _ lookup) payload_eq
  | _, _, .constructor lookup tag_eq payload_eq fieldsGround =>
      .constructor (grows _ _ lookup) tag_eq payload_eq (SourceFields.mono grows fieldsGround)
  | _, _, .array lookup payload_eq elementsGround =>
      .array (grows _ _ lookup) payload_eq (SourceFields.mono grows elementsGround)
  | _, _, .closure lookup function_eq payload_eq fixedGround =>
      .closure (grows _ _ lookup) function_eq payload_eq (SourceFields.mono grows fixedGround)
  | _, _, .byteArray lookup payload_eq => .byteArray (grows _ _ lookup) payload_eq

/-- Ground fields stay ground in a heap that keeps every object of the heap. -/
theorem SourceFields.mono {heap heap' : Heap}
    (grows : ∀ address object, heap address = some object → heap' address = some object) :
    {values : List Value} → {grounds : List GroundValue} →
      SourceFields functions heap values grounds →
      SourceFields functions heap' values grounds
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (SourceGround.mono grows head) (SourceFields.mono grows tail)

end

/-- Ground fields have as many ground values as values. -/
theorem SourceFields.length_eq {heap : Heap} {values : List Value} {grounds : List GroundValue}
    (fieldsGround : SourceFields functions heap values grounds) :
    values.length = grounds.length := by
  induction values generalizing grounds with
  | nil => cases fieldsGround; rfl
  | cons value values induction =>
      cases fieldsGround with
      | cons _ tail => simp [induction tail]

/-- Ground fields followed by one more ground value. -/
theorem SourceFields.append_single {heap : Heap} {values : List Value}
    {grounds : List GroundValue} (fieldsGround : SourceFields functions heap values grounds)
    {value : Value}
    {ground : GroundValue} (last : SourceGround functions heap value ground) :
    SourceFields functions heap (values ++ [value]) (grounds ++ [ground]) := by
  induction values generalizing grounds with
  | nil => cases fieldsGround; exact .cons last .nil
  | cons head values induction =>
      cases fieldsGround with
      | cons headGround tail => exact .cons headGround (induction tail)

/-- Boxed bytes are ground values only as the boxed bytes. -/
theorem SourceFields.eq_boxed_of_tagged {heap : Heap} {bytes : List UInt8}
    {grounds : List GroundValue}
    (fieldsGround :
      SourceFields functions heap (bytes.map fun byte => .tagged byte.toNat) grounds) :
    grounds = bytes.map fun byte => .boxed byte.toNat := by
  induction bytes generalizing grounds with
  | nil =>
      rw [List.map_nil] at fieldsGround
      cases fieldsGround
      rfl
  | cons byte bytes induction =>
      rw [List.map_cons] at fieldsGround
      cases fieldsGround with
      | cons head tail =>
          cases head
          rw [induction tail, List.map_cons]

/-- What `groundOf?` knows of a local: a ground value, or a scalar. -/
inductive GroundLocal where
  /-- A local whose value is the ground value `ground`. -/
  | value (ground : GroundValue)
  /-- A local whose value is the scalar `scalar`. -/
  | scalar (scalar : Scalar)

/-- `entry.Holds functions heap value`: the value `value` is what `entry` says in the heap
`heap`. -/
def GroundLocal.Holds (functions : Name → Option (String × Nat)) (heap : Heap) :
    GroundLocal → Value → Prop
  | .value ground, runtimeValue => SourceGround functions heap runtimeValue ground
  | .scalar scalarValue, runtimeValue => runtimeValue = .scalar scalarValue

/-- The entry of the first local of `locals` whose name is that of `fvarId`. -/
def groundLookup : List (FVarId × GroundLocal) → FVarId → Option GroundLocal
  | [], _ => none
  | (other, entry) :: rest, fvarId =>
      if fvarId.name = other.name then some entry else groundLookup rest fvarId

/-- A local that `locals` knows has another name than a local that it does not know. -/
theorem groundLookup_name_ne {locals : List (FVarId × GroundLocal)} {fresh fvarId : FVarId}
    {entry : GroundLocal} (none_eq : groundLookup locals fresh = none)
    (found : groundLookup locals fvarId = some entry) : fvarId.name ≠ fresh.name := by
  induction locals with
  | nil => simp [groundLookup] at found
  | cons head rest induction =>
      obtain ⟨other, otherEntry⟩ := head
      simp only [groundLookup] at none_eq found
      split at none_eq
      · cases none_eq
      · rename_i freshNe
        split at found
        · rename_i same
          exact fun named => freshNe (named.symm.trans same)
        · exact induction none_eq found

/-- `LocalsHold functions heap locals state`: every local that `locals` knows reads, in `state`, a
value that holds, in the heap `heap`, what `locals` says of it. -/
def LocalsHold (functions : Name → Option (String × Nat)) (heap : Heap)
    (locals : List (FVarId × GroundLocal)) (state : CertiLean.Runtime.State) :
    Prop :=
  ∀ fvarId entry, groundLookup locals fvarId = some entry →
    ∃ value, state.read fvarId = some value ∧ entry.Holds functions heap value

/-- The ground value of an argument: the erased argument is the boxed scalar `0`. -/
def groundArg? (locals : List (FVarId × GroundLocal)) : Arg .impure → Option GroundValue
  | .erased => some (.boxed 0)
  | .fvar fvarId =>
      match groundLookup locals fvarId with
      | some (.value ground) => some ground
      | _ => none
  | .type _ _ => none

/-- The ground value of the box of a scalar: `lean_box` of a `UInt8`, `UInt16` or `UInt32`, and
the tag-zero constructor of `HeapObject.initialBoxedScalar` for the others. -/
def boxGround : Scalar → GroundValue
  | .uint8 value => .boxed value.toNat
  | .uint16 value => .boxed value.toNat
  | .uint32 value => .boxed value.toNat
  | scalar =>
      match (HeapObject.initialBoxedScalar .little scalar).payload with
      | .constructor _ usizes bytes =>
          .constructor 0 [] (usizes.map UInt64.toNat ++ wordsOfBytes (bytes.map UInt8.toNat))
      | _ => .boxed 0

/-- The ground value of a call of `name` on the ground arguments `grounds`: `refs name` without
argument, `nameCall? name grounds` with arguments. -/
def groundCall? (refs : Name → Option GroundValue) (name : Name) :
    List GroundValue → Option GroundValue
  | [] => refs name
  | ground :: grounds => nameCall? name (ground :: grounds)

/-- What a `let` value is, for the values that allocate nothing but strings, boxes, closures and
names: natural literals below `2 ^ 63`, string and scalar literals, the erased value, calls on
ground arguments that `groundCall? refs` reads, boxes of scalars, constructors without fields and
partial applications of the functions of `functions` to ground arguments. -/
def groundLet? (functions : Name → Option (String × Nat))
    (refs : Name → Option GroundValue) (locals : List (FVarId × GroundLocal)) :
    LetValue .impure → Option GroundLocal
  | .lit (.nat number) => if number < 2 ^ 63 then some (.value (.boxed number)) else none
  | .lit (.str data) => some (.value (.string data))
  | .lit (.uint8 value) => some (.scalar (.uint8 value))
  | .lit (.uint16 value) => some (.scalar (.uint16 value))
  | .lit (.uint32 value) => some (.scalar (.uint32 value))
  | .lit (.uint64 value) => some (.scalar (.uint64 value))
  | .lit (.usize value) => some (.scalar (.usize value))
  | .erased => some (.value (.boxed 0))
  | .fap name arguments =>
      ((arguments.toList.mapM (groundArg? locals)).bind (groundCall? refs name)).map .value
  | .box _ fvarId =>
      match groundLookup locals fvarId with
      | some (.scalar scalar) => some (.value (boxGround scalar))
      | _ => none
  | .ctor info _ => if info.isScalar then some (.value (.boxed info.cidx)) else none
  | .pap function arguments =>
      match functions function with
      | some (cFunction, arity) =>
          (arguments.toList.mapM (groundArg? locals)).map fun fixed =>
            .value (.closure cFunction arity fixed)
      | none => none
  | _ => none

/-- The ground value of a constructor `id` with the tag `tag`, the ground object fields `objects`,
the `size_t` fields `usizes` and the scalar bytes `bytes`, after the `sset`s and `uset`s of `code`
on `id` (with the scalars of `locals`, the little-endian bytes for an `sset`), its persistent
`inc`s, and the `return` of `id`. -/
def groundSets? (locals : List (FVarId × GroundLocal)) (id : FVarId) (tag : Nat)
    (objects : List GroundValue) : List UInt64 → List UInt8 → Code .impure → Option GroundValue
  | usizes, bytes, .return fvarId =>
      if fvarId.name = id.name then
        some (.constructor tag objects
          (usizes.map UInt64.toNat ++ wordsOfBytes (bytes.map UInt8.toNat)))
      else none
  | usizes, bytes, .sset fvarId _ offset valueId _ next =>
      if fvarId.name = id.name ∧ valueId.name ≠ id.name then
        match groundLookup locals valueId with
        | some (.scalar scalar) =>
            match scalar.storedBytesLE? with
            | some stored =>
                groundSets? locals id tag objects usizes
                  (CertiLean.Runtime.replaceRange bytes offset stored) next
            | none => none
        | _ => none
      else none
  | usizes, bytes, .uset fvarId index valueId next =>
      if fvarId.name = id.name ∧ valueId.name ≠ id.name then
        match groundLookup locals valueId with
        | some (.scalar (.usize value)) =>
            groundSets? locals id tag objects (usizes.set (index - objects.length) value) bytes
              next
        | _ => none
      else none
  | usizes, bytes, .inc _ _ _ true next => groundSets? locals id tag objects usizes bytes next
  | _, _, _ => none

/-- The `Array` externs of an array literal as the compiler emits it: the empty arrays
`Array.mkEmpty` and `Array.emptyWithCapacity`, and `Array.push`. -/
def groundArrayOps : List Source.Model.ArrayOp := [.mkEmpty, .emptyWithCapacity, .push]

/-- The bytes of the ground values `grounds` when each is a boxed number below 256. -/
def groundBytes? : List GroundValue → Option (List Nat)
  | [] => some []
  | .boxed number :: rest =>
      if number < 256 then (groundBytes? rest).map (number :: ·) else none
  | _ :: _ => none

/-- The boxed bytes have their numbers as bytes. -/
theorem groundBytes?_map (bytes : List UInt8) :
    groundBytes? (bytes.map fun byte => .boxed byte.toNat) = some (bytes.map UInt8.toNat) := by
  induction bytes with
  | nil => rfl
  | cons byte bytes induction =>
      have below : byte.toNat < 256 := byte.toNat_lt
      simp only [List.map_cons, groundBytes?, ite_eq_left below, induction]
      rfl

/-- Fields whose ground values are boxed bytes (`groundBytes?`) are those ground values in every
heap: each is a boxed scalar. -/
theorem SourceFields.of_groundBytes? {heap : Heap} (heap' : Heap) {values : List Value}
    {grounds : List GroundValue} {bytes : List Nat} (bytes_eq : groundBytes? grounds = some bytes)
    (fieldsGround : SourceFields functions heap values grounds) :
    SourceFields functions heap' values grounds := by
  induction grounds generalizing values bytes with
  | nil => cases fieldsGround; exact .nil
  | cons ground grounds induction =>
      cases fieldsGround with
      | cons head tail =>
          cases head with
          | boxed number =>
              simp only [groundBytes?] at bytes_eq
              split at bytes_eq
              · obtain ⟨rest, rest_eq, -⟩ := Option.map_eq_some_iff.mp bytes_eq
                exact .cons (.boxed number) (induction rest_eq tail)
              · cases bytes_eq
          | _ => simp [groundBytes?] at bytes_eq

/-- The ground value of the array `id` with the ground elements `reversed` (the last first),
after the pushes of `code` on it: an `Array.push` of a ground local of `locals` on `id` into a
local that `locals` does not know, which is the array from then on; a `let` that `groundLet?`
reads (a read of a constant, a box, a literal, ...) into another local than `id`, which holds the
entry of `groundLet?` from then on; persistent `inc`s; and the `return` of the array, or a
`ByteArray.mk` of the array, when its elements are boxed bytes (`groundBytes?`), into a local that
is returned next, read as the byte array of those bytes. -/
def groundPushes? (functions : Name → Option (String × Nat))
    (refs : Name → Option GroundValue) (locals : List (FVarId × GroundLocal)) (id : FVarId) :
    List GroundValue → Code .impure → Option GroundValue
  | reversed, .return fvarId =>
      if fvarId.name = id.name then some (.array reversed.reverse) else none
  | reversed, .let declaration next =>
      let other : Option GroundValue :=
        match groundLet? functions refs locals declaration.value with
        | some entry =>
            if declaration.fvarId.name = id.name then none
            else
              groundPushes? functions refs ((declaration.fvarId, entry) :: locals) id reversed
                next
        | none => none
      match declaration.value with
      | .fap name arguments =>
          match arguments.toList with
          | [_, .fvar arrayId, argument] =>
              if name = Source.Model.ArrayOp.push.name ∧ arrayId.name = id.name ∧
                  (groundLookup locals declaration.fvarId).isNone then
                match groundArg? locals argument with
                | some ground =>
                    groundPushes? functions refs locals declaration.fvarId (ground :: reversed)
                      next
                | none => none
              else other
          | [.fvar arrayId] =>
              if name = ``ByteArray.mk ∧ arrayId.name = id.name then
                match next with
                | .return fvarId =>
                    if fvarId.name = declaration.fvarId.name then
                      (groundBytes? reversed.reverse).map .byteArray
                    else none
                | _ => none
              else other
          | _ => other
      | _ => other
  | reversed, .inc _ _ _ true next => groundPushes? functions refs locals id reversed next
  | _, _ => none

/-- The ground value of a constructor `let` with object fields: the ground values of its
arguments, then `groundSets?` on the rest of the body from zero `size_t` fields and zero bytes; or
an empty array into a local that `locals` does not know, then `groundPushes?` on the rest of the
body from no element. -/
def groundAlloc? (functions : Name → Option (String × Nat))
    (refs : Name → Option GroundValue) (locals : List (FVarId × GroundLocal))
    (declaration : LetDecl .impure) (next : Code .impure) : Option GroundValue :=
  match declaration.value with
  | .ctor info arguments =>
      if info.isScalar then none
      else
        (arguments.toList.mapM (groundArg? locals)).bind fun objects =>
          groundSets? locals declaration.fvarId info.cidx objects (List.replicate info.usize 0)
            (List.replicate info.ssize 0) next
  | .fap name _ =>
      if (name = Source.Model.ArrayOp.mkEmpty.name ∨
            name = Source.Model.ArrayOp.emptyWithCapacity.name) ∧
          (groundLookup locals declaration.fvarId).isNone then
        groundPushes? functions refs locals declaration.fvarId [] next
      else none
  | _ => none

/-- The ground value of a read of a constant, with no argument, to which `refs` gives an array of
boxed bytes (`groundBytes?`), into a local that `locals` does not know, then `groundPushes?` on
the rest of the body from the elements of that array: the pushes on the array that the read
returns, or its `ByteArray.mk`. -/
def groundRead? (functions : Name → Option (String × Nat))
    (refs : Name → Option GroundValue) (locals : List (FVarId × GroundLocal))
    (declaration : LetDecl .impure) (next : Code .impure) : Option GroundValue :=
  match declaration.value with
  | .fap name arguments =>
      if arguments.toList.isEmpty ∧ (groundLookup locals declaration.fvarId).isNone then
        match refs name with
        | some (.array elements) =>
            if (groundBytes? elements).isSome then
              groundPushes? functions refs locals declaration.fvarId elements.reverse next
            else none
        | _ => none
      else none
  | _ => none

/-- The ground value that a body returns: `let`s of `groundLet?`, a constructor with object fields
and its sets or an array literal (`groundAlloc?`), persistent `inc`s and the `return` of a ground
local; where the rest of the body after a `let` of `groundLet?` has no ground value, a read of a
constant array of boxed bytes and the pushes on it or its `ByteArray.mk` (`groundRead?`). -/
def groundOf? (functions : Name → Option (String × Nat))
    (refs : Name → Option GroundValue) :
    List (FVarId × GroundLocal) → Code .impure → Option GroundValue
  | locals, .let declaration next =>
      match groundLet? functions refs locals declaration.value with
      | some entry =>
          match groundOf? functions refs ((declaration.fvarId, entry) :: locals) next with
          | some ground => some ground
          | none => groundRead? functions refs locals declaration next
      | none => groundAlloc? functions refs locals declaration next
  | locals, .inc _ _ _ true next => groundOf? functions refs locals next
  | locals, .return fvarId =>
      match groundLookup locals fvarId with
      | some (.value ground) => some ground
      | _ => none
  | _, _ => none

/-- `table` with the ground value of `declaration` in front when `declaration` has no parameter and
`groundOf?` reads its body, from the empty locals, with the calls answered by `table`. -/
def groundTableStep (functions : Name → Option (String × Nat)) (table : List (Name × GroundValue))
    (declaration : Decl .impure) :
    List (Name × GroundValue) :=
  match declaration.value with
  | .code body =>
      if declaration.params.isEmpty then
        match groundOf? functions (fun name => table.lookup name) [] body with
        | some ground => (declaration.name, ground) :: table
        | none => table
      else table
  | .extern _ => table

/-- The ground values of the declarations of `declarations` that have no parameter and whose body
`groundOf?` reads, from the empty locals, with the calls answered by the ground values of the
declarations before them; the last declaration first. -/
def groundTable (declarations : List (Decl .impure))
    (functions : Name → Option (String × Nat) := fun _ => none) : List (Name × GroundValue) :=
  declarations.foldl (groundTableStep functions) []

/-- `withAllocated heap old new`: the objects of `heap` at the addresses of the objects of `old`,
and the objects of `new` at the other addresses: in the heap `new` after a run from a state with
the heap `old`, the objects of `heap` and those that the run allocated. -/
def withAllocated (heap old new : Heap) (address : CertiLean.Runtime.Address) :
    Option HeapObject :=
  match old address with
  | some _ => heap address
  | none => new address

/-- At an address of no object of `old`, `withAllocated heap old new` has the object of `new`. -/
theorem withAllocated_of_none {old : Heap} {address : CertiLean.Runtime.Address}
    (none_eq : old address = none) (heap new : Heap) :
    withAllocated heap old new address = new address := by
  simp only [withAllocated, none_eq]

/-- `withAllocated reference base` agrees on two heaps at an address where they agree. -/
theorem withAllocated_congr {reference base heap heap' : Heap}
    {address : CertiLean.Runtime.Address} (eq : heap' address = heap address) :
    withAllocated reference base heap' address = withAllocated reference base heap address := by
  simp only [withAllocated, eq]

/-- At the next address of a state whose heap lies below it, `withAllocated heap state.heap new`
has the object of `new`. -/
theorem withAllocated_next {state : CertiLean.Runtime.State} (below : state.HeapBelowNext)
    (heap new : Heap) : withAllocated heap state.heap new state.next = new state.next := by
  cases lookup : state.heap state.next with
  | none => exact withAllocated_of_none lookup heap new
  | some object => exact absurd (below _ _ lookup) (Nat.lt_irrefl _)

/-- `withAllocated heap old new` has every object of a heap `heap` whose objects `old` has. -/
theorem sub_withAllocated {heap old : Heap}
    (sub : ∀ address object, heap address = some object → old address = some object)
    (new : Heap) :
    ∀ address object, heap address = some object →
      withAllocated heap old new address = some object := by
  intro address object lookup
  simp only [withAllocated, sub address object lookup, lookup]

/-- A heap whose objects are those of `reference` at the addresses of `base` and those of `old`
elsewhere, with the objects of `new` added at the addresses of no object of `old`, has its objects
in `withAllocated reference base new`, when `old` has the objects of `base` and `new` those of
`old`. -/
theorem withAllocated_sub {heap reference base old new : Heap}
    (sub : ∀ address object, heap address = some object →
      withAllocated reference base old address = some object)
    (baseSub : ∀ address object, base address = some object → old address = some object)
    (grows : ∀ address object, old address = some object → new address = some object) :
    ∀ address object, withAllocated heap old new address = some object →
      withAllocated reference base new address = some object := by
  intro address object lookup
  have sub' := sub address object
  simp only [withAllocated] at lookup sub' ⊢
  cases oldLookup : old address with
  | none =>
      rw [oldLookup] at lookup
      cases baseLookup : base address with
      | none => exact lookup
      | some found => simp [baseSub address found baseLookup] at oldLookup
  | some found =>
      rw [oldLookup] at lookup
      cases baseLookup : base address with
      | none =>
          rw [baseLookup] at sub'
          exact grows _ _ (sub' lookup)
      | some found' =>
          rw [baseLookup] at sub'
          exact sub' lookup

/-- `withAllocated heap old new` has its objects in `new` when `old` has the objects of `heap` and
`new` those of `old`. -/
theorem withAllocated_le {heap old new : Heap}
    (sub : ∀ address object, heap address = some object → old address = some object)
    (grows : ∀ address object, old address = some object → new address = some object) :
    ∀ address object, withAllocated heap old new address = some object →
      new address = some object := by
  intro address object lookup
  simp only [withAllocated] at lookup
  split at lookup
  · exact grows _ _ (sub _ _ lookup)
  · exact lookup

/-- `withAllocated old old new` has every object of `new` when `new` has the objects of `old`. -/
theorem le_withAllocated {old new : Heap}
    (grows : ∀ address object, old address = some object → new address = some object) :
    ∀ address object, new address = some object →
      withAllocated old old new address = some object := by
  intro address object lookup
  cases oldLookup : old address with
  | none => exact (withAllocated_of_none oldLookup old new).trans lookup
  | some found =>
      rw [← (grows _ _ oldLookup).symm.trans lookup]
      exact sub_withAllocated (fun _ _ lookup => lookup) new _ _ oldLookup

/-- The empty locals hold in every heap and state. -/
theorem LocalsHold.nil {heap : Heap} (state : CertiLean.Runtime.State) :
    LocalsHold functions heap [] state :=
  fun _ _ found => by simp [groundLookup] at found

/-- A write keeps `LocalsHold` for the locals of `locals` and adds the written local, whose value
holds `entry`. -/
theorem LocalsHold.write {heap : Heap} {locals : List (FVarId × GroundLocal)}
    {state : CertiLean.Runtime.State}
    (holds : LocalsHold functions heap locals state) (fvarId : FVarId) {entry : GroundLocal}
    {value : Value}
    (entryHolds : entry.Holds functions heap value) :
    LocalsHold functions heap ((fvarId, entry) :: locals) (state.write fvarId value) := by
  intro other found found_eq
  simp only [groundLookup] at found_eq
  rw [CertiLean.Runtime.State.read_write]
  by_cases same : other.name = fvarId.name
  · simp only [same, ↓reduceIte, Option.some.injEq] at found_eq ⊢
    subst found_eq
    exact ⟨value, rfl, entryHolds⟩
  · simp only [same, ↓reduceIte] at found_eq ⊢
    exact holds other found found_eq

/-- `LocalsHold` stays true in a state with the same locals and a heap that keeps every object. -/
theorem LocalsHold.mono {heap heap' : Heap} {locals : List (FVarId × GroundLocal)}
    {state state' : CertiLean.Runtime.State} (holds : LocalsHold functions heap locals state)
    (locals_eq : state'.locals = state.locals)
    (grows : ∀ address object, heap address = some object → heap' address = some object) :
    LocalsHold functions heap' locals state' := by
  intro fvarId entry found
  obtain ⟨value, read, entryHolds⟩ := holds fvarId entry found
  refine ⟨value, ?_, ?_⟩
  · simpa [CertiLean.Runtime.State.read, locals_eq] using read
  · cases entry with
    | value ground =>
        simp only [GroundLocal.Holds] at entryHolds ⊢
        exact SourceGround.mono grows entryHolds
    | scalar scalar => exact entryHolds

/-- An allocation keeps every object of a heap below its next address. -/
theorem allocate_grows {state : CertiLean.Runtime.State} (below : state.HeapBelowNext)
    (object : HeapObject) :
    ∀ address found, state.heap address = some found →
      (state.allocate object).1.heap address = some found := by
  intro address found lookup
  rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _
    (Nat.ne_of_lt (below _ _ lookup))]
  exact lookup

/-- The value at an address of the boxed object of a scalar whose box allocates is `boxGround` of
the scalar, in every heap that has that object at the address. -/
theorem boxGround_of_lookup {heap : Heap} {address : CertiLean.Runtime.Address} {scalar : Scalar}
    (lookup : heap address = some (HeapObject.initialBoxedScalar .little scalar))
    (small : (∀ value, scalar ≠ .uint8 value) ∧ (∀ value, scalar ≠ .uint16 value) ∧
      ∀ value, scalar ≠ .uint32 value) :
    SourceGround functions heap (.heap address) (boxGround scalar) := by
  cases scalar with
  | uint8 value => exact absurd rfl (small.1 value)
  | uint16 value => exact absurd rfl (small.2.1 value)
  | uint32 value => exact absurd rfl (small.2.2 value)
  | uint64 value => exact .constructor lookup rfl rfl .nil
  | usize value => exact .constructor lookup rfl rfl .nil
  | floatBits bits => exact .constructor lookup rfl rfl .nil
  | float32Bits bits => exact .constructor lookup rfl rfl .nil

/-- The box of a scalar that allocates is `boxGround` of it in the heap after the allocation. -/
theorem boxGround_allocate (state : CertiLean.Runtime.State) (scalar : Scalar)
    (small : (∀ value, scalar ≠ .uint8 value) ∧ (∀ value, scalar ≠ .uint16 value) ∧
      ∀ value, scalar ≠ .uint32 value) :
    SourceGround functions (state.allocate (HeapObject.initialBoxedScalar .little scalar)).1.heap
      (state.allocate (HeapObject.initialBoxedScalar .little scalar)).2 (boxGround scalar) := by
  rw [CertiLean.Runtime.State.allocate_value]
  exact boxGround_of_lookup (CertiLean.Runtime.State.allocate_lookup _ _) small

/-- The box of a scalar that allocates, from a state whose heap lies below its next address, is
`boxGround` of it in the objects of every heap `heap` and the object that the allocation adds. -/
theorem boxGround_withAllocated {state : CertiLean.Runtime.State}
    (below : state.HeapBelowNext) (heap : Heap) (scalar : Scalar)
    (small : (∀ value, scalar ≠ .uint8 value) ∧ (∀ value, scalar ≠ .uint16 value) ∧
      ∀ value, scalar ≠ .uint32 value) :
    SourceGround functions
      (withAllocated heap state.heap
        (state.allocate (HeapObject.initialBoxedScalar .little scalar)).1.heap)
      (state.allocate (HeapObject.initialBoxedScalar .little scalar)).2 (boxGround scalar) := by
  rw [CertiLean.Runtime.State.allocate_value]
  exact boxGround_of_lookup ((withAllocated_next below heap _).trans
    (CertiLean.Runtime.State.allocate_lookup state
      (HeapObject.initialBoxedScalar .little scalar))) small

/-- `GroundCall functions call name grounds ground`: every step of `call` of `name` on values that
are the ground values `grounds` in the heap of its state, from a state whose heap lies below its
next address, keeps the locals and every object of the heap, keeps the heap below the next address,
and returns a value that is `ground` in its final heap. -/
def GroundCall (functions : Name → Option (String × Nat))
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) (name : Name) (grounds : List GroundValue) (ground : GroundValue) : Prop :=
  ∀ {values : List Value} {state state' : CertiLean.Runtime.State} {result : Value},
    SourceFields functions state.heap values grounds → call name values state state' result →
      state.HeapBelowNext →
        state'.locals = state.locals ∧
          (∀ address object, state.heap address = some object →
            state'.heap address = some object) ∧
          state'.HeapBelowNext ∧ SourceGround functions state'.heap result ground

/-- `GroundCallAt functions call name grounds ground heap state`: every step of `call` of `name`
from `state` on values that are the ground values `grounds` in the heap `heap`, when the heap of
`state` lies below its next address, keeps the locals and every object of the heap, keeps the heap
below the next address, and returns a value that is `ground` in the objects of `heap` and the
objects that the step allocated (`withAllocated heap`). -/
def GroundCallAt (functions : Name → Option (String × Nat))
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) (name : Name) (grounds : List GroundValue) (ground : GroundValue) (heap : Heap)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ {values : List Value} {state' : CertiLean.Runtime.State} {result : Value},
    SourceFields functions heap values grounds → call name values state state' result →
      state.HeapBelowNext →
        state'.locals = state.locals ∧
          (∀ address object, state.heap address = some object →
            state'.heap address = some object) ∧
          state'.HeapBelowNext ∧
          SourceGround functions (withAllocated heap state.heap state'.heap) result ground

/-- `GroundCallIn functions call name grounds ground`: `GroundCallAt` from every state at every
heap `heap` whose objects the heap of the state has. It is stronger than `GroundCall`
(`GroundCallIn.groundCall`): a call with no argument that returns an object of the heap of its
state and changes nothing has `GroundCall`, but not `GroundCallIn` at the empty heap. The reads of
the pushes of an array need it, since the source model pushes on an array in place: with only
`GroundCall`, a call between the pushes may return the array that they build. -/
def GroundCallIn (functions : Name → Option (String × Nat))
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) (name : Name) (grounds : List GroundValue) (ground : GroundValue) : Prop :=
  ∀ {heap : Heap} {state : CertiLean.Runtime.State},
    (∀ address object, heap address = some object → state.heap address = some object) →
      GroundCallAt functions call name grounds ground heap state

/-- `GroundCallIn` implies `GroundCall`: at the heap of the state, the objects of
`withAllocated state.heap state.heap state'.heap` are in the final heap (`withAllocated_le`). -/
theorem GroundCallIn.groundCall
    {call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop} {name : Name} {grounds : List GroundValue} {ground : GroundValue}
    (step : GroundCallIn functions call name grounds ground) :
    GroundCall functions call name grounds ground := by
  intro values state state' result fields call below
  obtain ⟨locals_eq, grows, below', source⟩ := step (fun _ _ lookup => lookup) fields call below
  exact ⟨locals_eq, grows, below',
    SourceGround.mono (withAllocated_le (fun _ _ lookup => lookup) grows) source⟩

/-- `GroundCall` is `GroundCallAt` at the heap of the state: `withAllocated state.heap state.heap
state'.heap` has every object of the final heap (`le_withAllocated`). -/
theorem GroundCall.groundCallAt
    {call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop} {name : Name} {grounds : List GroundValue} {ground : GroundValue}
    (step : GroundCall functions call name grounds ground) (state : CertiLean.Runtime.State) :
    GroundCallAt functions call name grounds ground state.heap state := by
  intro values state' result fields call below
  obtain ⟨locals_eq, grows, below', source⟩ := step fields call below
  exact ⟨locals_eq, grows, below', SourceGround.mono (le_withAllocated grows) source⟩

/-- `GroundCalls functions primitives refs`: every call for which `groundCall? refs` reads a ground
value has `GroundCall`: the calls with no argument of the names to which `refs` gives a ground
value, and the calls of the functions that build a `Name` on ground arguments. -/
def GroundCalls (functions : Name → Option (String × Nat))
    (primitives : CertiLean.Runtime.Primitives) (refs : Name → Option GroundValue) :
    Prop :=
  ∀ {name : Name} {grounds : List GroundValue} {ground : GroundValue},
    groundCall? refs name grounds = some ground →
      GroundCall functions primitives.call name grounds ground

/-- `GroundCallsIn functions primitives refs`: every call for which `groundCall? refs` reads a
ground value has `GroundCallIn`. -/
def GroundCallsIn (functions : Name → Option (String × Nat))
    (primitives : CertiLean.Runtime.Primitives) (refs : Name → Option GroundValue) :
    Prop :=
  ∀ {name : Name} {grounds : List GroundValue} {ground : GroundValue},
    groundCall? refs name grounds = some ground →
      GroundCallIn functions primitives.call name grounds ground

/-- `NameSteps functions call`: every call of a function that builds a `Name` for which `nameCall?`
reads a ground value has `GroundCall`. -/
def NameSteps (functions : Name → Option (String × Nat))
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) : Prop :=
  ∀ {name : Name} {grounds : List GroundValue} {ground : GroundValue},
    nameCall? name grounds = some ground → GroundCall functions call name grounds ground

/-- `NameStepsIn functions call`: every call of a function that builds a `Name` for which
`nameCall?` reads a ground value has `GroundCallIn`. -/
def NameStepsIn (functions : Name → Option (String × Nat))
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) : Prop :=
  ∀ {name : Name} {grounds : List GroundValue} {ground : GroundValue},
    nameCall? name grounds = some ground → GroundCallIn functions call name grounds ground

/-- `NameStepsIn` implies `NameSteps`. -/
theorem NameStepsIn.nameSteps
    {call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop} (names : NameStepsIn functions call) : NameSteps functions call := by
  intro _ _ _ found
  exact GroundCallIn.groundCall (names found)

/-- A relation of calls with no call of a function of `nameOpNames` has `NameStepsIn`. -/
theorem nameStepsIn_of_not_call
    {call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop}
    (absent : ∀ name ∈ nameOpNames, ∀ values state state' result,
      ¬ call name values state state' result) :
    NameStepsIn functions call := by
  intro _ _ _ found _ _ _ _ _ _ _ step _
  exact (absent _ (nameCall?_mem found) _ _ _ _ step).elim

/-- A relation of calls with no call of a function of `nameOpNames` has `NameSteps`. -/
theorem nameSteps_of_not_call
    {call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop}
    (absent : ∀ name ∈ nameOpNames, ∀ values state state' result,
      ¬ call name values state state' result) :
    NameSteps functions call :=
  NameStepsIn.nameSteps (nameStepsIn_of_not_call absent)

/-- For the names of no ground value, `groundCall?` reads only the calls of the functions that
build a `Name` (`nameCall?`). -/
theorem groundCall?_none {name : Name} {grounds : List GroundValue} {ground : GroundValue}
    (found : groundCall? (fun _ => none) name grounds = some ground) :
    nameCall? name grounds = some ground := by
  cases grounds with
  | nil => cases found
  | cons => exact found

/-- What `groundCall? refs` reads, `groundCall? refs'` reads for every `refs'` that gives the
ground values of `refs`. -/
theorem groundCall?_mono {refs refs' : Name → Option GroundValue}
    (sub : ∀ name ground, refs name = some ground → refs' name = some ground) {name : Name}
    {grounds : List GroundValue} {ground : GroundValue}
    (found : groundCall? refs name grounds = some ground) :
    groundCall? refs' name grounds = some ground := by
  cases grounds with
  | nil => exact sub _ _ found
  | cons => exact found

/-- Every runtime whose calls have `NameStepsIn` has `GroundCallsIn` for the names of no ground
value. -/
theorem groundCallsIn_none {primitives : CertiLean.Runtime.Primitives}
    (names : NameStepsIn functions primitives.call) :
    GroundCallsIn functions primitives fun _ => none := by
  intro _ _ _ found
  exact names (groundCall?_none found)

/-- Every runtime whose calls have `NameSteps` has `GroundCalls` for the names of no ground
value. -/
theorem groundCalls_none {primitives : CertiLean.Runtime.Primitives}
    (names : NameSteps functions primitives.call) :
    GroundCalls functions primitives fun _ => none := by
  intro _ _ _ found
  exact names (groundCall?_none found)

/-- `GroundCallsIn` for the names of fewer ground values. -/
theorem GroundCallsIn.mono {primitives : CertiLean.Runtime.Primitives}
    {refs refs' : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs')
    (sub : ∀ name ground, refs name = some ground → refs' name = some ground) :
    GroundCallsIn functions primitives refs := by
  intro _ _ _ found
  exact calls (groundCall?_mono sub found)

/-- `GroundCalls` for the names of fewer ground values. -/
theorem GroundCalls.mono {primitives : CertiLean.Runtime.Primitives}
    {refs refs' : Name → Option GroundValue} (calls : GroundCalls functions primitives refs')
    (sub : ∀ name ground, refs name = some ground → refs' name = some ground) :
    GroundCalls functions primitives refs := by
  intro _ _ _ found
  exact calls (groundCall?_mono sub found)

/-- `GroundPaps functions partialApply`: every step of the partial application relation
`partialApply` of a function to which `functions` gives the C name `cFunction` and the arity
`arity` allocates the closure of that function at that arity with the fixed arguments
(`State.allocateClosure`) and returns its address. -/
def GroundPaps (functions : Name → Option (String × Nat))
    (partialApply : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
      Value → Prop) : Prop :=
  ∀ {function : Name} {cFunction : String} {arity : Nat} {fixedArgs : List Value}
    {state state' : CertiLean.Runtime.State} {result : Value},
    functions function = some (cFunction, arity) →
      partialApply function fixedArgs state state' result →
        state' = (state.allocateClosure function arity fixedArgs).1 ∧ result = .heap state.next

/-- `ArraySteps call`: every step of the call relation `call` of `Array.mkEmpty`,
`Array.emptyWithCapacity` or `Array.push` is the source step of that extern. -/
def ArraySteps
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) : Prop :=
  ∀ op ∈ groundArrayOps, ∀ {values : List Value} {state state' : CertiLean.Runtime.State}
    {result : Value}, call op.name values state state' result →
      op.Step values state state' result

/-- `ByteArrayMkSteps call`: every step of the call relation `call` of `ByteArray.mk` is its source
step (`Source.Model.ByteArrayMkStep`). -/
def ByteArrayMkSteps
    (call : Name → List Value → CertiLean.Runtime.State → CertiLean.Runtime.State → Value →
      Prop) : Prop :=
  ∀ {values : List Value} {state state' : CertiLean.Runtime.State} {result : Value},
    call ``ByteArray.mk values state state' result →
      Source.Model.ByteArrayMkStep values state state' result

/-- The names of the externs of `ArraySteps` and `ByteArrayMkSteps`: those of `groundArrayOps` and
`ByteArray.mk`. -/
def groundArrayNames : List Name := groundArrayOps.map Source.Model.ArrayOp.name ++ [``ByteArray.mk]

/-- The calls of the source model with the `Array` calls have `ArraySteps`. -/
theorem arraySteps_withArrayCalls : ArraySteps Source.Model.prims.withArrayCalls.call :=
  fun op _ _ _ _ _ call => (Source.Model.call_withArrayCalls_prims op).mp call

/-- The calls of the source model with the `Array` calls have `ByteArrayMkSteps`: `ByteArray.mk`
has no call there. -/
theorem byteArrayMkSteps_withArrayCalls : ByteArrayMkSteps Source.Model.prims.withArrayCalls.call :=
  fun call => absurd call (Source.Model.not_call_withArrayCalls_prims
    Source.Model.byteArrayMk_not_mem.1 Source.Model.byteArrayMk_not_mem.2)

/-- **`ArraySteps` with the step of `ByteArray.mk`.** For all primitives `p` with `ArraySteps`, the
calls of `p.withByteArrayCalls` have `ArraySteps`: a call of an `Array` extern is one of `p`, since
`ByteArray.mk` is no name of the `Array` table. -/
theorem arraySteps_withByteArrayCalls {p : CertiLean.Runtime.Primitives}
    (arrays : ArraySteps p.call) : ArraySteps p.withByteArrayCalls.call := by
  intro op member values state state' result call
  rcases call with call | ⟨named, -⟩
  · exact arrays op member call
  · exact (Source.Model.byteArrayMk_not_mem.2
      (named ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))).elim

/-- **`ByteArrayMkSteps` with the step of `ByteArray.mk`.** For all primitives `p` with no call of
`ByteArray.mk`, the calls of `p.withByteArrayCalls` have `ByteArrayMkSteps`: a call of
`ByteArray.mk` is its step. -/
theorem byteArrayMkSteps_withByteArrayCalls {p : CertiLean.Runtime.Primitives}
    (absent : ∀ values state state' result, ¬ p.call ``ByteArray.mk values state state' result) :
    ByteArrayMkSteps p.withByteArrayCalls.call := by
  intro values state state' result call
  rcases call with call | ⟨-, step⟩
  · exact absurd call (absent _ _ _ _)
  · exact step

section Runs

variable {primitives : CertiLean.Runtime.Primitives}

/-- The values of arguments for which `groundArg?` reads ground values are those ground values. -/
theorem groundArgs_eval {heap : Heap} {locals : List (FVarId × GroundLocal)}
    {state : (CertiLean.Runtime.model primitives).State} {arguments : List (Arg .impure)}
    {values : List (CertiLean.Runtime.model primitives).Value}
    (evaluation : EvalArgs (CertiLean.Runtime.model primitives) state arguments values)
    (holds : LocalsHold functions heap locals state) :
    ∀ {objects : List GroundValue}, arguments.mapM (groundArg? locals) = some objects →
      SourceFields functions heap values objects := by
  induction evaluation with
  | nil =>
      intro objects found
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
      subst found
      exact .nil
  | @cons argument value arguments values head _ induction =>
      intro objects found
      cases headFound : groundArg? locals argument with
      | none => simp [List.mapM_cons, headFound] at found
      | some ground =>
          cases tailFound : arguments.mapM (groundArg? locals) with
          | none => simp [List.mapM_cons, headFound, tailFound] at found
          | some grounds =>
              simp [List.mapM_cons, headFound, tailFound] at found
              subst found
              refine .cons ?_ (induction tailFound)
              cases head with
              | erased =>
                  cases headFound
                  exact .boxed 0
              | fvar read =>
                  simp only [groundArg?] at headFound
                  split at headFound
                  · rename_i entry_eq
                    cases headFound
                    obtain ⟨value', read', entryHolds⟩ := holds _ _ entry_eq
                    have value_eq := Option.some.inj (read.symm.trans read')
                    subst value_eq
                    exact entryHolds
                  · cases headFound

/-- **A ground `let`.** For a runtime whose literals and boxes are those of the 64-bit
little-endian runtime and whose calls for which `groundCall? refs` reads a ground value have
`GroundCallAt` at a heap `heap` from the state, a `let` value for which `groundLet?` gives `entry`,
evaluated in a state whose heap lies below its next address and whose locals hold `locals` in the
heap `heap` whose objects the state has, keeps the locals and every object of the heap, keeps the
heap below the next address, and returns a value that holds `entry` in the objects of `heap` and
those that the evaluation allocated. The calls have `GroundCallAt` there when they have
`GroundCallsIn` for `refs`, and at `heap := state.heap` when they have `GroundCalls` for `refs`
(`GroundCall.groundCallAt`). -/
theorem groundLet?_eval
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} {heap : Heap}
    {state state' : (CertiLean.Runtime.model primitives).State}
    (calls : ∀ {name : Name} {grounds : List GroundValue} {ground : GroundValue},
      groundCall? refs name grounds = some ground →
        GroundCallAt functions primitives.call name grounds ground heap state)
    (paps : GroundPaps functions primitives.partialApply)
    {locals : List (FVarId × GroundLocal)} {type : Expr}
    {value : LetValue .impure} {result : (CertiLean.Runtime.model primitives).Value}
    {entry : GroundLocal}
    (evaluation :
      EvalLet (CertiLean.Runtime.model primitives) state type value state' result)
    (sub : ∀ address object, heap address = some object → state.heap address = some object)
    (below : state.HeapBelowNext) (holds : LocalsHold functions heap locals state)
    (found : groundLet? functions refs locals value = some entry) :
    state'.locals = state.locals ∧
      (∀ address object, state.heap address = some object →
        state'.heap address = some object) ∧
      state'.HeapBelowNext ∧
      entry.Holds functions (withAllocated heap state.heap state'.heap) result := by
  have keeps : ∀ address object, state.heap address = some object →
      state.heap address = some object := fun _ _ lookup => lookup
  have allocated : ∀ object : HeapObject,
      withAllocated heap state.heap (state.allocate object).1.heap state.next = some object :=
    fun object => (withAllocated_next below heap _).trans
      (CertiLean.Runtime.State.allocate_lookup _ _)
  cases evaluation with
  | literal step =>
      cases literal _ _ _ _ step with
      | natImmediate small =>
          simp only [groundLet?] at found
          split at found
          · cases found
            exact ⟨rfl, keeps, below, .boxed _⟩
          · cases found
      | natMPZ large =>
          rw [CertiLean.Runtime.smallNatBound_lean64] at large
          simp [groundLet?, Nat.not_lt.mpr large] at found
      | string =>
          cases found
          refine ⟨rfl, allocate_grows below _,
            CertiLean.Runtime.State.allocate_heapBelowNext _ _ below, ?_⟩
          simp only [GroundLocal.Holds]
          exact .string _ (allocated _) rfl
      | uint8 => cases found; exact ⟨rfl, keeps, below, rfl⟩
      | uint16 => cases found; exact ⟨rfl, keeps, below, rfl⟩
      | uint32 => cases found; exact ⟨rfl, keeps, below, rfl⟩
      | uint64 => cases found; exact ⟨rfl, keeps, below, rfl⟩
      | usize => cases found; exact ⟨rfl, keeps, below, rfl⟩
  | erased =>
      cases found
      exact ⟨rfl, keeps, below, .boxed 0⟩
  | constructor _ allocation =>
      simp only [groundLet?] at found
      split at found
      · rename_i scalar
        cases found
        obtain ⟨rfl, rfl⟩ :=
          (CertiLean.Runtime.ConstructorAllocation.scalar_iff scalar).mp allocation
        exact ⟨rfl, keeps, below, .boxed _⟩
      · cases found
  | fullApply arguments call =>
      simp only [groundLet?] at found
      obtain ⟨ground, bound, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨grounds, grounds_eq, called⟩ := Option.bind_eq_some_iff.mp bound
      exact calls called (groundArgs_eval arguments holds grounds_eq) call below
  | box read step =>
      simp only [groundLet?] at found
      split at found
      · rename_i scalar entry_eq
        cases found
        obtain ⟨value, read', entryHolds⟩ := holds _ _ entry_eq
        have value_eq := Option.some.inj (read.symm.trans read')
        subst value_eq
        simp only [GroundLocal.Holds] at entryHolds
        subst entryHolds
        have boxed := boxing.box _ _ _ _ _ step
        rw [byteOrder_eq] at boxed
        cases boxed with
        | uint8 => exact ⟨rfl, keeps, below, .boxed _⟩
        | uint16 => exact ⟨rfl, keeps, below, .boxed _⟩
        | uint32 => exact ⟨rfl, keeps, below, .boxed _⟩
        | uint64 =>
            exact ⟨rfl, allocate_grows below _,
              CertiLean.Runtime.State.allocate_heapBelowNext _ _ below,
              boxGround_withAllocated below heap _ (by simp)⟩
        | usize =>
            exact ⟨rfl, allocate_grows below _,
              CertiLean.Runtime.State.allocate_heapBelowNext _ _ below,
              boxGround_withAllocated below heap _ (by simp)⟩
        | float =>
            exact ⟨rfl, allocate_grows below _,
              CertiLean.Runtime.State.allocate_heapBelowNext _ _ below,
              boxGround_withAllocated below heap _ (by simp)⟩
        | float32 =>
            exact ⟨rfl, allocate_grows below _,
              CertiLean.Runtime.State.allocate_heapBelowNext _ _ below,
              boxGround_withAllocated below heap _ (by simp)⟩
      · cases found
  | partialApply arguments step =>
      simp only [groundLet?] at found
      split at found
      · rename_i cFunction arity function_eq
        obtain ⟨fixed, fixed_eq, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨rfl, rfl⟩ := paps function_eq step
        refine ⟨rfl, allocate_grows below _,
          CertiLean.Runtime.State.allocate_heapBelowNext _ _ below, ?_⟩
        simp only [GroundLocal.Holds]
        exact .closure (allocated _) function_eq rfl
          (SourceFields.mono (sub_withAllocated sub _) (groundArgs_eval arguments holds fixed_eq))
      · cases found
  | _ => simp [groundLet?] at found

/-- **The sets of a ground constructor.** For a runtime with the little-endian byte order, a run of
a body for which `groundSets?` reads `ground`, from a state where `id` reads the constructor object
at `address` with the tag `tag`, the object fields `fields` (the ground values `objects` in a heap
`reference` whose objects a heap `base` has, where `base` has no object at `address` and the state
keeps every object of `base`), the `size_t` fields `usizes` and the scalar bytes `bytes`, and where
the scalars of `locals` other than `id` read their values, from a state whose heap lies below its
next address, returns a value that is `ground` in the objects of `reference` and those of the
final heap at the addresses of no object of `base`, a final heap that keeps every object of `base`
and lies below its next address. -/
theorem groundSets?_returns (byteOrder_eq : primitives.byteOrder = .little)
    {locals : List (FVarId × GroundLocal)} {id : FVarId} {tag : Nat}
    {objects : List GroundValue} {fields : List Value} {reference base : Heap}
    {address : CertiLean.Runtime.Address} (fresh : base address = none)
    (referenceSub : ∀ other found, reference other = some found → base other = some found)
    (fieldsGround : SourceFields functions reference fields objects)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (run : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {usizes : List UInt64} {bytes : List UInt8} {object : HeapObject} {ground : GroundValue},
      (∀ fvarId scalar, groundLookup locals fvarId = some (.scalar scalar) →
        fvarId.name ≠ id.name → state.read fvarId = some (.scalar scalar)) →
      state.read id = some (.heap address) →
      (∀ other found, base other = some found → state.heap other = some found) →
      state.HeapBelowNext → state.heap address = some object → object.header.tag = tag →
      object.payload = .constructor fields usizes bytes →
      groundSets? locals id tag objects usizes bytes code = some ground →
      ∃ (value : Value) (final : CertiLean.Runtime.State),
        outcome = .returned value final ∧
          SourceGround functions (withAllocated reference base final.heap) value ground ∧
          (∀ other found, base other = some found → final.heap other = some found) ∧
          final.HeapBelowNext := by
  have other_ne : ∀ {other found}, base other = some found → other ≠ address :=
    fun lookup same => by subst same; simp [fresh] at lookup
  induction run with
  | «return» read =>
      intro usizes bytes object ground _ readId grows belowState lookup tag_eq payload_eq found
      simp only [groundSets?] at found
      split at found
      · rename_i same
        cases found
        cases fvarId_eq_of_name_eq same
        have value_eq := Option.some.inj (read.symm.trans readId)
        subst value_eq
        exact ⟨_, _, rfl, .constructor ((withAllocated_of_none fresh _ _).trans lookup) tag_eq
          payload_eq (fieldsGround.mono (sub_withAllocated referenceSub _)), grows, belowState⟩
      · cases found
  | scalarSet readObject readValue setting _ induction =>
      intro usizes bytes object ground scalars readId grows belowState lookup tag_eq payload_eq
        found
      simp only [groundSets?] at found
      split at found
      · rename_i names
        obtain ⟨same, other⟩ := names
        cases fvarId_eq_of_name_eq same
        split at found
        · rename_i scalar scalar_eq
          split at found
          · rename_i stored stored_eq
            have object_eq := Option.some.inj (readObject.symm.trans readId)
            subst object_eq
            have value_eq :=
              Option.some.inj (readValue.symm.trans (scalars _ _ scalar_eq other))
            subst value_eq
            have setting' :
                CertiLean.Runtime.ScalarSet primitives.byteOrder _ _ _ _ _ _ _ := setting
            cases setting' with
            | constructor lookup' payload' _ _ bytes' _ =>
                have object_eq := Option.some.inj (lookup.symm.trans lookup')
                subst object_eq
                rw [payload_eq] at payload'
                cases payload'
                rw [byteOrder_eq] at bytes'
                have stored_eq' := Option.some.inj (stored_eq.symm.trans bytes')
                subst stored_eq'
                refine induction (fun fvarId scalar found other => ?_) ?_ ?_
                  (CertiLean.Runtime.State.replaceObject_heapBelowNext _ _ _ _ belowState
                    lookup)
                  (CertiLean.Runtime.Heap.insert_self _ _ _) ?_ ?_ found
                · exact scalars fvarId scalar found other
                · exact readId
                · intro other found lookup''
                  simp only [CertiLean.Runtime.State.replaceObject]
                  rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ (other_ne lookup'')]
                  exact grows other found lookup''
                · simp only [CertiLean.Runtime.HeapObject.withScalarBytes, payload_eq]
                  exact tag_eq
                · simp only [CertiLean.Runtime.HeapObject.withScalarBytes, payload_eq]
          · cases found
        · cases found
      · cases found
  | usizeSet readObject readValue setting _ induction =>
      intro usizes bytes object ground scalars readId grows belowState lookup tag_eq payload_eq
        found
      simp only [groundSets?] at found
      split at found
      · rename_i names
        obtain ⟨same, other⟩ := names
        cases fvarId_eq_of_name_eq same
        split at found
        · rename_i word scalar_eq
          have object_eq := Option.some.inj (readObject.symm.trans readId)
          subst object_eq
          have value_eq := Option.some.inj (readValue.symm.trans (scalars _ _ scalar_eq other))
          subst value_eq
          have setting' : CertiLean.Runtime.USizeSet _ _ _ _ _ := setting
          cases setting' with
          | constructor lookup' payload' _ _ =>
              have object_eq := Option.some.inj (lookup.symm.trans lookup')
              subst object_eq
              rw [payload_eq] at payload'
              cases payload'
              rw [← fieldsGround.length_eq] at found
              refine induction (fun fvarId scalar found other => ?_) ?_ ?_
                (CertiLean.Runtime.State.replaceObject_heapBelowNext _ _ _ _ belowState lookup)
                (CertiLean.Runtime.Heap.insert_self _ _ _) ?_ ?_ found
              · exact scalars fvarId scalar found other
              · exact readId
              · intro other found lookup''
                simp only [CertiLean.Runtime.State.replaceObject]
                rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ (other_ne lookup'')]
                exact grows other found lookup''
              · simp only [CertiLean.Runtime.HeapObject.withUSizeField, payload_eq]
                exact tag_eq
              · simp only [CertiLean.Runtime.HeapObject.withUSizeField, payload_eq]
        · cases found
      · cases found
  | increment _ incrementing _ induction =>
      intro usizes bytes object ground scalars readId grows belowState lookup tag_eq payload_eq
        found
      have incrementing' : CertiLean.Runtime.Increment _ _ _ _ _ _ := incrementing
      cases incrementing' with
      | persistent =>
          simp only [groundSets?] at found
          exact induction scalars readId grows belowState lookup tag_eq payload_eq found
      | taggedChecked => simp [groundSets?] at found
      | heap => simp [groundSets?] at found
  | _ =>
      intro usizes bytes object ground _ _ _ _ _ _ _ found
      simp [groundSets?] at found

/-- **The pushes of a ground array.** A run of a body for which `groundPushes? functions refs locals
id reversed` reads `ground`, at a runtime whose literals, boxes and byte order are those of the
64-bit little-endian runtime, with `GroundCallsIn` for `refs`, `GroundPaps`, `ArraySteps` and
`ByteArrayMkSteps`, from a state where `id` reads the array object at `address` of size the number
of its elements `elements`, which are `reversed.reverse` in a heap `heap` with no object at
`address`, where every local of `locals` reads a value that holds in `heap` what `locals` says of
it, where the objects of `heap` are those of `withAllocated reference base` of the heap of the state
(for a heap `base` with no object at `address` whose objects the state keeps, and a heap `reference`
whose objects `base` has), and whose heap lies below its next address, returns a value that is
`ground` in `withAllocated reference base` of its final heap, a final heap that keeps every object
of `base` and lies below its next address. -/
theorem groundPushes?_returns
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps primitives.call)
    (bytes : ByteArrayMkSteps primitives.call)
    {reference base : Heap} {address : CertiLean.Runtime.Address} (fresh : base address = none)
    (referenceSub : ∀ other found, reference other = some found → base other = some found)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (run : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {heap : Heap} {locals : List (FVarId × GroundLocal)} {id : FVarId}
      {reversed : List GroundValue} {object : HeapObject} {capacity : Nat}
      {elements : List Value} {ground : GroundValue},
      heap address = none →
      (∀ other found, heap other = some found →
        withAllocated reference base state.heap other = some found) →
      (∀ other found, base other = some found → state.heap other = some found) →
      LocalsHold functions heap locals state →
      state.read id = some (.heap address) →
      state.HeapBelowNext → state.heap address = some object →
      object.payload = .array elements.length capacity elements →
      SourceFields functions heap elements reversed.reverse →
      groundPushes? functions refs locals id reversed code = some ground →
      ∃ (value : Value) (final : CertiLean.Runtime.State),
        outcome = .returned value final ∧
          SourceGround functions (withAllocated reference base final.heap) value ground ∧
          (∀ other found, base other = some found → final.heap other = some found) ∧
          final.HeapBelowNext := by
  have other_ne : ∀ {other found}, base other = some found → other ≠ address :=
    fun lookup same => by subst same; simp [fresh] at lookup
  induction run with
  | «return» read =>
      intro heap locals id reversed object capacity elements ground _ sub baseSub _ readId
        belowState lookup payload_eq elementsGround found
      simp only [groundPushes?] at found
      split at found
      · rename_i same
        cases found
        cases fvarId_eq_of_name_eq same
        have value_eq := Option.some.inj (read.symm.trans readId)
        subst value_eq
        exact ⟨_, _, rfl, .array ((withAllocated_of_none fresh _ _).trans lookup) payload_eq
          (elementsGround.mono sub), baseSub, belowState⟩
      · cases found
  | @letStep stateBefore stateAfter letValue joins next outcome' declaration evaluation nextRun
      induction =>
      intro heap locals id reversed object capacity elements ground heapFresh sub baseSub holds
        readId belowState lookup payload_eq elementsGround found
      have heapSub : ∀ other found, heap other = some found →
          stateBefore.heap other = some found := fun other found lookup' =>
        withAllocated_le referenceSub baseSub other found (sub other found lookup')
      have letCase : ∀ {bound : LetValue .impure} {entry : GroundLocal},
          declaration.value = bound → groundLet? functions refs locals bound = some entry →
          ¬ declaration.fvarId.name = id.name →
          groundPushes? functions refs ((declaration.fvarId, entry) :: locals) id reversed next =
            some ground →
          ∃ (value : Value) (final : CertiLean.Runtime.State),
            outcome' = .returned value final ∧
              SourceGround functions (withAllocated reference base final.heap) value ground ∧
              (∀ other found, base other = some found → final.heap other = some found) ∧
              final.HeapBelowNext := by
        rintro bound entry rfl entry_eq named found'
        obtain ⟨locals_eq, grows, below', entryHolds⟩ :=
          groundLet?_eval literal boxing byteOrder_eq (fun called => calls called heapSub) paps
            evaluation heapSub belowState holds entry_eq
        have keeps := sub_withAllocated heapSub stateAfter.heap
        refine induction (heap := withAllocated heap stateBefore.heap stateAfter.heap) ?_
          (withAllocated_sub sub baseSub grows)
          (fun other found lookup' => grows other found (baseSub other found lookup'))
          ((holds.mono locals_eq keeps).write _ entryHolds) ?_ below' (grows _ _ lookup)
          payload_eq (elementsGround.mono keeps) found'
        · simp only [withAllocated, lookup, heapFresh]
        · have readAfter : stateAfter.read id = some (.heap address) := by
            simpa [CertiLean.Runtime.State.read, locals_eq] using readId
          exact (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (Ne.symm named)).trans
            readAfter
      simp only [groundPushes?] at found
      split at found
      · rename_i name arguments value_eq
        split at found
        · rename_i first arrayId argument list_eq
          split at found
          · rename_i names
            obtain ⟨rfl, same, freshNew⟩ := names
            split at found
            · rename_i pushed pushed_eq
              rw [value_eq] at evaluation
              cases evaluation with
              | fullApply evaluated call =>
                  rw [list_eq] at evaluated
                  cases evaluated with
                  | cons _ evaluated =>
                      cases evaluated with
                      | cons arrayEval evaluated =>
                          cases evaluated with
                          | @cons _ pushedValue _ _ argumentEval evaluated =>
                              cases evaluated
                              obtain ⟨_, _, _, _, _, _, _, values_eq, lookup', _,
                                payload', _, _, state_eq, result_eq⟩ :=
                                arrays .push (by decide) call
                              cases values_eq
                              cases fvarId_eq_of_name_eq same
                              cases Option.some.inj
                                ((EvalArg.fvar_read arrayEval).symm.trans readId)
                              have object_eq := Option.some.inj (lookup.symm.trans lookup')
                              subst object_eq
                              rw [payload_eq] at payload'
                              cases payload'
                              subst state_eq
                              subst result_eq
                              have pushedGround :
                                  SourceGround functions heap pushedValue pushed := by
                                cases argumentEval with
                                | erased =>
                                    cases pushed_eq
                                    exact .boxed 0
                                | fvar read =>
                                    simp only [groundArg?] at pushed_eq
                                    split at pushed_eq
                                    · rename_i entry_eq
                                      cases pushed_eq
                                      obtain ⟨value', read', entryHolds⟩ := holds _ _ entry_eq
                                      have value_eq' := Option.some.inj (read.symm.trans read')
                                      subst value_eq'
                                      exact entryHolds
                                    · cases pushed_eq
                              have freshNew' := Option.isNone_iff_eq_none.mp freshNew
                              refine induction (heap := heap) (capacity := capacity)
                                (elements := @HAppend.hAppend (List Value) (List Value) _ _ elements
                                  [pushedValue])
                                heapFresh (fun other found lookup'' => ?_) ?_
                                (fun fvarId entry entry_eq => ?_) ?_
                                (CertiLean.Runtime.State.replaceObject_heapBelowNext _ _ _ _
                                  belowState lookup)
                                (CertiLean.Runtime.Heap.insert_self _ _ _) ?_ ?_ found
                              · have ne : other ≠ address := fun same => by
                                  subst same
                                  simp [heapFresh] at lookup''
                                refine (withAllocated_congr ?_).trans (sub other found lookup'')
                                change (CertiLean.Runtime.Heap.insert _ _ _) other = _
                                exact CertiLean.Runtime.Heap.insert_other _ _ _ _ ne
                              · intro other found lookup''
                                change (CertiLean.Runtime.Heap.insert _ _ _) other = _
                                rw [CertiLean.Runtime.Heap.insert_other _ _ _ _
                                  (other_ne lookup'')]
                                exact baseSub other found lookup''
                              · obtain ⟨value', read', entryHolds⟩ := holds fvarId entry entry_eq
                                refine ⟨value', ?_, entryHolds⟩
                                change (CertiLean.Runtime.State.write _ _ _).read fvarId = _
                                rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
                                  (groundLookup_name_ne freshNew' entry_eq)]
                                exact read'
                              · change (CertiLean.Runtime.State.write _ _ _).read _ = _
                                rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl]
                              · rw [List.length_append]
                                rfl
                              · rw [List.reverse_cons]
                                exact elementsGround.append_single pushedGround
            · cases found
          · split at found
            · rename_i entry entry_eq
              split at found
              · cases found
              · rename_i named
                first
                  | exact letCase rfl entry_eq named found
                  | exact letCase ‹declaration.value = _› entry_eq named found
            · cases found
        · rename_i arrayId list_eq
          split at found
          · rename_i names
            obtain ⟨rfl, same⟩ := names
            split at found
            · rename_i fvarId
              split at found
              · rename_i returned
                rw [value_eq] at evaluation
                cases evaluation with
                | fullApply evaluated call =>
                    rw [list_eq] at evaluated
                    cases evaluated with
                    | cons arrayEval evaluated =>
                        cases evaluated
                        obtain ⟨address', object', capacity', bytes, values_eq, lookup', payload',
                          result_eq, newLookup, others, -, below'⟩ :=
                          (bytes call).frame belowState
                        cases values_eq
                        cases fvarId_eq_of_name_eq same
                        cases Option.some.inj ((EvalArg.fvar_read arrayEval).symm.trans readId)
                        have object_eq := Option.some.inj (lookup.symm.trans lookup')
                        subst object_eq
                        rw [payload_eq] at payload'
                        obtain ⟨-, -, rfl⟩ := CertiLean.Runtime.Payload.array.inj payload'
                        rw [elementsGround.eq_boxed_of_tagged, groundBytes?_map] at found
                        cases found
                        subst result_eq
                        have baseNext : base stateBefore.next = none := by
                          cases baseLookup : base stateBefore.next with
                          | none => rfl
                          | some found =>
                              exact absurd (belowState _ _ (baseSub _ _ baseLookup))
                                (Nat.lt_irrefl _)
                        cases nextRun with
                        | «return» read =>
                            have read' :=
                              (CertiLean.Runtime.State.read_write _ _ _ _).symm.trans read
                            rw [ite_eq_left returned] at read'
                            cases read'
                            refine ⟨_, _, rfl,
                              .byteArray ((withAllocated_of_none baseNext _ _).trans newLookup) rfl,
                              fun other found lookup'' => ?_,
                              fun address object lookup => below' address object lookup⟩
                            have kept := baseSub other found lookup''
                            exact (others other (other_ne lookup'')
                              (Nat.ne_of_lt (belowState other found kept))).trans kept
              · cases found
            · cases found
          · split at found
            · rename_i entry entry_eq
              split at found
              · cases found
              · rename_i named
                first
                  | exact letCase rfl entry_eq named found
                  | exact letCase ‹declaration.value = _› entry_eq named found
            · cases found
        · split at found
          · rename_i entry entry_eq
            split at found
            · cases found
            · rename_i named
              first
                | exact letCase rfl entry_eq named found
                | exact letCase ‹declaration.value = _› entry_eq named found
          · cases found
      · split at found
        · rename_i entry entry_eq
          split at found
          · cases found
          · rename_i named
            first
              | exact letCase rfl entry_eq named found
              | exact letCase ‹declaration.value = _› entry_eq named found
        · cases found
  | increment _ incrementing _ induction =>
      intro heap locals id reversed object capacity elements ground heapFresh sub baseSub holds
        readId belowState lookup payload_eq elementsGround found
      have incrementing' : CertiLean.Runtime.Increment _ _ _ _ _ _ := incrementing
      cases incrementing' with
      | persistent =>
          simp only [groundPushes?] at found
          exact induction heapFresh sub baseSub holds readId belowState lookup payload_eq
            elementsGround found
      | taggedChecked => simp [groundPushes?] at found
      | heap => simp [groundPushes?] at found
  | _ =>
      intro heap locals id reversed object capacity elements ground _ _ _ _ _ _ _ _ _ found
      simp [groundPushes?] at found

/-- A constructor `let` with fields or an empty array for which `groundAlloc?` reads `ground`, at a
runtime whose literals, boxes and byte order are those of the 64-bit little-endian runtime, with
`GroundCallsIn` for `refs`, `GroundPaps`, `ArraySteps` and `ByteArrayMkSteps`, evaluated in a state
whose heap lies below its next address and whose locals hold `locals` in a heap `heap` whose objects
the state has, followed by a run of the rest of the body, returns a value that is `ground` in the
objects of `heap` and those that the run allocated, a final heap that keeps every object of the
state and lies below its next address. -/
theorem groundAlloc?_returns
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps primitives.call)
    (bytes : ByteArrayMkSteps primitives.call)
    {heap : Heap} {locals : List (FVarId × GroundLocal)}
    {state state' : (CertiLean.Runtime.model primitives).State}
    {declaration : LetDecl .impure} {next : Code .impure}
    {result : (CertiLean.Runtime.model primitives).Value} {joins : JoinEnv}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)} {ground : GroundValue}
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state declaration.type
      declaration.value state' result)
    (run : Exec (CertiLean.Runtime.model primitives) joins
      ((CertiLean.Runtime.model primitives).write state' declaration.fvarId result) next
      outcome)
    (below : state.HeapBelowNext)
    (sub : ∀ address object, heap address = some object → state.heap address = some object)
    (holds : LocalsHold functions heap locals state)
    (found : groundAlloc? functions refs locals declaration next = some ground) :
    ∃ (value : Value) (final : CertiLean.Runtime.State),
      outcome = .returned value final ∧
        SourceGround functions (withAllocated heap state.heap final.heap) value ground ∧
        (∀ address object, state.heap address = some object →
          final.heap address = some object) ∧ final.HeapBelowNext := by
  have fresh : state.heap state.next = none := by
    cases lookup : state.heap state.next with
    | none => rfl
    | some object => exact absurd (below _ _ lookup) (Nat.lt_irrefl _)
  obtain ⟨fvarId, binderName, type, value⟩ := declaration
  cases value with
  | ctor info arguments =>
      simp only [groundAlloc?] at found
      split at found
      · cases found
      · rename_i notScalar
        obtain ⟨objects, mapped, sets⟩ := Option.bind_eq_some_iff.mp found
        cases evaluation with
        | constructor evaluated allocation =>
            rename_i values
            have allocated :=
              (CertiLean.Runtime.ConstructorAllocation.reference_iff
                (Bool.eq_false_iff.mpr notScalar)).mp allocation
            have state_eq := congrArg Prod.fst allocated
            have result_eq := congrArg Prod.snd allocated
            dsimp only at state_eq result_eq
            subst state_eq
            subst result_eq
            have fieldsGround := groundArgs_eval evaluated holds mapped
            refine groundSets?_returns byteOrder_eq fresh sub fieldsGround run ?_ ?_
              (allocate_grows below _)
              (CertiLean.Runtime.State.allocate_heapBelowNext _ _ below)
              (CertiLean.Runtime.State.allocate_lookup state
                (HeapObject.initialConstructor info values)) rfl rfl sets
            · intro other scalar entry_eq other_ne
              obtain ⟨value, read, entryHolds⟩ := holds other _ entry_eq
              simp only [GroundLocal.Holds] at entryHolds
              subst entryHolds
              change (CertiLean.Runtime.State.write _ fvarId _).read other = _
              rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ other_ne]
              exact read
            · change (CertiLean.Runtime.State.write _ fvarId _).read fvarId = _
              rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl]
              rfl
  | fap name arguments =>
      simp only [groundAlloc?] at found
      split at found
      · rename_i names
        obtain ⟨empty, freshId⟩ := names
        cases evaluation with
        | fullApply _ call =>
            rename_i values _
            have step : ∃ type capacity, values = [type, Value.tagged capacity] ∧
                Source.Model.CapacityFits capacity ∧
                (state', result) = state.allocate (Source.Model.arrayObject capacity []) := by
              rcases empty with rfl | rfl
              · exact arrays .mkEmpty (by decide) call
              · exact arrays .emptyWithCapacity (by decide) call
            obtain ⟨_, capacity, _, _, allocated⟩ := step
            have state_eq := congrArg Prod.fst allocated
            have result_eq := congrArg Prod.snd allocated
            dsimp only at state_eq result_eq
            subst state_eq
            subst result_eq
            have heapFresh : heap state.next = none := by
              cases lookup : heap state.next with
              | none => rfl
              | some object => simp [sub _ _ lookup] at fresh
            have freshId' := Option.isNone_iff_eq_none.mp freshId
            refine groundPushes?_returns literal boxing byteOrder_eq calls paps arrays bytes fresh
              sub run heapFresh (sub_withAllocated sub _) (allocate_grows below _)
              (fun other entry entry_eq => ?_) ?_
              (CertiLean.Runtime.State.allocate_heapBelowNext _ _ below)
              (CertiLean.Runtime.State.allocate_lookup state
                (Source.Model.arrayObject capacity [])) rfl .nil found
            · obtain ⟨value, read, entryHolds⟩ := holds other entry entry_eq
              refine ⟨value, ?_, entryHolds⟩
              change (CertiLean.Runtime.State.write _ fvarId _).read other = _
              rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
                (groundLookup_name_ne freshId' entry_eq)]
              exact read
            · change (CertiLean.Runtime.State.write _ fvarId _).read fvarId = _
              rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl]
              rfl
      · cases found
  | _ => simp [groundAlloc?] at found

/-- A read of a constant for which `groundRead?` reads `ground`, at a runtime whose literals, boxes
and byte order are those of the 64-bit little-endian runtime, with `GroundCallsIn` for `refs`,
`GroundPaps`, `ArraySteps` and `ByteArrayMkSteps`, evaluated in a state whose heap lies below its
next address and whose locals hold `locals` in a heap `heap` whose objects the state has, followed
by a run of the rest of the body, returns a value that is `ground` in the objects of `heap` and
those that the run allocated, a final heap that keeps every object of the state and lies below its
next address. The read returns an array that it allocated (`GroundCallsIn` at the empty heap), of
boxed elements. -/
theorem groundRead?_returns
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps primitives.call)
    (bytes : ByteArrayMkSteps primitives.call)
    {heap : Heap} {locals : List (FVarId × GroundLocal)}
    {state state' : (CertiLean.Runtime.model primitives).State}
    {declaration : LetDecl .impure} {next : Code .impure}
    {result : (CertiLean.Runtime.model primitives).Value} {joins : JoinEnv}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)} {ground : GroundValue}
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state declaration.type
      declaration.value state' result)
    (run : Exec (CertiLean.Runtime.model primitives) joins
      ((CertiLean.Runtime.model primitives).write state' declaration.fvarId result) next
      outcome)
    (below : state.HeapBelowNext)
    (sub : ∀ address object, heap address = some object → state.heap address = some object)
    (holds : LocalsHold functions heap locals state)
    (found : groundRead? functions refs locals declaration next = some ground) :
    ∃ (value : Value) (final : CertiLean.Runtime.State),
      outcome = .returned value final ∧
        SourceGround functions (withAllocated heap state.heap final.heap) value ground ∧
        (∀ address object, state.heap address = some object →
          final.heap address = some object) ∧ final.HeapBelowNext := by
  obtain ⟨fvarId, binderName, type, value⟩ := declaration
  cases value with
  | fap name arguments =>
      simp only [groundRead?] at found
      split at found
      · rename_i conditions
        obtain ⟨empty, freshId⟩ := conditions
        split at found
        · rename_i elements refs_eq
          split at found
          · rename_i bytesSome
            obtain ⟨data, bytes_eq⟩ := Option.isSome_iff_exists.mp bytesSome
            cases evaluation with
            | fullApply evaluated call =>
                rw [List.isEmpty_iff.mp empty] at evaluated
                cases evaluated
                have emptySub : ∀ address object, (fun _ => none : Heap) address = some object →
                    state.heap address = some object := fun _ _ lookup => by cases lookup
                obtain ⟨locals_eq, grows, below', resultGround⟩ :=
                  calls (grounds := []) refs_eq emptySub .nil call below
                cases resultGround with
                | array lookup payload_eq elementsGround =>
                    simp only [withAllocated] at lookup
                    split at lookup
                    · cases lookup
                    · rename_i fresh
                      have freshId' := Option.isNone_iff_eq_none.mp freshId
                      refine groundPushes?_returns literal boxing byteOrder_eq calls paps arrays
                        bytes fresh sub run ?_ (sub_withAllocated sub _) grows
                        (fun other entry entry_eq => ?_) ?_ below' lookup payload_eq ?_ found
                      · refine Option.eq_none_iff_forall_ne_some.mpr fun object heapLookup => ?_
                        simp [sub _ _ heapLookup] at fresh
                      · obtain ⟨value, read, entryHolds⟩ :=
                          holds.mono locals_eq (fun _ _ lookup => lookup) other entry entry_eq
                        exact ⟨value, (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
                          (groundLookup_name_ne freshId' entry_eq)).trans read, entryHolds⟩
                      · exact (CertiLean.Runtime.State.read_write _ _ _ _).trans (ite_eq_left rfl)
                      · rw [List.reverse_reverse]
                        exact SourceFields.of_groundBytes? heap bytes_eq elementsGround
          · cases found
        · cases found
      · cases found
  | _ => simp [groundRead?] at found

/-- **The value of a ground body, in the objects it allocated.** For a runtime whose literals and
boxes are those of the 64-bit little-endian runtime (`literal`, `boxing`, `byteOrder_eq`), with
`GroundCallsIn` for `refs`, `GroundPaps`, `ArraySteps` and `ByteArrayMkSteps`, every run of a body
for which `groundOf? functions refs locals` reads `ground`, from a state whose heap lies below its
next address and whose locals hold `locals` in a heap `heap` whose objects the state has, returns a
value that is `ground` in the objects of `heap` and those that the run allocated (`withAllocated
heap`), a final heap that keeps every object of the state and lies below its next address. It holds
for every program, body and state. -/
theorem groundOf?_returns_withAllocated
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps primitives.call)
    (bytes : ByteArrayMkSteps primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (run : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {heap : Heap} {locals : List (FVarId × GroundLocal)} {ground : GroundValue},
      (∀ address object, heap address = some object → state.heap address = some object) →
      state.HeapBelowNext → LocalsHold functions heap locals state →
        groundOf? functions refs locals code = some ground →
      ∃ (value : Value) (final : CertiLean.Runtime.State),
        outcome = .returned value final ∧
          SourceGround functions (withAllocated heap state.heap final.heap) value ground ∧
          (∀ address object, state.heap address = some object →
            final.heap address = some object) ∧ final.HeapBelowNext := by
  induction run with
  | letStep evaluation next induction =>
      intro heap locals ground sub below holds found
      simp only [groundOf?] at found
      split at found
      · rename_i entry entry_eq
        split at found
        · rename_i ground' read
          cases found
          obtain ⟨locals_eq, grows, below', entryHolds⟩ :=
            groundLet?_eval literal boxing byteOrder_eq (fun called => calls called sub) paps
              evaluation sub below holds entry_eq
          obtain ⟨value, final, outcome_eq, valueGround, finalGrows, finalBelow⟩ :=
            induction (withAllocated_le sub grows) below'
              ((holds.mono locals_eq (sub_withAllocated sub _)).write _ entryHolds) read
          exact ⟨value, final, outcome_eq,
            SourceGround.mono (withAllocated_sub (fun _ _ lookup => lookup) grows finalGrows)
              valueGround,
            fun address object lookup => finalGrows address object (grows address object lookup),
            finalBelow⟩
        · exact groundRead?_returns literal boxing byteOrder_eq calls paps arrays bytes evaluation
            next below sub holds found
      · exact groundAlloc?_returns literal boxing byteOrder_eq calls paps arrays bytes evaluation
          next below sub holds found
  | increment _ incrementing _ induction =>
      intro heap locals ground sub below holds found
      have incrementing' : CertiLean.Runtime.Increment _ _ _ _ _ _ := incrementing
      cases incrementing' with
      | persistent =>
          simp only [groundOf?] at found
          exact induction sub below holds found
      | taggedChecked => simp [groundOf?] at found
      | heap => simp [groundOf?] at found
  | «return» read =>
      intro heap locals ground sub below holds found
      simp only [groundOf?] at found
      split at found
      · rename_i entry_eq
        cases found
        obtain ⟨value, read', entryHolds⟩ := holds _ _ entry_eq
        have value_eq := Option.some.inj (read.symm.trans read')
        subst value_eq
        exact ⟨_, _, rfl, SourceGround.mono (sub_withAllocated sub _) entryHolds,
          fun _ _ lookup => lookup, below⟩
      · cases found
  | _ =>
      intro heap locals ground _ _ _ found
      simp [groundOf?] at found

/-- **The value of a ground body.** For a runtime whose literals and boxes are those of the 64-bit
little-endian runtime (`literal`, `boxing`, `byteOrder_eq`), with `GroundCallsIn` for `refs`,
`GroundPaps`, `ArraySteps` and `ByteArrayMkSteps`, every run of a body for which `groundOf?
functions refs locals` reads `ground`, from a state whose heap lies below its next address and whose
locals hold `locals` in its heap, returns a value that is `ground` in its final heap, a final heap
that keeps every object of the state and lies below its next address. It holds for every program,
body and state. `GroundCalls` for `refs` is not enough: a call between the pushes of an array with
only `GroundCall` may return the array that the pushes build (`GroundCallIn`). -/
theorem groundOf?_returns
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (byteOrder_eq : primitives.byteOrder = .little)
    {refs : Name → Option GroundValue} (calls : GroundCallsIn functions primitives refs)
    (paps : GroundPaps functions primitives.partialApply) (arrays : ArraySteps primitives.call)
    (bytes : ByteArrayMkSteps primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure} {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (run : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    ∀ {locals : List (FVarId × GroundLocal)} {ground : GroundValue},
      state.HeapBelowNext → LocalsHold functions state.heap locals state →
        groundOf? functions refs locals code = some ground →
      ∃ (value : Value) (final : CertiLean.Runtime.State),
        outcome = .returned value final ∧ SourceGround functions final.heap value ground ∧
          (∀ address object, state.heap address = some object →
            final.heap address = some object) ∧ final.HeapBelowNext := by
  intro locals ground below holds found
  obtain ⟨value, final, outcome_eq, valueGround, grows, finalBelow⟩ :=
    groundOf?_returns_withAllocated literal boxing byteOrder_eq calls paps arrays bytes run
      (fun _ _ lookup => lookup) below holds found
  exact ⟨value, final, outcome_eq,
    SourceGround.mono (withAllocated_le (fun _ _ lookup => lookup) grows) valueGround, grows,
    finalBelow⟩

end Runs

end CertiLean.EmitC.ToClight
