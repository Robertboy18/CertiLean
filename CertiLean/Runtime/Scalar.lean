/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount

/-!
# Scalar fields of constructor objects

`ByteOrder` is the native byte order of the target. `Scalar.impureType` gives the impure
LCNF type of a runtime scalar, and `Scalar.storedBytes?` its bytes in the scalar region of a
constructor object: little-endian (`Scalar.storedBytesLE?`), reversed for big-endian, and
`none` for `USize`, which lives in the machine-word region.

`replaceRange` overwrites a slice of a list; `HeapObject.withScalarBytes` applies it to the
scalar bytes of a constructor, which keeps the object valid when the slice is in bounds
(`HeapObject.withScalarBytes_valid`). `ScalarProjection` and `ScalarSet` are the relations
for reading and writing one typed scalar: the word index must point just past the object
and `USize` fields, the scalar must match the field type, and its bytes must lie inside the
scalar region. A projection leaves the state unchanged; a write keeps a state well formed
(`ScalarSet.preserves_wellFormed`), and `ScalarSet.project` reads the written scalar back at
the same position. `Runtime.Model` installs both relations, at the byte order of its
`Primitives`, as the scalar projection and scalar write of the runtime model.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean
open Lean.Compiler.LCNF

/-- The native byte order of the target: little-endian or big-endian. -/
inductive ByteOrder where
  | little
  | big
  deriving Repr

/--
The impure LCNF type represented by a concrete scalar runtime value.
-/
def Scalar.impureType : Scalar → Expr
  | .uint8 _ => ImpureType.uint8
  | .uint16 _ => ImpureType.uint16
  | .uint32 _ => ImpureType.uint32
  | .uint64 _ => ImpureType.uint64
  | .usize _ => ImpureType.usize
  | .floatBits _ => ImpureType.float
  | .float32Bits _ => ImpureType.float32

/--
Little-endian bytes stored by the scalar constructor accessors.

`usize` fields occupy the separate machine-word region and therefore do not
have a scalar-byte encoding here.
-/
def Scalar.storedBytesLE? : Scalar → Option (List UInt8)
  | .uint8 value =>
      some [value]
  | .uint16 value =>
      some [
        value.toUInt8,
        (value >>> 8).toUInt8
      ]
  | .uint32 value =>
      some [
        value.toUInt8,
        (value >>> 8).toUInt8,
        (value >>> 16).toUInt8,
        (value >>> 24).toUInt8
      ]
  | .uint64 value =>
      some [
        value.toUInt8,
        (value >>> 8).toUInt8,
        (value >>> 16).toUInt8,
        (value >>> 24).toUInt8,
        (value >>> 32).toUInt8,
        (value >>> 40).toUInt8,
        (value >>> 48).toUInt8,
        (value >>> 56).toUInt8
      ]
  | .usize _ =>
      none
  | .floatBits bits =>
      some [
        bits.toUInt8,
        (bits >>> 8).toUInt8,
        (bits >>> 16).toUInt8,
        (bits >>> 24).toUInt8,
        (bits >>> 32).toUInt8,
        (bits >>> 40).toUInt8,
        (bits >>> 48).toUInt8,
        (bits >>> 56).toUInt8
      ]
  | .float32Bits bits =>
      some [
        bits.toUInt8,
        (bits >>> 8).toUInt8,
        (bits >>> 16).toUInt8,
        (bits >>> 24).toUInt8
      ]

/-- The bytes of `scalar` in the scalar region of a constructor under `byteOrder`: the
little-endian bytes `storedBytesLE?`, reversed for big-endian, and `none` for `USize`. -/
def Scalar.storedBytes? (byteOrder : ByteOrder)
    (scalar : Scalar) : Option (List UInt8) :=
  match byteOrder with
  | .little => scalar.storedBytesLE?
  | .big => scalar.storedBytesLE?.map List.reverse

/-- `scalar` has the impure LCNF type `type`. -/
def Scalar.MatchesType (scalar : Scalar) (type : Expr) : Prop :=
  scalar.impureType = type

/-- `values` with the elements from position `offset` on overwritten by `replacement`: the first
`offset` elements, then `replacement`, then the elements from position
`offset + replacement.length` on. -/
def replaceRange
    (values : List α) (offset : Nat) (replacement : List α) : List α :=
  values.take offset ++ replacement ++
    values.drop (offset + replacement.length)

/-- An in-bounds `replaceRange` (`offset + replacement.length ≤ values.length`) keeps the length of
`values`. -/
theorem List.length_replaceRange
    (values replacement : List α) (offset : Nat)
    (hbound : offset + replacement.length ≤ values.length) :
    (replaceRange values offset replacement).length = values.length := by
  have hoffset : offset ≤ values.length := by omega
  simp [replaceRange, List.length_take_of_le hoffset,
    List.length_drop]
  omega

/-- After an in-bounds `replaceRange` (`offset + replacement.length ≤ values.length`), the
`replacement.length` elements from position `offset` are `replacement`. -/
theorem List.read_replaceRange
    (values replacement : List α) (offset : Nat)
    (hbound : offset + replacement.length ≤ values.length) :
    ((replaceRange values offset replacement).drop offset).take
        replacement.length =
      replacement := by
  have hoffset : offset ≤ values.length := by omega
  simp [replaceRange, List.length_take_of_le hoffset]

/-- For a constructor object, overwrite its scalar bytes from position `offset` with `bytes`
(`replaceRange`); the header and the object and `USize` fields are unchanged, and any other object
is returned as is. -/
def HeapObject.withScalarBytes
    (object : HeapObject) (offset : Nat) (bytes : List UInt8) : HeapObject :=
  match object.payload with
  | .constructor objectFields usizeFields scalarBytes =>
      { object with
        payload :=
          .constructor objectFields usizeFields
            (replaceRange scalarBytes offset bytes) }
  | _ => object

/-- Overwriting the scalar bytes of a valid constructor object stays valid under `limits` when
`offset + bytes.length` is at most the length of its scalar region. -/
theorem HeapObject.withScalarBytes_valid
    (object : HeapObject) (offset : Nat) (bytes : List UInt8)
    (hobject : object.Valid limits)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hbound : offset + bytes.length ≤ scalarBytes.length) :
    (object.withScalarBytes offset bytes).Valid limits := by
  unfold HeapObject.Valid at hobject ⊢
  rw [hpayload] at hobject
  simpa [HeapObject.withScalarBytes, hpayload,
    List.length_replaceRange _ _ _ hbound] using hobject

/--
Read one typed scalar from the byte region of a constructor object.

The first LCNF argument is the word index used by the C emitter. In the
separated logical layout, it must point just past the object and `USize`
regions.
-/
inductive ScalarProjection (byteOrder : ByteOrder) :
    Nat → Nat → Expr → Value → State → State → Value → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hindex :
        wordIndex = objectFields.length + usizeFields.length)
      (htype : scalar.MatchesType resultType)
      (hbytes : scalar.storedBytes? byteOrder = some bytes)
      (hbound : offset + bytes.length ≤ scalarBytes.length)
      (hslice :
        (scalarBytes.drop offset).take bytes.length = bytes) :
      ScalarProjection byteOrder wordIndex offset resultType (.heap address)
        state state (.scalar scalar)

/-- Write one typed scalar into the byte region of a constructor object. -/
inductive ScalarSet (byteOrder : ByteOrder) :
    Value → Nat → Nat → Value → Expr → State → State → Prop where
  | constructor
      (hlookup : state.heap address = some object)
      (hpayload :
        object.payload =
          .constructor objectFields usizeFields scalarBytes)
      (hindex :
        wordIndex = objectFields.length + usizeFields.length)
      (htype : scalar.MatchesType type)
      (hbytes : scalar.storedBytes? byteOrder = some bytes)
      (hbound : offset + bytes.length ≤ scalarBytes.length) :
      ScalarSet byteOrder (.heap address) wordIndex offset
        (.scalar scalar) type
        state
        (state.replaceObject address <|
          object.withScalarBytes offset bytes)

/-- A scalar projection leaves the state unchanged. -/
theorem ScalarProjection.preservesState
    (hprojection :
      ScalarProjection byteOrder wordIndex offset resultType object
        state state' result) :
    state' = state := by
  cases hprojection
  rfl

/-- A scalar write keeps a state well formed under `limits`. -/
theorem ScalarSet.preserves_wellFormed
    (hset :
      ScalarSet byteOrder object wordIndex offset value type state state')
    (hstate : state.WellFormed limits) :
    state'.WellFormed limits := by
  cases hset with
  | constructor hlookup hpayload _ _ _ hbound =>
      exact State.replaceObject_wellFormed
        state _ _ _ hstate hlookup
        (HeapObject.withScalarBytes_valid
          _ _ _ (hstate.validObjects _ _ hlookup)
          hpayload hbound)

private theorem scalarSet_project_constructor
    (state : State) (address : Address) (object : HeapObject)
    (objectFields : List Value) (usizeFields : List UInt64)
    (scalarBytes bytes : List UInt8)
    (wordIndex offset : Nat) (scalar : Scalar) (type : Expr)
    (byteOrder : ByteOrder)
    (hpayload :
      object.payload =
        .constructor objectFields usizeFields scalarBytes)
    (hindex :
      wordIndex = objectFields.length + usizeFields.length)
    (htype : scalar.MatchesType type)
    (hbytes : scalar.storedBytes? byteOrder = some bytes)
    (hbound : offset + bytes.length ≤ scalarBytes.length) :
    ScalarProjection byteOrder wordIndex offset type (.heap address)
      (state.replaceObject address <|
        object.withScalarBytes offset bytes)
      (state.replaceObject address <|
        object.withScalarBytes offset bytes)
      (.scalar scalar) := by
  apply ScalarProjection.constructor
    (object := object.withScalarBytes offset bytes)
    (objectFields := objectFields)
    (usizeFields := usizeFields)
    (scalarBytes := replaceRange scalarBytes offset bytes)
    (bytes := bytes)
  · simp [State.replaceObject]
  · simp [HeapObject.withScalarBytes, hpayload]
  · exact hindex
  · exact htype
  · exact hbytes
  · simpa [List.length_replaceRange _ _ _ hbound] using hbound
  · exact List.read_replaceRange scalarBytes bytes offset hbound

/--
A scalar written through the constructor accessor can be read back
through the matching accessor at the same layout position.
-/
theorem ScalarSet.project
    (hset :
      ScalarSet byteOrder object wordIndex offset (.scalar scalar) type
        state state') :
    ScalarProjection byteOrder wordIndex offset type object
      state' state' (.scalar scalar) := by
  cases hset with
  | constructor hlookup hpayload hindex htype hbytes hbound =>
      exact scalarSet_project_constructor
        _ _ _ _ _ _ _ _ _ _ _ _
        hpayload hindex htype hbytes hbound

end CertiLean.Runtime

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `else_eq` lemmas below. -/
attribute [local simp] CertiLean.Runtime.HeapObject.withScalarBytes._sparseCasesOn_1.else_eq
  CertiLean.Runtime.Scalar.impureType
