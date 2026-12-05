/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.Value
import LeanCodegen.Tactic.Kernel

/-!
# Scalar rows of generated C parameters

A generated C function takes each unboxed integer parameter in one of five rows
of `Runtime.Scalar`: `UInt8` (also the representation of `Bool`), `UInt16`,
`UInt32`, `UInt64` and `USize`. `ScalarRow` names the row, with its impure
LCNF type, its Surface-C type, its LP64 Clight type and memory chunk.
`scalarValue` is the Clight value of a scalar: the value the concrete value
relation relates to it (`valueRelation_scalarValue`).

`ScalarRow.ofImpureType?` reads the row off an impure LCNF type by matching
the constant; `ScalarRow.eq_of_ofImpureType?` shows the reading sound, so a
check on recorded types can return rows. The remaining theorems are the facts
the function entry needs about a row: the emitter and Clight types of the row
(`ofImpureType_eq`, `ofType_eq`), its by-value access (`accessMode_eq`,
`byValueType`), and that the value of every scalar of the row is canonical
for its Clight type (`canonical`).
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- The integer rows of `Runtime.Scalar` a generated C parameter can carry. -/
inductive ScalarRow where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  deriving DecidableEq, Repr

namespace ScalarRow

/-- The impure LCNF type of a row. -/
def impureType : ScalarRow → Expr
  | .uint8 => ImpureType.uint8
  | .uint16 => ImpureType.uint16
  | .uint32 => ImpureType.uint32
  | .uint64 => ImpureType.uint64
  | .usize => ImpureType.usize

/-- The Surface-C type the emitter gives a row. -/
def surfaceType : ScalarRow → Surface.CType
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .size

/-- The LP64 Clight type of a row. -/
def ctype : ScalarRow → Clight.CType
  | .uint8 => .int .i8 .unsigned Clight.noAttr
  | .uint16 => .int .i16 .unsigned Clight.noAttr
  | .uint32 => .int .i32 .unsigned Clight.noAttr
  | .uint64 => .long .unsigned Clight.noAttr
  | .usize => .long .unsigned Clight.noAttr

/-- The memory chunk of the Clight type of a row. -/
def chunk : ScalarRow → Clight.MemoryChunk
  | .uint8 => .int8Unsigned
  | .uint16 => .int16Unsigned
  | .uint32 => .int32
  | .uint64 => .int64
  | .usize => .int64

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The row whose impure type is the constant `name`, if any; the names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesDecEq`). -/
def ofTypeName (name : Name) : Option ScalarRow :=
  if name = ``UInt8 then some .uint8
  else if name = ``UInt16 then some .uint16
  else if name = ``UInt32 then some .uint32
  else if name = ``UInt64 then some .uint64
  else if name = ``USize then some .usize
  else none

end ByteComparisons

/-- The row of an impure LCNF type, if it is one of the five integer types. -/
def ofImpureType? : Expr → Option ScalarRow
  | .const name [] => ofTypeName name
  | _ => none

/-- `ofImpureType?` is sound: the type is the impure type of the row it reads. -/
theorem eq_of_ofImpureType? {type : Expr} {row : ScalarRow}
    (read : ofImpureType? type = some row) : type = row.impureType := by
  match type, read with
  | .const name [], read =>
      simp only [ofImpureType?, ofTypeName] at read
      repeat' split at read
      all_goals
        first
        | (cases read; done)
        | (cases read
           subst_vars
           rfl)

/-- The row of a scalar value, if it is an integer scalar. -/
def ofScalar : LeanCodegen.Runtime.Scalar → Option ScalarRow
  | .uint8 _ => some .uint8
  | .uint16 _ => some .uint16
  | .uint32 _ => some .uint32
  | .uint64 _ => some .uint64
  | .usize _ => some .usize
  | .floatBits _ | .float32Bits _ => none

/-- The emitter gives the impure type of a row the Surface-C type of the row. -/
theorem ofImpureType_eq (row : ScalarRow) :
    Direct.ofImpureType row.impureType = .ok row.surfaceType := by
  cases row <;> rfl

/-- The LP64 lowering gives the Surface-C type of a row the Clight type of the row. -/
theorem ofType_eq (row : ScalarRow) :
    ToClight.ofType LP64ClightContext.context row.surfaceType = .ok row.ctype := by
  cases row <;> kernel_rfl

/-- The Clight type of a row is accessed by value with the chunk of the row. -/
theorem accessMode_eq (row : ScalarRow) :
    accessMode row.ctype = .byValue row.chunk := by
  cases row <;> rfl

/-- The Clight type of a row is a by-value type. -/
theorem byValueType (row : ScalarRow) : ClightSemantics.ByValueType row.ctype := by
  cases row
  · exact .int _ _ _
  · exact .int _ _ _
  · exact .int _ _ _
  · exact .long _ _
  · exact .long _ _

/-- Whether a Clight type is the Clight type of a row. -/
def isCType : ScalarRow → Clight.CType → Bool
  | .uint8, .int .i8 .unsigned attr => attr == Clight.noAttr
  | .uint16, .int .i16 .unsigned attr => attr == Clight.noAttr
  | .uint32, .int .i32 .unsigned attr => attr == Clight.noAttr
  | .uint64, .long .unsigned attr => attr == Clight.noAttr
  | .usize, .long .unsigned attr => attr == Clight.noAttr
  | _, _ => false

/-- `isCType` is sound: a type it accepts is the Clight type of the row. -/
theorem eq_of_isCType {row : ScalarRow} {type : Clight.CType}
    (accepted : row.isCType type = true) : type = row.ctype := by
  unfold isCType at accepted
  split at accepted <;> simp_all [ctype]

/-- The emitter's type of a row is not the object-pointer type. -/
theorem surfaceType_ne_leanObjectPointer (row : ScalarRow) :
    row.surfaceType ≠ .leanObjectPointer := by
  intro same
  cases row <;> simp [surfaceType, Surface.CType.leanObjectPointer] at same

end ScalarRow

/-- The Clight value of a scalar: integers below 32 bits zero-extended to an `int`. -/
def scalarValue : LeanCodegen.Runtime.Scalar → Value
  | .uint8 value => .int value.toUInt32
  | .uint16 value => .int value.toUInt32
  | .uint32 value => .int value
  | .uint64 value => .long value
  | .usize value => .long value
  | .floatBits bits => .float bits
  | .float32Bits bits => .single bits

open LeanCodegen.CompCert.V318.Concrete.Runtime in
/-- The concrete value relation relates every scalar to its Clight value. -/
theorem valueRelation_scalarValue (blocks : SourceAddress → Block)
    (scalar : LeanCodegen.Runtime.Scalar) :
    ValueRelation blocks (.scalar scalar) (scalarValue scalar) := by
  cases scalar
  · exact .uint8 _
  · exact .uint16 _
  · exact .uint32 _
  · exact .uint64 _
  · exact .usize _
  · exact .floatBits _
  · exact .float32Bits _

namespace ScalarRow

/-- A scalar whose impure type is that of a row is a scalar of the row. -/
theorem ofScalar_of_impureType {scalar : LeanCodegen.Runtime.Scalar} {row : ScalarRow}
    (typed : scalar.impureType = row.impureType) : ofScalar scalar = some row := by
  cases scalar <;> cases row <;>
    first
    | rfl
    | (simp [LeanCodegen.Runtime.Scalar.impureType, impureType, ImpureType.uint8,
          ImpureType.uint16, ImpureType.uint32, ImpureType.uint64, ImpureType.usize,
          ImpureType.float, ImpureType.float32] at typed)

/-- The Clight value of every scalar of a row is canonical for the row's Clight type. -/
theorem canonical {scalar : LeanCodegen.Runtime.Scalar} {row : ScalarRow}
    (read : ofScalar scalar = some row) :
    Scalar.CanonicalFor row.ctype (scalarValue scalar) := by
  cases scalar <;> cases read
  · simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, ctype,
      scalarValue]
  · simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, ctype,
      scalarValue]
  · simp [Scalar.CanonicalFor, ctype, scalarValue]
  · simp [Scalar.CanonicalFor, ctype, scalarValue]
  · simp [Scalar.CanonicalFor, ctype, scalarValue]

end ScalarRow

end LeanCodegen.EndToEnd
