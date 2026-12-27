/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Value
public import CertiLean.Contract.Rows.Generate.FloatRows
public import CertiLean.EmitC.NameBytes

/-!
# The header rows of the source model

The externs whose `lean.h` functions have a theorem on unboxed integer, `Bool` and floating-point
arguments, as a plain list of rows (`Row`): the extern name, the `lean.h` symbol, the kinds of the
arguments and of the result (`RowKind`), and the kernel function of the extern on the words of the
arguments (`Row.eval`).

* `ScalarKind`, `ScalarKind.Word`: the `uint8_t` ... `size_t` words.
* `RowKind`, `RowKind.Word`, `RowKind.Words`: a machine word, or a `double` or `float` given by its
  bits, and the words of a list of kinds as nested pairs.
* `boolOf?`, `boolOf?_map`: the `Bool` of a `uint8_t` word (a `Bool` argument).
* `Rows.uint8Add` ... `Rows.float32ToFloat`: the 268 rows. The 100 rows of `UInt8` to `USize`
  are generated from the widths and the operations (`unsigned_source_rows`,
  `Tactic.Header.Generate`), the 15 rows of the comparisons of `Int8`, …, `Int64` and `ISize` from
  the signed types and the comparisons (`signed_compare_source_rows`,
  `Tactic.Header.Generate.Signed`), the 20 rows of their bitwise operations `land`, `lor`,
  `xor` and `complement` from the signed types and those operations, with the 10 rows of the
  shifts of `Int8` … `ISize`, the 5 rows of `abs` and the 10 rows of `div` and `mod` of `Int8` …
  `ISize` (`signed_bitwise_source_rows`), the 12 rows of `ISize` as the
  64-bit word (`add`, `sub`, `mul`, `neg` and the conversions from and to `Int8` … `Int64`) from
  the one table `Tactic.Header.Generate.wordRows` (`isize_word_source_rows`), and the 58 rows of
  `Float` and `Float32` from the one table `Tactic.Header.Generate.floatRows`
  (`float_source_rows`).
* `rowTable`, `rowNames`, `rowOf? name`, `rowOf?_mem`: the table, its names and the row of a name.

The table holds every `@[header_row]` row of `Tactic.Header.UInt8`, `UInt16`, `UInt32`, `UInt64`,
`USize`, `Signed`, `SignedConversion`, `Bool`, `SignedCompare`, `SignedBitwise`, `SignedShift`,
`SizeShift`, `SignedArithmetic`, `SignedWord`, `LeanFloat`, `LeanFloat32` and `FloatCast`. The
arithmetic of floats and the conversions between the two formats have a row here and no
`@[header_row]` theorem: the C functions return bits that Lean sees only through `Float.ofBits`
(`Contract.Rows.Generate.FloatRows`). The `USize` of a `size_t` word depends on
`System.Platform.numBits`: the rows of `USize`, of `UInt64.toUSize` and of the comparisons,
bitwise operations, shifts, arithmetic and conversions of `ISize` evaluate to `none` unless
`System.Platform.numBits = 64`, a family of rows for 64-bit targets only.
`CertiLeanTest.Header.Rows` checks the table against the attribute rows. The source step of a
row is `Source.Model.Prim.row`, its Clight body `CompCert.V318.Concrete.Runtime.Header.rowBodies`.
-/

@[expose] public section

open Lean

namespace CertiLean.Source

/-- The kind of a machine word of `lean.h`: `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t` or
`size_t` (`Runtime.Scalar.uint8` ... `usize`). -/
inductive ScalarKind where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  deriving Repr

/-- The words of a scalar kind; a `size_t` word is a `UInt64`, the word of
`Runtime.Scalar.usize`. -/
abbrev ScalarKind.Word : ScalarKind → Type
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .usize => UInt64

/-- The kind of an unboxed argument or result of a header row: a machine word (`ScalarKind`), or a
C `double` or `float` given by its bits (`Runtime.Scalar.floatBits`, `Runtime.Scalar.float32Bits`). -/
inductive RowKind where
  | word (kind : ScalarKind)
  | float
  | float32
  deriving Repr

namespace RowKind

instance : Coe ScalarKind RowKind := ⟨.word⟩

/-- `uint8_t`. -/
@[match_pattern] abbrev uint8 : RowKind := .word .uint8

/-- `uint16_t`. -/
@[match_pattern] abbrev uint16 : RowKind := .word .uint16

/-- `uint32_t`. -/
@[match_pattern] abbrev uint32 : RowKind := .word .uint32

/-- `uint64_t`. -/
@[match_pattern] abbrev uint64 : RowKind := .word .uint64

/-- `size_t`. -/
@[match_pattern] abbrev usize : RowKind := .word .usize

/-- The words of a row kind: those of a machine word, the `UInt64` of the bits of a `double` and the
`UInt32` of the bits of a `float`. -/
abbrev Word : RowKind → Type
  | .word kind => kind.Word
  | .float => UInt64
  | .float32 => UInt32

/-- The words of a list of row kinds, one of each kind in order, as nested pairs ending in `Unit`. -/
abbrev Words : List RowKind → Type
  | [] => Unit
  | kind :: kinds => kind.Word × Words kinds

end RowKind

/-- A header row: the extern `name`, its `lean.h` function `symbol`, the kinds of its unboxed
arguments and result, and its kernel function `eval` on the words of the arguments (`none` where
the extern has no result on those words, for a `Bool` argument other than 0 and 1). -/
structure Row where
  name : Name
  symbol : String
  arguments : List RowKind
  result : RowKind
  eval : RowKind.Words arguments → Option result.Word

/-- The `Bool` of the `uint8_t` word `w` (`Bool.toUInt8`): `false` for 0, `true` for 1, `none` for
every other word. -/
def boolOf? (w : UInt8) : Option Bool :=
  if w = 0 then some false else if w = 1 then some true else none

/-- A function of the `Bool` of a word (`boolOf?`) with a result is that function of a `Bool` whose
word (`Bool.toUInt8`) is the word. -/
theorem boolOf?_map {α : Type} {w : UInt8} {f : Bool → α} {r : α}
    (h : (boolOf? w).map f = some r) : ∃ b, w = b.toUInt8 ∧ f b = r := by
  unfold boolOf? at h
  split at h
  next zero => exact ⟨false, zero, Option.some.inj h⟩
  next =>
    split at h
    next one => exact ⟨true, one, Option.some.inj h⟩
    next => cases h

namespace Rows

/-! The 100 rows of `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize`, from `uint8Add` to
`usizeToUInt64`, generated from the widths and the operations by `Tactic.Header.Generate`. -/

unsigned_source_rows

/-- The row of `Int8.add`, the `lean.h` function `lean_int8_add`. -/
def int8Add : Row where
  name := ``Int8.add
  symbol := "lean_int8_add"
  arguments := [.uint8, .uint8]
  result := .uint8
  eval := fun (ws : UInt8 × UInt8 × Unit) =>
    some (Int8.add (Int8.ofUInt8 ws.1) (Int8.ofUInt8 ws.2.1)).toUInt8

/-- The row of `Int8.sub`, the `lean.h` function `lean_int8_sub`. -/
def int8Sub : Row where
  name := ``Int8.sub
  symbol := "lean_int8_sub"
  arguments := [.uint8, .uint8]
  result := .uint8
  eval := fun (ws : UInt8 × UInt8 × Unit) =>
    some (Int8.sub (Int8.ofUInt8 ws.1) (Int8.ofUInt8 ws.2.1)).toUInt8

/-- The row of `Int8.mul`, the `lean.h` function `lean_int8_mul`. -/
def int8Mul : Row where
  name := ``Int8.mul
  symbol := "lean_int8_mul"
  arguments := [.uint8, .uint8]
  result := .uint8
  eval := fun (ws : UInt8 × UInt8 × Unit) =>
    some (Int8.mul (Int8.ofUInt8 ws.1) (Int8.ofUInt8 ws.2.1)).toUInt8

/-- The row of `Int8.neg`, the `lean.h` function `lean_int8_neg`. -/
def int8Neg : Row where
  name := ``Int8.neg
  symbol := "lean_int8_neg"
  arguments := [.uint8]
  result := .uint8
  eval := fun (ws : UInt8 × Unit) => some (Int8.neg (Int8.ofUInt8 ws.1)).toUInt8

/-- The row of `Int16.add`, the `lean.h` function `lean_int16_add`. -/
def int16Add : Row where
  name := ``Int16.add
  symbol := "lean_int16_add"
  arguments := [.uint16, .uint16]
  result := .uint16
  eval := fun (ws : UInt16 × UInt16 × Unit) =>
    some (Int16.add (Int16.ofUInt16 ws.1) (Int16.ofUInt16 ws.2.1)).toUInt16

/-- The row of `Int16.sub`, the `lean.h` function `lean_int16_sub`. -/
def int16Sub : Row where
  name := ``Int16.sub
  symbol := "lean_int16_sub"
  arguments := [.uint16, .uint16]
  result := .uint16
  eval := fun (ws : UInt16 × UInt16 × Unit) =>
    some (Int16.sub (Int16.ofUInt16 ws.1) (Int16.ofUInt16 ws.2.1)).toUInt16

/-- The row of `Int16.mul`, the `lean.h` function `lean_int16_mul`. -/
def int16Mul : Row where
  name := ``Int16.mul
  symbol := "lean_int16_mul"
  arguments := [.uint16, .uint16]
  result := .uint16
  eval := fun (ws : UInt16 × UInt16 × Unit) =>
    some (Int16.mul (Int16.ofUInt16 ws.1) (Int16.ofUInt16 ws.2.1)).toUInt16

/-- The row of `Int16.neg`, the `lean.h` function `lean_int16_neg`. -/
def int16Neg : Row where
  name := ``Int16.neg
  symbol := "lean_int16_neg"
  arguments := [.uint16]
  result := .uint16
  eval := fun (ws : UInt16 × Unit) => some (Int16.neg (Int16.ofUInt16 ws.1)).toUInt16

/-- The row of `Int32.add`, the `lean.h` function `lean_int32_add`. -/
def int32Add : Row where
  name := ``Int32.add
  symbol := "lean_int32_add"
  arguments := [.uint32, .uint32]
  result := .uint32
  eval := fun (ws : UInt32 × UInt32 × Unit) =>
    some (Int32.add (Int32.ofUInt32 ws.1) (Int32.ofUInt32 ws.2.1)).toUInt32

/-- The row of `Int32.sub`, the `lean.h` function `lean_int32_sub`. -/
def int32Sub : Row where
  name := ``Int32.sub
  symbol := "lean_int32_sub"
  arguments := [.uint32, .uint32]
  result := .uint32
  eval := fun (ws : UInt32 × UInt32 × Unit) =>
    some (Int32.sub (Int32.ofUInt32 ws.1) (Int32.ofUInt32 ws.2.1)).toUInt32

/-- The row of `Int32.mul`, the `lean.h` function `lean_int32_mul`. -/
def int32Mul : Row where
  name := ``Int32.mul
  symbol := "lean_int32_mul"
  arguments := [.uint32, .uint32]
  result := .uint32
  eval := fun (ws : UInt32 × UInt32 × Unit) =>
    some (Int32.mul (Int32.ofUInt32 ws.1) (Int32.ofUInt32 ws.2.1)).toUInt32

/-- The row of `Int32.neg`, the `lean.h` function `lean_int32_neg`. -/
def int32Neg : Row where
  name := ``Int32.neg
  symbol := "lean_int32_neg"
  arguments := [.uint32]
  result := .uint32
  eval := fun (ws : UInt32 × Unit) => some (Int32.neg (Int32.ofUInt32 ws.1)).toUInt32

/-- The row of `Int64.add`, the `lean.h` function `lean_int64_add`. -/
def int64Add : Row where
  name := ``Int64.add
  symbol := "lean_int64_add"
  arguments := [.uint64, .uint64]
  result := .uint64
  eval := fun (ws : UInt64 × UInt64 × Unit) =>
    some (Int64.add (Int64.ofUInt64 ws.1) (Int64.ofUInt64 ws.2.1)).toUInt64

/-- The row of `Int64.sub`, the `lean.h` function `lean_int64_sub`. -/
def int64Sub : Row where
  name := ``Int64.sub
  symbol := "lean_int64_sub"
  arguments := [.uint64, .uint64]
  result := .uint64
  eval := fun (ws : UInt64 × UInt64 × Unit) =>
    some (Int64.sub (Int64.ofUInt64 ws.1) (Int64.ofUInt64 ws.2.1)).toUInt64

/-- The row of `Int64.mul`, the `lean.h` function `lean_int64_mul`. -/
def int64Mul : Row where
  name := ``Int64.mul
  symbol := "lean_int64_mul"
  arguments := [.uint64, .uint64]
  result := .uint64
  eval := fun (ws : UInt64 × UInt64 × Unit) =>
    some (Int64.mul (Int64.ofUInt64 ws.1) (Int64.ofUInt64 ws.2.1)).toUInt64

/-- The row of `Int64.neg`, the `lean.h` function `lean_int64_neg`. -/
def int64Neg : Row where
  name := ``Int64.neg
  symbol := "lean_int64_neg"
  arguments := [.uint64]
  result := .uint64
  eval := fun (ws : UInt64 × Unit) => some (Int64.neg (Int64.ofUInt64 ws.1)).toUInt64

/-- The row of `Int8.toInt16`, the `lean.h` function `lean_int8_to_int16`. -/
def int8ToInt16 : Row where
  name := ``Int8.toInt16
  symbol := "lean_int8_to_int16"
  arguments := [.uint8]
  result := .uint16
  eval := fun (ws : UInt8 × Unit) => some (Int8.ofUInt8 ws.1).toInt16.toUInt16

/-- The row of `Int8.toInt32`, the `lean.h` function `lean_int8_to_int32`. -/
def int8ToInt32 : Row where
  name := ``Int8.toInt32
  symbol := "lean_int8_to_int32"
  arguments := [.uint8]
  result := .uint32
  eval := fun (ws : UInt8 × Unit) => some (Int8.ofUInt8 ws.1).toInt32.toUInt32

/-- The row of `Int8.toInt64`, the `lean.h` function `lean_int8_to_int64`. -/
def int8ToInt64 : Row where
  name := ``Int8.toInt64
  symbol := "lean_int8_to_int64"
  arguments := [.uint8]
  result := .uint64
  eval := fun (ws : UInt8 × Unit) => some (Int8.ofUInt8 ws.1).toInt64.toUInt64

/-- The row of `Int16.toInt8`, the `lean.h` function `lean_int16_to_int8`. -/
def int16ToInt8 : Row where
  name := ``Int16.toInt8
  symbol := "lean_int16_to_int8"
  arguments := [.uint16]
  result := .uint8
  eval := fun (ws : UInt16 × Unit) => some (Int16.ofUInt16 ws.1).toInt8.toUInt8

/-- The row of `Int16.toInt32`, the `lean.h` function `lean_int16_to_int32`. -/
def int16ToInt32 : Row where
  name := ``Int16.toInt32
  symbol := "lean_int16_to_int32"
  arguments := [.uint16]
  result := .uint32
  eval := fun (ws : UInt16 × Unit) => some (Int16.ofUInt16 ws.1).toInt32.toUInt32

/-- The row of `Int16.toInt64`, the `lean.h` function `lean_int16_to_int64`. -/
def int16ToInt64 : Row where
  name := ``Int16.toInt64
  symbol := "lean_int16_to_int64"
  arguments := [.uint16]
  result := .uint64
  eval := fun (ws : UInt16 × Unit) => some (Int16.ofUInt16 ws.1).toInt64.toUInt64

/-- The row of `Int32.toInt8`, the `lean.h` function `lean_int32_to_int8`. -/
def int32ToInt8 : Row where
  name := ``Int32.toInt8
  symbol := "lean_int32_to_int8"
  arguments := [.uint32]
  result := .uint8
  eval := fun (ws : UInt32 × Unit) => some (Int32.ofUInt32 ws.1).toInt8.toUInt8

/-- The row of `Int32.toInt16`, the `lean.h` function `lean_int32_to_int16`. -/
def int32ToInt16 : Row where
  name := ``Int32.toInt16
  symbol := "lean_int32_to_int16"
  arguments := [.uint32]
  result := .uint16
  eval := fun (ws : UInt32 × Unit) => some (Int32.ofUInt32 ws.1).toInt16.toUInt16

/-- The row of `Int32.toInt64`, the `lean.h` function `lean_int32_to_int64`. -/
def int32ToInt64 : Row where
  name := ``Int32.toInt64
  symbol := "lean_int32_to_int64"
  arguments := [.uint32]
  result := .uint64
  eval := fun (ws : UInt32 × Unit) => some (Int32.ofUInt32 ws.1).toInt64.toUInt64

/-- The row of `Int64.toInt8`, the `lean.h` function `lean_int64_to_int8`. -/
def int64ToInt8 : Row where
  name := ``Int64.toInt8
  symbol := "lean_int64_to_int8"
  arguments := [.uint64]
  result := .uint8
  eval := fun (ws : UInt64 × Unit) => some (Int64.ofUInt64 ws.1).toInt8.toUInt8

/-- The row of `Int64.toInt16`, the `lean.h` function `lean_int64_to_int16`. -/
def int64ToInt16 : Row where
  name := ``Int64.toInt16
  symbol := "lean_int64_to_int16"
  arguments := [.uint64]
  result := .uint16
  eval := fun (ws : UInt64 × Unit) => some (Int64.ofUInt64 ws.1).toInt16.toUInt16

/-- The row of `Int64.toInt32`, the `lean.h` function `lean_int64_to_int32`. -/
def int64ToInt32 : Row where
  name := ``Int64.toInt32
  symbol := "lean_int64_to_int32"
  arguments := [.uint64]
  result := .uint32
  eval := fun (ws : UInt64 × Unit) => some (Int64.ofUInt64 ws.1).toInt32.toUInt32

/-- The row of `Bool.toUInt16`, the `lean.h` function `lean_bool_to_uint16`. -/
def boolToUInt16 : Row where
  name := ``Bool.toUInt16
  symbol := "lean_bool_to_uint16"
  arguments := [.uint8]
  result := .uint16
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toUInt16

/-- The row of `Bool.toUInt32`, the `lean.h` function `lean_bool_to_uint32`. -/
def boolToUInt32 : Row where
  name := ``Bool.toUInt32
  symbol := "lean_bool_to_uint32"
  arguments := [.uint8]
  result := .uint32
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toUInt32

/-- The row of `Bool.toUInt64`, the `lean.h` function `lean_bool_to_uint64`. -/
def boolToUInt64 : Row where
  name := ``Bool.toUInt64
  symbol := "lean_bool_to_uint64"
  arguments := [.uint8]
  result := .uint64
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toUInt64

/-- The row of `Bool.toUSize`, the `lean.h` function `lean_bool_to_usize`. -/
def boolToUSize : Row where
  name := ``Bool.toUSize
  symbol := "lean_bool_to_usize"
  arguments := [.uint8]
  result := .usize
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toUSize.toUInt64

/-- The row of `Bool.toUInt8`, the `lean.h` function `lean_bool_to_uint8`. -/
def boolToUInt8 : Row where
  name := ``Bool.toUInt8
  symbol := "lean_bool_to_uint8"
  arguments := [.uint8]
  result := .uint8
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toUInt8

/-- The row of `Bool.toInt8`, the `lean.h` function `lean_bool_to_int8`. -/
def boolToInt8 : Row where
  name := ``Bool.toInt8
  symbol := "lean_bool_to_int8"
  arguments := [.uint8]
  result := .uint8
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toInt8.toUInt8

/-- The row of `Bool.toInt16`, the `lean.h` function `lean_bool_to_int16`. -/
def boolToInt16 : Row where
  name := ``Bool.toInt16
  symbol := "lean_bool_to_int16"
  arguments := [.uint8]
  result := .uint16
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toInt16.toUInt16

/-- The row of `Bool.toInt32`, the `lean.h` function `lean_bool_to_int32`. -/
def boolToInt32 : Row where
  name := ``Bool.toInt32
  symbol := "lean_bool_to_int32"
  arguments := [.uint8]
  result := .uint32
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toInt32.toUInt32

/-- The row of `Bool.toInt64`, the `lean.h` function `lean_bool_to_int64`. -/
def boolToInt64 : Row where
  name := ``Bool.toInt64
  symbol := "lean_bool_to_int64"
  arguments := [.uint8]
  result := .uint64
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toInt64.toUInt64

/-- The row of `Bool.toISize`, the `lean.h` function `lean_bool_to_isize`. -/
def boolToISize : Row where
  name := ``Bool.toISize
  symbol := "lean_bool_to_isize"
  arguments := [.uint8]
  result := .usize
  eval := fun (ws : UInt8 × Unit) => (boolOf? ws.1).map fun b => b.toISize.toUSize.toUInt64

/-! The 15 rows of the comparisons of `Int8`, `Int16`, `Int32`, `Int64` and `ISize`, from
`int8DecEq` to `isizeDecLe`, generated from the signed types and the comparisons by
`Tactic.Header.Generate.Signed`; the rows of `ISize` are rows of 64-bit targets only. -/

signed_compare_source_rows

/-! The 45 rows of `signedBitwiseRows`, generated by `Tactic.Header.Generate.Signed`: the 20 rows
of the bitwise operations `land`, `lor`, `xor` and `complement` of `Int8`, `Int16`, `Int32`,
`Int64` and `ISize`, from `int8Land` to `isizeComplement`, the 10 rows of the shifts
(`int8ShiftLeft` … `isizeShiftRight`), the 5 rows of `abs` and the 10 rows of `div` and `mod`; the
rows of `ISize` are rows of 64-bit targets only. -/

signed_bitwise_source_rows

/-! The 12 rows of `ISize` as the 64-bit word: `isizeAdd`, `isizeSub`, `isizeMul`, `isizeNeg`,
`int8ToISize` … `int64ToISize` and `isizeToInt8` … `isizeToInt64`, generated from the one table
`Tactic.Header.Generate.wordRows`; they are rows of 64-bit targets only. -/

isize_word_source_rows

/-! The 58 rows of the functions on `double` and `float`, from `floatAdd` to `float32ToFloat`,
generated from `Tactic.Header.Generate.floatRows`. -/

float_source_rows

end Rows

/-- The header rows of the source model, in the order of `Tactic.Header.UInt8`, `UInt16`, `UInt32`,
`UInt64`, `USize`, `Signed`, `SignedConversion`, `Bool`, `SignedCompare`, `SignedBitwise` and
`SignedWord`; `unsigned_rows%` lists the generated rows of `UInt8` to `USize`,
`signed_compare_rows%` those of the comparisons, `signed_bitwise_rows%` those of the bitwise
operations, the shifts, `abs`, `div` and `mod`, and `isize_word_rows%` those of `ISize` as the
64-bit word. -/
def rowTable : List Row :=
  (unsigned_rows% [Rows.int8Add,
    Rows.int8Sub,
    Rows.int8Mul,
    Rows.int8Neg,
    Rows.int16Add,
    Rows.int16Sub,
    Rows.int16Mul,
    Rows.int16Neg,
    Rows.int32Add,
    Rows.int32Sub,
    Rows.int32Mul,
    Rows.int32Neg,
    Rows.int64Add,
    Rows.int64Sub,
    Rows.int64Mul,
    Rows.int64Neg,
    Rows.int8ToInt16,
    Rows.int8ToInt32,
    Rows.int8ToInt64,
    Rows.int16ToInt8,
    Rows.int16ToInt32,
    Rows.int16ToInt64,
    Rows.int32ToInt8,
    Rows.int32ToInt16,
    Rows.int32ToInt64,
    Rows.int64ToInt8,
    Rows.int64ToInt16,
    Rows.int64ToInt32,
    Rows.boolToUInt16,
    Rows.boolToUInt32,
    Rows.boolToUInt64,
    Rows.boolToUSize,
    Rows.boolToUInt8,
    Rows.boolToInt8,
    Rows.boolToInt16,
    Rows.boolToInt32,
    Rows.boolToInt64,
    Rows.boolToISize]) ++ signed_compare_rows% ++ signed_bitwise_rows% ++ isize_word_rows% ++
    float_rows%

/-- The extern names of the header rows. -/
def rowNames : List Name :=
  rowTable.map Row.name

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The header row of the extern `name` (the first row of `rowTable` named `name`), `none` for a
name outside `rowNames`. The names are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def rowOf? (name : Name) : Option Row :=
  rowTable.find? (·.name == name)

end ByteComparisons

/-- A name with a header row is in `rowNames`. -/
theorem rowOf?_mem {name : Name} {row : Row} (h : rowOf? name = some row) : name ∈ rowNames := by
  unfold rowOf? at h
  rw [EmitC.Utf8.Name.bytesBEq_eq] at h
  have named := List.find?_some h
  rw [beq_iff_eq] at named
  exact named ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some h)

end CertiLean.Source
