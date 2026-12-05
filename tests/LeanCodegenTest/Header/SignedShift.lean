/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedShift
import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the shifts of the signed types

* The 8 header theorems of `Tactic.Header.SignedShift` depend on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of `Int8.shiftLeft` … `Int64.shiftRight` (`Generate.signedShiftRows`)
  and its C function to its generated theorem, and matches neither the C function of the unsigned
  shift (`lean_uint8_shift_right` for `Int8.shiftRight`) nor that of the other shift; the shifts of
  `ISize` (whose bodies take `sizeof(ptrdiff_t) * 8`) have the theorems of
  `Tactic.Header.SizeShift` (`LeanCodegenTest.Header.SizeShift`).
* A row at each width, at the parameters `1` and `2` and the temporaries `3` and `4`:
  `lean_int8_shift_right` on the bits of `-128` and `9` returns those of `-64` (the amount is
  `9 smod 8 = 1`), `lean_int16_shift_left` on `1` and the bits of `-1` returns `32768` (the amount
  is `15`), `lean_int32_shift_right` on the bits of the minimum and of `-31` returns those of
  `-1073741824` (the amount is `1`), `lean_int64_shift_left` on `3` and `66` returns `12`, and
  `lean_int64_shift_right` on the bits of the minimum and `63` returns those of `-1`; and each of
  the eight at every argument.
* `@[header_row]` rejects a row of `Int8.shiftLeft` whose C function is `lean_int8_shift_right`.
  The kernel rejects the body of `lean_int8_land` for `lean_int8_shift_right`, and that of
  `lean_int32_shift_left` for `lean_int64_shift_left`, in `LeanCodegenTest.Header.Definitions`.
-/

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms LeanCodegen.Tactic.Header.Int8.computes_shiftLeft
  LeanCodegen.Tactic.Header.Int8.computes_shiftRight
  LeanCodegen.Tactic.Header.Int16.computes_shiftLeft
  LeanCodegen.Tactic.Header.Int16.computes_shiftRight
  LeanCodegen.Tactic.Header.Int32.computes_shiftLeft
  LeanCodegen.Tactic.Header.Int32.computes_shiftRight
  LeanCodegen.Tactic.Header.Int64.computes_shiftLeft
  LeanCodegen.Tactic.Header.Int64.computes_shiftRight

namespace LeanCodegenTest.Header.SignedShift

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64] do
    let symbol := type.toString.toLower
    expectRow (type ++ `shiftLeft) s!"lean_{symbol}_shift_left"
      (some (`LeanCodegen.Tactic.Header ++ type ++ `computes_shiftLeft))
    expectRow (type ++ `shiftRight) s!"lean_{symbol}_shift_right"
      (some (`LeanCodegen.Tactic.Header ++ type ++ `computes_shiftRight))
    -- Not the C function of the unsigned shift or of the other shift.
    expectRow (type ++ `shiftRight) s!"lean_u{symbol}_shift_right" none
    expectRow (type ++ `shiftLeft) s!"lean_{symbol}_shift_right" none

-- The shifts of `ISize`, whose bodies take `sizeof(ptrdiff_t) * 8`, have the theorems of
-- `Tactic.Header.SizeShift`.
run_meta do
  expectRow `ISize.shiftLeft "lean_isize_shift_left"
    (some ``LeanCodegen.Tactic.Header.ISize.computes_shiftLeft)
  expectRow `ISize.shiftRight "lean_isize_shift_right"
    (some ``LeanCodegen.Tactic.Header.ISize.computes_shiftRight)

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The `long` type of `int64_t`. -/
abbrev long : Clight.CType := .long .signed Clight.noAttr

-- A row at each width.
example : Computes program runtime
    (SignedHeaderClight.shiftRight BoolHeaderClight.int8Type .uint8 .one (.bit0 .one) (.bit1 .one)
      (.bit0 (.bit0 .one)))
    [.int 128, .int 9] (.int 192) :=
  Int8.computes_shiftRight (by decide) (by decide) (-128) 9

example : Computes program runtime
    (SignedHeaderClight.shiftLeft BoolHeaderClight.int16Type .uint16 .one (.bit0 .one)
      (.bit1 .one))
    [.int 1, .int 65535] (.int 32768) :=
  Int16.computes_shiftLeft (by decide) 1 (-1)

example : Computes program runtime
    (SignedHeaderClight.shiftRight ScalarClight.signedIntType .uint32 .one (.bit0 .one)
      (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int 2147483648, .int 4294967265] (.int 3221225472) :=
  Int32.computes_shiftRight (by decide) (by decide) (-2147483648) (-31)

example : Computes program runtime
    (SignedHeaderClight.shiftLeft long .uint64 .one (.bit0 .one) (.bit1 .one))
    [.long 3, .long 66] (.long 12) :=
  Int64.computes_shiftLeft (by decide) 3 66

example : Computes program runtime
    (SignedHeaderClight.shiftRight long .uint64 .one (.bit0 .one) (.bit1 .one)
      (.bit0 (.bit0 .one)))
    [.long 9223372036854775808, .long 63] (.long 18446744073709551615) :=
  Int64.computes_shiftRight (by decide) (by decide) (-9223372036854775808) 63

-- The eight at every argument.
example (a b : Int8) : Computes program runtime
    (SignedHeaderClight.shiftLeft BoolHeaderClight.int8Type .uint8 .one (.bit0 .one) (.bit1 .one))
    [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32] (.int (a.shiftLeft b).toUInt8.toUInt32) :=
  Int8.computes_shiftLeft (by decide) a b

example (a b : Int8) : Computes program runtime
    (SignedHeaderClight.shiftRight BoolHeaderClight.int8Type .uint8 .one (.bit0 .one) (.bit1 .one)
      (.bit0 (.bit0 .one)))
    [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32] (.int (a.shiftRight b).toUInt8.toUInt32) :=
  Int8.computes_shiftRight (by decide) (by decide) a b

example (a b : Int16) : Computes program runtime
    (SignedHeaderClight.shiftLeft BoolHeaderClight.int16Type .uint16 .one (.bit0 .one)
      (.bit1 .one))
    [.int a.toUInt16.toUInt32, .int b.toUInt16.toUInt32]
    (.int (a.shiftLeft b).toUInt16.toUInt32) :=
  Int16.computes_shiftLeft (by decide) a b

example (a b : Int16) : Computes program runtime
    (SignedHeaderClight.shiftRight BoolHeaderClight.int16Type .uint16 .one (.bit0 .one)
      (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int a.toUInt16.toUInt32, .int b.toUInt16.toUInt32]
    (.int (a.shiftRight b).toUInt16.toUInt32) :=
  Int16.computes_shiftRight (by decide) (by decide) a b

example (a b : Int32) : Computes program runtime
    (SignedHeaderClight.shiftLeft ScalarClight.signedIntType .uint32 .one (.bit0 .one)
      (.bit1 .one))
    [.int a.toUInt32, .int b.toUInt32] (.int (a.shiftLeft b).toUInt32) :=
  Int32.computes_shiftLeft (by decide) a b

example (a b : Int32) : Computes program runtime
    (SignedHeaderClight.shiftRight ScalarClight.signedIntType .uint32 .one (.bit0 .one)
      (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int a.toUInt32, .int b.toUInt32] (.int (a.shiftRight b).toUInt32) :=
  Int32.computes_shiftRight (by decide) (by decide) a b

example (a b : Int64) : Computes program runtime
    (SignedHeaderClight.shiftLeft long .uint64 .one (.bit0 .one) (.bit1 .one))
    [.long a.toUInt64, .long b.toUInt64] (.long (a.shiftLeft b).toUInt64) :=
  Int64.computes_shiftLeft (by decide) a b

example (a b : Int64) : Computes program runtime
    (SignedHeaderClight.shiftRight long .uint64 .one (.bit0 .one) (.bit1 .one)
      (.bit0 (.bit0 .one)))
    [.long a.toUInt64, .long b.toUInt64] (.long (a.shiftRight b).toUInt64) :=
  Int64.computes_shiftRight (by decide) (by decide) a b

/--
error: Int8.shiftLeft is implemented by the C function lean_int8_shift_left, not
lean_int8_shift_right
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.shiftLeft "lean_int8_shift_right"]
theorem wrongSymbol {first second : Clight.Ident} (distinct : first ≠ second)
    {rhs : Clight.Ident} (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.shiftLeft BoolHeaderClight.int8Type .uint8 first second rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (a.shiftLeft b).toUInt8.toUInt32) :=
  Int8.computes_shiftLeft distinct a b

end LeanCodegenTest.Header.SignedShift
