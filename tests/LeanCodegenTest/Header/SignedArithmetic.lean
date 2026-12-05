/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedArithmetic
import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for `abs`, `div` and `mod` of the signed types

* The 15 header theorems of `Tactic.Header.SignedArithmetic` depend on no axiom outside
  `propext`, `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of `Int8.abs` … `ISize.mod` (`Generate.signedAbsRows`,
  `Generate.signedDivisionRows`) and its C function to its generated theorem, and matches neither
  the C function of the unsigned operation (`lean_uint8_div` for `Int8.div`) nor that of the other
  division.
* A row at each width, at the parameters `1` and `2` and the temporaries `3`, `4` and `5`:
  `lean_int8_abs` on the bits of `-128` returns them (`Int8.abs` wraps) and on those of `-5`
  returns `5`; `lean_int8_div` and `lean_int8_mod` at a zero divisor return `0` and the dividend;
  `lean_int16_div` on the bits of the minimum and of `-1` returns the minimum; `lean_int32_mod` on
  the bits of `-7` and `2` returns those of `-1`; `lean_int64_div` and `lean_int64_mod` on the bits
  of the minimum and of `-1` return the minimum and `0` (the case that `lean.h` checks before the
  division), and `lean_int64_abs` on the bits of `-3` returns `3`; and the three of `ISize` at
  every argument, when `System.Platform.numBits = 64`.
* `@[header_row]` rejects a row of `Int8.div` whose C function is `lean_int8_mod`. The kernel
  rejects the body of `lean_int8_mod` for `lean_int8_div`, that of `lean_int32_div` for
  `lean_int64_div` and that of `lean_int32_abs` for `lean_isize_abs`, in
  `LeanCodegenTest.Header.Definitions`.
-/

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms LeanCodegen.Tactic.Header.Int8.computes_abs
  LeanCodegen.Tactic.Header.Int8.computes_div
  LeanCodegen.Tactic.Header.Int8.computes_mod
  LeanCodegen.Tactic.Header.Int16.computes_abs
  LeanCodegen.Tactic.Header.Int16.computes_div
  LeanCodegen.Tactic.Header.Int16.computes_mod
  LeanCodegen.Tactic.Header.Int32.computes_abs
  LeanCodegen.Tactic.Header.Int32.computes_div
  LeanCodegen.Tactic.Header.Int32.computes_mod
  LeanCodegen.Tactic.Header.Int64.computes_abs
  LeanCodegen.Tactic.Header.Int64.computes_div
  LeanCodegen.Tactic.Header.Int64.computes_mod
  LeanCodegen.Tactic.Header.ISize.computes_abs
  LeanCodegen.Tactic.Header.ISize.computes_div
  LeanCodegen.Tactic.Header.ISize.computes_mod

namespace LeanCodegenTest.Header.SignedArithmetic

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    let symbol := type.toString.toLower
    for op in [`abs, `div, `mod] do
      expectRow (type ++ op) s!"lean_{symbol}_{op}"
        (some (`LeanCodegen.Tactic.Header ++ type ++ .mkSimple ("computes_" ++ op.toString)))
    -- Not the C function of the unsigned operation or of the other division.
    expectRow (type ++ `div) s!"lean_u{symbol}_div" none
    expectRow (type ++ `div) s!"lean_{symbol}_mod" none
    expectRow (type ++ `mod) s!"lean_{symbol}_div" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The `long` type of `int64_t`. -/
abbrev long : Clight.CType := .long .signed Clight.noAttr

-- A row at each width.
example : Computes program runtime
    (SignedHeaderClight.abs BoolHeaderClight.int8Type .uint8 .one (.bit1 .one))
    [.int 128] (.int 128) :=
  Int8.computes_abs (-128)

example : Computes program runtime
    (SignedHeaderClight.abs BoolHeaderClight.int8Type .uint8 .one (.bit1 .one))
    [.int 251] (.int 5) :=
  Int8.computes_abs (-5)

example : Computes program runtime
    (SignedHeaderClight.widened BoolHeaderClight.int8Type BoolHeaderClight.int16Type .uint8 .div
      .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int 5, .int 0] (.int 0) :=
  Int8.computes_div (by decide) (by decide) 5 0

example : Computes program runtime
    (SignedHeaderClight.widened BoolHeaderClight.int8Type BoolHeaderClight.int16Type .uint8 .mod
      .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int 251, .int 0] (.int 251) :=
  Int8.computes_mod (by decide) (by decide) (-5) 0

example : Computes program runtime
    (SignedHeaderClight.widened BoolHeaderClight.int16Type ScalarClight.signedIntType .uint16 .div
      .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int 32768, .int 65535] (.int 32768) :=
  Int16.computes_div (by decide) (by decide) (-32768) (-1)

example : Computes program runtime
    (SignedHeaderClight.widened ScalarClight.signedIntType long .uint32 .mod
      .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.int 4294967289, .int 2] (.int 4294967295) :=
  Int32.computes_mod (by decide) (by decide) (-7) 2

example : Computes program runtime
    (SignedHeaderClight.checked .div .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 9223372036854775808, .long 18446744073709551615] (.long 9223372036854775808) :=
  Int64.computes_div (by decide) (by decide) (by decide) (by decide) (-9223372036854775808) (-1)

example : Computes program runtime
    (SignedHeaderClight.checked .mod .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 9223372036854775808, .long 18446744073709551615] (.long 0) :=
  Int64.computes_mod (by decide) (by decide) (by decide) (by decide) (-9223372036854775808) (-1)

example : Computes program runtime
    (SignedHeaderClight.abs long .uint64 .one (.bit1 .one))
    [.long 18446744073709551613] (.long 3) :=
  Int64.computes_abs (-3)

-- The three of `ISize` at every argument, on 64-bit targets.
example (numBits : System.Platform.numBits = 64) (a : ISize) : Computes program runtime
    (SignedHeaderClight.abs long .uint64 .one (.bit1 .one))
    [.long a.toUSize.toUInt64] (.long a.abs.toUSize.toUInt64) :=
  ISize.computes_abs numBits a

example (numBits : System.Platform.numBits = 64) (a b : ISize) : Computes program runtime
    (SignedHeaderClight.checked .div .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a.div b).toUSize.toUInt64) :=
  ISize.computes_div numBits (by decide) (by decide) (by decide) (by decide) a b

example (numBits : System.Platform.numBits = 64) (a b : ISize) : Computes program runtime
    (SignedHeaderClight.checked .mod .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a.mod b).toUSize.toUInt64) :=
  ISize.computes_mod numBits (by decide) (by decide) (by decide) (by decide) a b

/--
error: Int8.div is implemented by the C function lean_int8_div, not
lean_int8_mod
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.div "lean_int8_mod"]
theorem wrongSymbol {first second : Clight.Ident} (distinct : first ≠ second)
    {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs) (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.widened BoolHeaderClight.int8Type BoolHeaderClight.int16Type .uint8 .div
        first second lhs rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32] (.int (a.div b).toUInt8.toUInt32) :=
  Int8.computes_div distinct distinctTemporaries a b

end LeanCodegenTest.Header.SignedArithmetic
