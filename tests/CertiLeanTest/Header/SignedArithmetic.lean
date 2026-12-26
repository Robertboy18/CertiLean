/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Table
import CertiLean.Tactic.Axioms

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
private def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

#assert_axioms prefix CertiLean.Tactic.Header.Int8
#assert_axioms prefix CertiLean.Tactic.Header.Int16
#assert_axioms prefix CertiLean.Tactic.Header.Int32
#assert_axioms prefix CertiLean.Tactic.Header.Int64
#assert_axioms prefix CertiLean.Tactic.Header.ISize

/-!
# Tests for `abs`, `div` and `mod` of the signed types

* The 15 header theorems of `Simulation.Rows.SignedArithmetic` depend on no axiom outside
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
  `CertiLeanTest.Header.Definitions`.
-/

#assert_axioms CertiLean.Tactic.Header.Int8.computes_abs
  CertiLean.Tactic.Header.Int8.computes_div
  CertiLean.Tactic.Header.Int8.computes_mod
  CertiLean.Tactic.Header.Int16.computes_abs
  CertiLean.Tactic.Header.Int16.computes_div
  CertiLean.Tactic.Header.Int16.computes_mod
  CertiLean.Tactic.Header.Int32.computes_abs
  CertiLean.Tactic.Header.Int32.computes_div
  CertiLean.Tactic.Header.Int32.computes_mod
  CertiLean.Tactic.Header.Int64.computes_abs
  CertiLean.Tactic.Header.Int64.computes_div
  CertiLean.Tactic.Header.Int64.computes_mod
  CertiLean.Tactic.Header.ISize.computes_abs
  CertiLean.Tactic.Header.ISize.computes_div
  CertiLean.Tactic.Header.ISize.computes_mod

namespace CertiLeanTest.Header.SignedArithmetic

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    let symbol := type.toString.toLower
    for op in [`abs, `div, `mod] do
      expectRow (type ++ op) s!"lean_{symbol}_{op}"
        (some (`CertiLean.Tactic.Header ++ type ++ .mkSimple ("computes_" ++ op.toString)))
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

end CertiLeanTest.Header.SignedArithmetic

/-!
# Tests for the comparisons of the signed integer types of `lean.h`

* Every theorem of `Simulation.Rows.SignedCompare` (and of the other modules of the namespaces
  `Tactic.Header.Int8`, …, `Tactic.Header.Int64` that the table imports) depends on no axiom
  outside `propext`, `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of the fifteen functions `Int8.decEq` … `Int64.decLe`,
  `ISize.decEq` … `ISize.decLe` and its C function to its generated theorem, and matches neither
  the unsigned C function of the bits (`lean_uint8_dec_lt` for `Int8.decLt`, `lean_usize_dec_lt`
  for `ISize.decLt`), nor the C function of another comparison or width.
* The twelve theorems at the parameter identifiers `1` and `2` and the temporaries `3` and `4`
  on concrete arguments, given as their bits, at pairs where the signed and the unsigned
  comparisons of the bits differ: `lean_int8_dec_lt` on `-1` and `1` returns `1`, while
  `lean_uint8_dec_lt` on their bits `255` and `1` returns `0`; `lean_int8_dec_le` on `1` and
  `-128` returns `0`; `lean_int8_dec_eq` on `-128` and `127` returns `0`; and the same kind of
  pairs at `int16_t`, `int32_t` and `int64_t`. On 64-bit targets (`System.Platform.numBits = 64`,
  which the kernel does not decide) `lean_isize_dec_lt` returns `1` on `a` and `b` when `a < b`.
* `@[header_row]` rejects a comparison row whose C function is another one (at `Int8` and at
  `ISize`), and a vacuous one (the two temporaries equal; an `ISize` row that also assumes
  `System.Platform.numBits = 32`).
-/

namespace CertiLeanTest.Header.SignedCompare

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    for (name, symbol) in [(`decEq, "dec_eq"), (`decLt, "dec_lt"), (`decLe, "dec_le")] do
      let cSymbol := s!"lean_{type.toString.toLower}_{symbol}"
      expectRow (type ++ name) cSymbol
        (some (`CertiLean.Tactic.Header ++ type ++ (`computes).appendAfter s!"_{name}"))

-- Not the unsigned C function of the bits, another comparison or another width.
run_meta expectRow `Int8.decLt "lean_uint8_dec_lt" none
run_meta expectRow `Int8.decLt "lean_int8_dec_le" none
run_meta expectRow `Int32.decEq "lean_int64_dec_eq" none
run_meta expectRow `UInt8.decLt "lean_int8_dec_lt" none
run_meta expectRow `ISize.decLt "lean_usize_dec_lt" none
run_meta expectRow `ISize.decEq "lean_int64_dec_eq" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The body of a comparison at the parameters `1`, `2` and the temporaries `3`, `4`. -/
abbrev body (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (operation : Clight.BinaryOperation) : Clight.Function :=
  SignedHeaderClight.compare signed width operation .one (.bit0 .one) (.bit1 .one)
    (.bit0 (.bit0 .one))

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .less)
    [.int 255, .int 1] (.int 1) :=
  Int8.computes_decLt (by decide) (by decide) (-1) 1

example : Computes program runtime (UIntHeaderClight.decLt .uint8 .one (.bit0 .one))
    [.int 255, .int 1] (.int 0) :=
  UInt8.computes_decLt (by decide) 255 1

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .lessEqual)
    [.int 1, .int 128] (.int 0) :=
  Int8.computes_decLe (by decide) (by decide) 1 (-128)

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .equal)
    [.int 128, .int 127] (.int 0) :=
  Int8.computes_decEq (by decide) (by decide) (-128) 127

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .less)
    [.int 65535, .int 0] (.int 1) :=
  Int16.computes_decLt (by decide) (by decide) (-1) 0

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .lessEqual)
    [.int 32767, .int 32768] (.int 0) :=
  Int16.computes_decLe (by decide) (by decide) 32767 (-32768)

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .equal)
    [.int 65535, .int 65535] (.int 1) :=
  Int16.computes_decEq (by decide) (by decide) (-1) (-1)

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .less)
    [.int 2147483648, .int 2147483647] (.int 1) :=
  Int32.computes_decLt (by decide) (by decide) (-2147483648) 2147483647

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .lessEqual)
    [.int 0, .int 4294967295] (.int 0) :=
  Int32.computes_decLe (by decide) (by decide) 0 (-1)

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .equal)
    [.int 4294967295, .int 1] (.int 0) :=
  Int32.computes_decEq (by decide) (by decide) (-1) 1

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .less)
    [.long 9223372036854775808, .long 0] (.int 1) :=
  Int64.computes_decLt (by decide) (by decide) (-9223372036854775808) 0

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .lessEqual)
    [.long 1, .long 18446744073709551615] (.int 0) :=
  Int64.computes_decLe (by decide) (by decide) 1 (-1)

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .equal)
    [.long 18446744073709551615, .long 18446744073709551615] (.int 1) :=
  Int64.computes_decEq (by decide) (by decide) (-1) (-1)

example (numBits : System.Platform.numBits = 64) (a b : ISize) (less : a < b) :
    Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .less)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.int 1) := by
  have computes : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .less)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.int (@decide (a < b) (ISize.decLt a b)).toUInt8.toUInt32) :=
    ISize.computes_decLt numBits (by decide) (by decide) a b
  rwa [@decide_eq_true _ (ISize.decLt a b) less] at computes

/--
error: Int8.decLt is implemented by the C function lean_int8_dec_lt, not lean_int8_dec_le
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.decLt "lean_int8_dec_le"]
theorem wrongSymbol {first second : Clight.Ident} (distinct : first ≠ second)
    {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs) (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.compare BoolHeaderClight.int8Type .uint8 .less first second lhs rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (@decide (a < b) (Int8.decLt a b)).toUInt8.toUInt32) :=
  Int8.computes_decLt distinct distinctTemporaries a b

/--
error: the hypothesis lhs = rhs of CertiLeanTest.Header.SignedCompare.vacuousCompare is not decided
true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.decLt "lean_int8_dec_lt"]
theorem vacuousCompare {first second : Clight.Ident} (distinct : first ≠ second)
    {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs) (same : lhs = rhs) (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.compare BoolHeaderClight.int8Type .uint8 .less first second lhs rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (@decide (a < b) (Int8.decLt a b)).toUInt8.toUInt32) :=
  absurd same distinctTemporaries

/--
error: ISize.decLt is implemented by the C function lean_isize_dec_lt, not lean_isize_dec_le
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.decLt "lean_isize_dec_le"]
theorem wrongSymbolSize {first second : Clight.Ident} (numBits : System.Platform.numBits = 64)
    (distinct : first ≠ second) {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs)
    (a b : ISize) :
    Computes program runtime
      (SignedHeaderClight.compare (.long .signed Clight.noAttr) .uint64 .less first second lhs rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.int (@decide (a < b) (ISize.decLt a b)).toUInt8.toUInt32) :=
  ISize.computes_decLt numBits distinct distinctTemporaries a b

-- A row of `ISize` that also assumes `System.Platform.numBits = 32`, which no target satisfies
-- beside `System.Platform.numBits = 64`.
/--
error: the hypothesis System.Platform.numBits = 32 of
CertiLeanTest.Header.SignedCompare.vacuousSize is not decided true at the distinct identifiers
1, 2, …, so the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.decLt "lean_isize_dec_lt"]
theorem vacuousSize {first second : Clight.Ident} (numBits : System.Platform.numBits = 64)
    (_ : System.Platform.numBits = 32) (distinct : first ≠ second) {lhs rhs : Clight.Ident}
    (distinctTemporaries : lhs ≠ rhs) (a b : ISize) :
    Computes program runtime
      (SignedHeaderClight.compare (.long .signed Clight.noAttr) .uint64 .less first second lhs rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.int (@decide (a < b) (ISize.decLt a b)).toUInt8.toUInt32) :=
  ISize.computes_decLt numBits distinct distinctTemporaries a b

-- None is registered.
run_meta do
  for row in ← headerRows do
    if [``wrongSymbol, ``vacuousCompare, ``wrongSymbolSize, ``vacuousSize].contains
        row.computes then
      throwError "{row.computes} is registered"

end CertiLeanTest.Header.SignedCompare

/-!
# Tests for the bitwise operations of the signed integer types of `lean.h`

* Every theorem of `Simulation.Rows.SignedBitwise` (and of the other modules of the namespaces
  `Tactic.Header.Int8`, …, `Tactic.Header.Int64`, `Tactic.Header.ISize` that it imports) depends
  on no axiom outside `propext`, `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of the twenty functions `Int8.land` … `Int64.complement`,
  `ISize.land` … `ISize.complement` and its C function to its generated theorem, and matches
  neither the unsigned C function of the bits (`lean_uint8_land` for `Int8.land`,
  `lean_usize_complement` for `ISize.complement`), nor the C function of another operation or
  width.
* The sixteen theorems of `Int8` … `Int64` at the parameter identifiers `1` and `2` and the
  temporaries `3` and `4` (`1` and `2` for the complement) on concrete arguments, given as their
  bits, at arguments whose sign bit is set, so that the sign extensions of the casts to `int` or
  `long` set the bits above the width, which the cast back to `uintN_t` drops: `lean_int8_land` on
  `-128` and `-1` returns `128`, `lean_int8_lor` on `-128` and `1` returns `129`, `lean_int8_xor` on
  `-1` and `127` returns `128`, `lean_int8_complement` on `0` returns `255`, and the same kind of
  arguments at `int16_t`, `int32_t` and `int64_t`. On 64-bit targets
  (`System.Platform.numBits = 64`, which the kernel does not decide) the four theorems of
  `ISize`: `lean_isize_land`, `lean_isize_lor` and `lean_isize_xor` return the `size_t` word of
  `a &&& b`, `a ||| b` and `a ^^^ b` on those of `a` and `b`, and `lean_isize_complement` that of
  `~~~a` on that of `a`.
* `@[header_row]` rejects a bitwise row whose C function is another one (at `Int8` and at
  `ISize`), and a vacuous one (the two temporaries equal).
* `binary_bitwise` (the bitwise step of `header_signed_bitwise`) depends on no axiom outside the
  three, and its premise holds at each of `&`, `|` and `^` (its satisfiability instances).
-/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CertiLean.Tactic.Header.binary_bitwise

namespace CertiLeanTest.Header.SignedBitwise

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    for name in [`land, `lor, `xor, `complement] do
      let cSymbol := s!"lean_{type.toString.toLower}_{name}"
      expectRow (type ++ name) cSymbol
        (some (`CertiLean.Tactic.Header ++ type ++ (`computes).appendAfter s!"_{name}"))

-- Not the unsigned C function of the bits, another operation or another width.
run_meta expectRow `Int8.land "lean_uint8_land" none
run_meta expectRow `Int8.land "lean_int8_lor" none
run_meta expectRow `Int32.xor "lean_int64_xor" none
run_meta expectRow `UInt8.complement "lean_int8_complement" none
run_meta expectRow `ISize.complement "lean_usize_complement" none
run_meta expectRow `ISize.land "lean_int64_land" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The body of a binary bitwise operation at the parameters `1`, `2` and the temporaries `3`,
`4`. -/
abbrev body (signed : Clight.CType) (width : UIntHeaderClight.Width)
    (operation : Clight.BinaryOperation) : Clight.Function :=
  SignedHeaderClight.bitwise signed width operation .one (.bit0 .one) (.bit1 .one)
    (.bit0 (.bit0 .one))

/-- The body of a complement at the parameter `1` and the temporary `2`. -/
abbrev complementBody (signed : Clight.CType) (width : UIntHeaderClight.Width) : Clight.Function :=
  SignedHeaderClight.complement signed width .one (.bit0 .one)

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .and)
    [.int 128, .int 255] (.int 128) :=
  Int8.computes_land (by decide) (by decide) (-128) (-1)

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .or)
    [.int 128, .int 1] (.int 129) :=
  Int8.computes_lor (by decide) (by decide) (-128) 1

example : Computes program runtime (body BoolHeaderClight.int8Type .uint8 .xor)
    [.int 255, .int 127] (.int 128) :=
  Int8.computes_xor (by decide) (by decide) (-1) 127

example : Computes program runtime (complementBody BoolHeaderClight.int8Type .uint8)
    [.int 0] (.int 255) :=
  Int8.computes_complement 0

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .and)
    [.int 65535, .int 4660] (.int 4660) :=
  Int16.computes_land (by decide) (by decide) (-1) 4660

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .or)
    [.int 32768, .int 1] (.int 32769) :=
  Int16.computes_lor (by decide) (by decide) (-32768) 1

example : Computes program runtime (body BoolHeaderClight.int16Type .uint16 .xor)
    [.int 65535, .int 32767] (.int 32768) :=
  Int16.computes_xor (by decide) (by decide) (-1) 32767

example : Computes program runtime (complementBody BoolHeaderClight.int16Type .uint16)
    [.int 0] (.int 65535) :=
  Int16.computes_complement 0

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .and)
    [.int 4294967295, .int 305419896] (.int 305419896) :=
  Int32.computes_land (by decide) (by decide) (-1) 305419896

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .or)
    [.int 2147483648, .int 1] (.int 2147483649) :=
  Int32.computes_lor (by decide) (by decide) (-2147483648) 1

example : Computes program runtime (body ScalarClight.signedIntType .uint32 .xor)
    [.int 4294967295, .int 2147483647] (.int 2147483648) :=
  Int32.computes_xor (by decide) (by decide) (-1) 2147483647

example : Computes program runtime (complementBody ScalarClight.signedIntType .uint32)
    [.int 2147483648] (.int 2147483647) :=
  Int32.computes_complement (-2147483648)

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .and)
    [.long 18446744073709551615, .long 42] (.long 42) :=
  Int64.computes_land (by decide) (by decide) (-1) 42

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .or)
    [.long 9223372036854775808, .long 1] (.long 9223372036854775809) :=
  Int64.computes_lor (by decide) (by decide) (-9223372036854775808) 1

example : Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .xor)
    [.long 18446744073709551615, .long 9223372036854775807] (.long 9223372036854775808) :=
  Int64.computes_xor (by decide) (by decide) (-1) 9223372036854775807

example : Computes program runtime (complementBody (.long .signed Clight.noAttr) .uint64)
    [.long 0] (.long 18446744073709551615) :=
  Int64.computes_complement 0

example (numBits : System.Platform.numBits = 64) (a b : ISize) :
    Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .and)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a &&& b).toUSize.toUInt64) :=
  ISize.computes_land numBits (by decide) (by decide) a b

example (numBits : System.Platform.numBits = 64) (a b : ISize) :
    Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .or)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a ||| b).toUSize.toUInt64) :=
  ISize.computes_lor numBits (by decide) (by decide) a b

example (numBits : System.Platform.numBits = 64) (a b : ISize) :
    Computes program runtime (body (.long .signed Clight.noAttr) .uint64 .xor)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a ^^^ b).toUSize.toUInt64) :=
  ISize.computes_xor numBits (by decide) (by decide) a b

example (numBits : System.Platform.numBits = 64) (a : ISize) :
    Computes program runtime (complementBody (.long .signed Clight.noAttr) .uint64)
      [.long a.toUSize.toUInt64] (.long (~~~a).toUSize.toUInt64) :=
  ISize.computes_complement numBits a

/--
error: Int8.land is implemented by the C function lean_int8_land, not lean_int8_lor
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.land "lean_int8_lor"]
theorem wrongSymbol {first second : Clight.Ident} (distinct : first ≠ second)
    {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs) (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.bitwise BoolHeaderClight.int8Type .uint8 .and first second lhs rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32] (.int (Int8.land a b).toUInt8.toUInt32) :=
  Int8.computes_land distinct distinctTemporaries a b

/--
error: the hypothesis lhs = rhs of CertiLeanTest.Header.SignedBitwise.vacuousBitwise is not
decided true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
@[header_row Int8.land "lean_int8_land"]
theorem vacuousBitwise {first second : Clight.Ident} (distinct : first ≠ second)
    {lhs rhs : Clight.Ident} (distinctTemporaries : lhs ≠ rhs) (same : lhs = rhs) (a b : Int8) :
    Computes program runtime
      (SignedHeaderClight.bitwise BoolHeaderClight.int8Type .uint8 .and first second lhs rhs)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32] (.int (Int8.land a b).toUInt8.toUInt32) :=
  absurd same distinctTemporaries

/--
error: ISize.complement is implemented by the C function lean_isize_complement, not
lean_isize_neg
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.complement "lean_isize_neg"]
theorem wrongSymbolSize {first arg : Clight.Ident} (numBits : System.Platform.numBits = 64)
    (a : ISize) :
    Computes program runtime
      (SignedHeaderClight.complement (.long .signed Clight.noAttr) .uint64 first arg)
      [.long a.toUSize.toUInt64] (.long (ISize.complement a).toUSize.toUInt64) :=
  ISize.computes_complement numBits a

section BinaryBitwise

variable {Memory : Type} (context : Concrete.Scalar.Context Memory) (left right : Concrete.Value)
  (leftType rightType : Clight.CType) (memory : Memory)

/-- The premise of `binary_bitwise` holds at `&`, at every context, value, type and memory. -/
example : Concrete.Scalar.binary context .and left leftType right rightType memory =
    Concrete.Scalar.binaryArithmetic context .and left leftType right rightType memory :=
  binary_bitwise context (.inl rfl) left leftType right rightType memory

/-- The premise of `binary_bitwise` holds at `|`. -/
example : Concrete.Scalar.binary context .or left leftType right rightType memory =
    Concrete.Scalar.binaryArithmetic context .or left leftType right rightType memory :=
  binary_bitwise context (.inr (.inl rfl)) left leftType right rightType memory

/-- The premise of `binary_bitwise` holds at `^`. -/
example : Concrete.Scalar.binary context .xor left leftType right rightType memory =
    Concrete.Scalar.binaryArithmetic context .xor left leftType right rightType memory :=
  binary_bitwise context (.inr (.inr rfl)) left leftType right rightType memory

end BinaryBitwise

-- None is registered.
run_meta do
  for row in ← headerRows do
    if [``wrongSymbol, ``vacuousBitwise, ``wrongSymbolSize].contains row.computes then
      throwError "{row.computes} is registered"

end CertiLeanTest.Header.SignedBitwise

/-!
# Tests for the shifts of the signed types

* The 8 header theorems of `Simulation.Rows.SignedShift` depend on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of `Int8.shiftLeft` … `Int64.shiftRight` (`Generate.signedShiftRows`)
  and its C function to its generated theorem, and matches neither the C function of the unsigned
  shift (`lean_uint8_shift_right` for `Int8.shiftRight`) nor that of the other shift; the shifts of
  `ISize` (whose bodies take `sizeof(ptrdiff_t) * 8`) have the theorems of
  `Tactic.Header.SizeShift` (`CertiLeanTest.Header.SizeShift`).
* A row at each width, at the parameters `1` and `2` and the temporaries `3` and `4`:
  `lean_int8_shift_right` on the bits of `-128` and `9` returns those of `-64` (the amount is
  `9 smod 8 = 1`), `lean_int16_shift_left` on `1` and the bits of `-1` returns `32768` (the amount
  is `15`), `lean_int32_shift_right` on the bits of the minimum and of `-31` returns those of
  `-1073741824` (the amount is `1`), `lean_int64_shift_left` on `3` and `66` returns `12`, and
  `lean_int64_shift_right` on the bits of the minimum and `63` returns those of `-1`; and each of
  the eight at every argument.
* `@[header_row]` rejects a row of `Int8.shiftLeft` whose C function is `lean_int8_shift_right`.
  The kernel rejects the body of `lean_int8_land` for `lean_int8_shift_right`, and that of
  `lean_int32_shift_left` for `lean_int64_shift_left`, in `CertiLeanTest.Header.Definitions`.
-/

#assert_axioms CertiLean.Tactic.Header.Int8.computes_shiftLeft
  CertiLean.Tactic.Header.Int8.computes_shiftRight
  CertiLean.Tactic.Header.Int16.computes_shiftLeft
  CertiLean.Tactic.Header.Int16.computes_shiftRight
  CertiLean.Tactic.Header.Int32.computes_shiftLeft
  CertiLean.Tactic.Header.Int32.computes_shiftRight
  CertiLean.Tactic.Header.Int64.computes_shiftLeft
  CertiLean.Tactic.Header.Int64.computes_shiftRight

namespace CertiLeanTest.Header.SignedShift

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64] do
    let symbol := type.toString.toLower
    expectRow (type ++ `shiftLeft) s!"lean_{symbol}_shift_left"
      (some (`CertiLean.Tactic.Header ++ type ++ `computes_shiftLeft))
    expectRow (type ++ `shiftRight) s!"lean_{symbol}_shift_right"
      (some (`CertiLean.Tactic.Header ++ type ++ `computes_shiftRight))
    -- Not the C function of the unsigned shift or of the other shift.
    expectRow (type ++ `shiftRight) s!"lean_u{symbol}_shift_right" none
    expectRow (type ++ `shiftLeft) s!"lean_{symbol}_shift_right" none

-- The shifts of `ISize`, whose bodies take `sizeof(ptrdiff_t) * 8`, have the theorems of
-- `Tactic.Header.SizeShift`.
run_meta do
  expectRow `ISize.shiftLeft "lean_isize_shift_left"
    (some ``CertiLean.Tactic.Header.ISize.computes_shiftLeft)
  expectRow `ISize.shiftRight "lean_isize_shift_right"
    (some ``CertiLean.Tactic.Header.ISize.computes_shiftRight)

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

end CertiLeanTest.Header.SignedShift

/-!
# Tests for the shifts of `size_t` and `ptrdiff_t`

* The theorems of `Tactic.Header.SizeShift` depend on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound` (the generated `USize.computes_shiftLeft` and
  `computes_shiftRight` with the other theorems of `Tactic.Header.USize`, in
  `CertiLeanTest.Header.UnsignedWords`).
* `headerTheorem?` maps `USize.shiftLeft`, `USize.shiftRight`, `ISize.shiftLeft` and
  `ISize.shiftRight` and their C functions to their theorems, and matches neither the C function
  of the `uint64_t` or `int64_t` shift nor that of the other shift.
* The bodies at the parameters `1` and `2` and the temporaries `3`, `4` and `5`:
  `lean_isize_shift_right` on the bits of `-128` and `65` has an execution returning those of `-64`
  (the amount is `65 % 64 = 1`), on the bits of `-128` and `-1` those of `-1` (the amount is `63`),
  `lean_isize_shift_left` on `3` and the bits of `-63` has an execution returning `6` (the amount is
  `((-63 % 64) + 64) % 64 = 1`), and `lean_usize_shift_left` and `lean_usize_shift_right` on a word
  and `65` have executions returning it shifted by `1` when `System.Platform.numBits = 64`.
* `@[header_row]` rejects a row of `ISize.shiftLeft` whose C function is `lean_isize_shift_right`.
  The kernel rejects the body of `lean_uint64_shift_left` (the amount `b % 64`, without
  `sizeof`) for `lean_usize_shift_left`, and that of `lean_int64_shift_right` for
  `lean_isize_shift_left`, in `CertiLeanTest.Header.Definitions`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

#assert_axioms CertiLean.Tactic.Header.SizeShift.sizeOf_long
  CertiLean.Tactic.Header.USize.toUInt64_shiftLeft_of_numBits
  CertiLean.Tactic.Header.USize.toUInt64_shiftRight_of_numBits
  CertiLean.Tactic.Header.ISize.toInt64_shiftLeft
  CertiLean.Tactic.Header.ISize.toInt64_shiftRight
  CertiLean.Tactic.Header.UIntType.computes_sizeShiftLeft
  CertiLean.Tactic.Header.UIntType.computes_sizeShiftRight
  CertiLean.Tactic.Header.ISize.computes_sizeShiftLeft
  CertiLean.Tactic.Header.ISize.computes_sizeShiftRight
  CertiLean.Tactic.Header.ISize.computes_shiftLeft
  CertiLean.Tactic.Header.ISize.computes_shiftRight
  CertiLean.Tactic.Header.USize.computes_shiftLeft
  CertiLean.Tactic.Header.USize.computes_shiftRight

namespace CertiLeanTest.Header.SizeShift

run_meta do
  for (type, word) in [(`USize, "usize"), (`ISize, "isize")] do
    expectRow (type ++ `shiftLeft) s!"lean_{word}_shift_left"
      (some (`CertiLean.Tactic.Header ++ type ++ `computes_shiftLeft))
    expectRow (type ++ `shiftRight) s!"lean_{word}_shift_right"
      (some (`CertiLean.Tactic.Header ++ type ++ `computes_shiftRight))
    -- Not the C function of the other shift.
    expectRow (type ++ `shiftLeft) s!"lean_{word}_shift_right" none
    expectRow (type ++ `shiftRight) s!"lean_{word}_shift_left" none
  -- Not the C function of the 64-bit shift.
  expectRow `USize.shiftLeft "lean_uint64_shift_left" none
  expectRow `USize.shiftRight "lean_uint64_shift_right" none
  expectRow `ISize.shiftLeft "lean_int64_shift_left" none
  expectRow `ISize.shiftRight "lean_int64_shift_right" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

-- `-128 >> (65 % 64)` is `-64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftRight .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 18446744073709551488, .long 65] (.long 18446744073709551552) :=
  ISize.computes_sizeShiftRight (by decide) (by decide) (by decide) (by decide) (-128) 65

-- `-128 >> 63` is `-1`: the amount `-1` is `63` modulo `64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftRight .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one))
      (.bit1 (.bit0 .one)))
    [.long 18446744073709551488, .long 18446744073709551615] (.long 18446744073709551615) :=
  ISize.computes_sizeShiftRight (by decide) (by decide) (by decide) (by decide) (-128) (-1)

-- `3 << 1` is `6`: the amount `-63` is `1` modulo `64`.
example : Computes program runtime
    (SignedHeaderClight.sizeShiftLeft .one (.bit0 .one) (.bit1 .one) (.bit0 (.bit0 .one)))
    [.long 3, .long 18446744073709551553] (.long 6) :=
  ISize.computes_sizeShiftLeft (by decide) (by decide) 3 (-63)

-- A shift of `size_t` by `65` is the shift by `1`.
example (numBits : System.Platform.numBits = 64) (a b : USize) (amount : b.toUInt64 = 65) :
    Computes program runtime (UIntHeaderClight.sizeShiftLeft .one (.bit0 .one))
      [.long a.toUInt64, .long 65] (.long (a.toUInt64 <<< 1)) := by
  have h := UIntType.computes_sizeShiftLeft (program := program) (runtime := runtime)
    (first := .one) (second := .bit0 .one) numBits (by decide) a b
  simp only [UIntType.value, USize.toUInt64_shiftLeft_of_numBits numBits, amount] at h
  exact h

example (numBits : System.Platform.numBits = 64) (a b : USize) (amount : b.toUInt64 = 65) :
    Computes program runtime (UIntHeaderClight.sizeShiftRight .one (.bit0 .one))
      [.long a.toUInt64, .long 65] (.long (a.toUInt64 >>> 1)) := by
  have h := UIntType.computes_sizeShiftRight (program := program) (runtime := runtime)
    (first := .one) (second := .bit0 .one) numBits (by decide) a b
  simp only [UIntType.value, USize.toUInt64_shiftRight_of_numBits numBits, amount] at h
  exact h

/--
error: ISize.shiftLeft is implemented by the C function lean_isize_shift_left, not
lean_isize_shift_right
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.shiftLeft "lean_isize_shift_right"]
theorem wrongSymbol (numBits : System.Platform.numBits = 64) {first second size rhs : Clight.Ident}
    (distinct : first ≠ second) (distinctSizeRhs : size ≠ rhs) (a b : _root_.ISize) :
    Computes program runtime (SignedHeaderClight.sizeShiftLeft first second size rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.long (ISize.shiftLeft a b).toUSize.toUInt64) :=
  ISize.computes_shiftLeft numBits distinct distinctSizeRhs a b

end CertiLeanTest.Header.SizeShift

/-!
# Tests for the rows of `ISize` as the 64-bit word

* `ISize.toInt64_toISize` and the 12 header theorems of `Simulation.Rows.SignedWord` depend on no
  axiom outside `propext`, `Classical.choice` and `Quot.sound`.
* `headerTheorem?` maps each of the 12 functions of `Generate.wordRows` (`ISize.add`, `ISize.sub`,
  `ISize.mul`, `ISize.neg`, `Int8.toISize` … `Int64.toISize`, `ISize.toInt8` … `ISize.toInt64`)
  and its C function to its generated theorem, and matches neither the C function of the `Int64`
  operation (`lean_int64_add` for `ISize.add`), nor that of the unsigned word (`lean_usize_add`),
  of another operation (`lean_isize_sub` for `ISize.neg`) or of the conversion of `Int64`
  (`lean_int8_to_int64` for `Int8.toISize`, `lean_int64_to_int32` for `ISize.toInt32`).
* A row at each width, on 64-bit targets (`System.Platform.numBits = 64`, which the kernel does
  not decide), at the parameters `1` and `2`: `lean_isize_add` on the words of `-1` and `1`
  returns `0`, `lean_isize_mul` on those of the minimum `-9223372036854775808` and `-1` returns
  the minimum, as `lean_isize_neg` on the minimum (both wrap); `lean_int8_to_isize`,
  `lean_int16_to_isize`, `lean_int32_to_isize` and `lean_int64_to_isize` on the bits of the
  minimum of their type return its sign extension to the `size_t` word (`2^64 - 128`, …), and
  `lean_isize_to_int8` … `lean_isize_to_int64` on the word of `-1` return the bits of `-1` at
  their width (`255`, …). `lean_isize_sub`, `lean_isize_mul` and `lean_isize_neg` also at every
  argument.
* `@[header_row]` rejects a row of `ISize.add` whose C function is `lean_isize_sub`. The kernel
  rejects the body of `lean_isize_sub` (or of the conversion of `Int16`) for `lean_isize_add`
  (for `lean_int8_to_isize`) in `CertiLeanTest.Header.Definitions`.
-/

open CertiLean.Tactic.Header.ISize (toInt64_toISize)

#assert_axioms CertiLean.Tactic.Header.ISize.toInt64_toISize
  CertiLean.Tactic.Header.ISize.computes_add CertiLean.Tactic.Header.ISize.computes_sub
  CertiLean.Tactic.Header.ISize.computes_mul CertiLean.Tactic.Header.ISize.computes_neg
  CertiLean.Tactic.Header.Int8.computes_toISize CertiLean.Tactic.Header.Int16.computes_toISize
  CertiLean.Tactic.Header.Int32.computes_toISize CertiLean.Tactic.Header.Int64.computes_toISize
  CertiLean.Tactic.Header.ISize.computes_toInt8 CertiLean.Tactic.Header.ISize.computes_toInt16
  CertiLean.Tactic.Header.ISize.computes_toInt32 CertiLean.Tactic.Header.ISize.computes_toInt64

namespace CertiLeanTest.Header.SignedWord

run_meta do
  for name in [`add, `sub, `mul, `neg] do
    expectRow (`ISize ++ name) s!"lean_isize_{name}"
      (some (`CertiLean.Tactic.Header.ISize ++ (`computes).appendAfter s!"_{name}"))
  for type in [`Int8, `Int16, `Int32, `Int64] do
    let symbol := type.toString.toLower
    expectRow (type ++ `toISize) s!"lean_{symbol}_to_isize"
      (some (`CertiLean.Tactic.Header ++ type ++ `computes_toISize))
    expectRow (`ISize ++ (`to).appendAfter type.toString) s!"lean_isize_to_{symbol}"
      (some (`CertiLean.Tactic.Header.ISize ++ (`computes_to).appendAfter type.toString))

-- Not the C function of the `Int64` operation, of the unsigned word, of another conversion or of
-- another operation.
run_meta expectRow `ISize.add "lean_int64_add" none
run_meta expectRow `ISize.add "lean_usize_add" none
run_meta expectRow `ISize.neg "lean_isize_sub" none
run_meta expectRow `Int8.toISize "lean_int8_to_int64" none
run_meta expectRow `ISize.toInt32 "lean_int64_to_int32" none

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

/-- The `long` type of `int64_t` and `ptrdiff_t`. -/
abbrev long : Clight.CType := .long .signed Clight.noAttr

/-- The `size_t` word of `x` on 64-bit targets is the `uint64_t` word of `x.toInt64`. -/
theorem word (numBits : System.Platform.numBits = 64) (x : ISize) :
    x.toUSize.toUInt64 = x.toInt64.toUInt64 :=
  CertiLean.Tactic.Header.ISize.toUSize_toUInt64 numBits x

/-- `ISize.add` in the notation of the core lemma `Int64.toISize_add`. -/
theorem add_eq (a b : ISize) : ISize.add a b = a + b := rfl

/-- `ISize.mul` in the notation of the core lemma `Int64.toISize_mul`. -/
theorem mul_eq (a b : ISize) : ISize.mul a b = a * b := rfl

/-- `ISize.neg` in the notation of the core lemma `Int64.toISize_neg`. -/
theorem neg_eq (a : ISize) : ISize.neg a = -a := rfl

-- The operations at the parameters `1` and `2`, on the words of `-1` and `1` (`add` wraps to `0`),
-- of the minimum `-9223372036854775808` and `-1` (`mul` wraps to the minimum) and of the minimum
-- (`neg` wraps to it).
example (numBits : System.Platform.numBits = 64) :
    Computes program runtime (UIntHeaderClight.add .uint64 .one (.bit0 .one))
      [.long 18446744073709551615, .long 1] (.long 0) := by
  have row := ISize.computes_add (program := program) (runtime := runtime) numBits
    (by decide : (.one : Clight.Ident) ≠ .bit0 .one) (Int64.toISize (-1)) (Int64.toISize 1)
  simp only [word numBits, add_eq, ← Int64.toISize_add,
    toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime (UIntHeaderClight.mul .uint64 .one (.bit0 .one))
      [.long 9223372036854775808, .long 18446744073709551615] (.long 9223372036854775808) := by
  have row := ISize.computes_mul (program := program) (runtime := runtime) numBits
    (by decide : (.one : Clight.Ident) ≠ .bit0 .one) (Int64.toISize (-9223372036854775808))
    (Int64.toISize (-1))
  simp only [word numBits, mul_eq, ← Int64.toISize_mul,
    toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime (UIntHeaderClight.neg .uint64 .one)
      [.long 9223372036854775808] (.long 9223372036854775808) := by
  have row := ISize.computes_neg (program := program) (runtime := runtime) (first := .one) numBits
    (Int64.toISize (-9223372036854775808))
  simp only [word numBits, neg_eq, ← Int64.toISize_neg,
    toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) (a b : ISize) :
    Computes program runtime (UIntHeaderClight.sub .uint64 .one (.bit0 .one))
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a - b).toUSize.toUInt64) :=
  ISize.computes_sub numBits (by decide) a b

example (numBits : System.Platform.numBits = 64) (a b : ISize) :
    Computes program runtime (UIntHeaderClight.mul .uint64 .one (.bit0 .one))
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64] (.long (a * b).toUSize.toUInt64) :=
  ISize.computes_mul numBits (by decide) a b

example (numBits : System.Platform.numBits = 64) (a : ISize) :
    Computes program runtime (UIntHeaderClight.neg .uint64 .one)
      [.long a.toUSize.toUInt64] (.long (-a).toUSize.toUInt64) :=
  ISize.computes_neg numBits a

-- The conversions to `ISize` at each width, on the bits of the minimum: the sign extension to the
-- `size_t` word.
example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type long .uint64
        .one)
      [.int 128] (.long 18446744073709551488) := by
  have row := Int8.computes_toISize (program := program) (runtime := runtime) (first := .one)
    numBits (-128)
  simp only [word numBits, Int8.toInt64_toISize] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type long
        .uint64 .one)
      [.int 32768] (.long 18446744073709518848) := by
  have row := Int16.computes_toISize (program := program) (runtime := runtime) (first := .one)
    numBits (-32768)
  simp only [word numBits, Int16.toInt64_toISize] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint32Type ScalarClight.signedIntType long
        .uint64 .one)
      [.int 2147483648] (.long 18446744071562067968) := by
  have row := Int32.computes_toISize (program := program) (runtime := runtime) (first := .one)
    numBits (-2147483648)
  simp only [word numBits, Int32.toInt64_toISize] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint64Type long long .uint64 .one)
      [.long 9223372036854775808] (.long 9223372036854775808) := by
  have row := Int64.computes_toISize (program := program) (runtime := runtime) (first := .one)
    numBits (-9223372036854775808)
  simp only [word numBits, toInt64_toISize numBits] at row
  exact row

-- The conversions from `ISize` at each width, on the word of `-1`: the bits of `-1` at the width.
example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint64Type long BoolHeaderClight.int8Type .uint8
        .one)
      [.long 18446744073709551615] (.int 255) := by
  have row := ISize.computes_toInt8 (program := program) (runtime := runtime) (first := .one)
    numBits (Int64.toISize (-1))
  simp only [word numBits, ← ISize.toInt8_toInt64, toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint64Type long BoolHeaderClight.int16Type
        .uint16 .one)
      [.long 18446744073709551615] (.int 65535) := by
  have row := ISize.computes_toInt16 (program := program) (runtime := runtime) (first := .one)
    numBits (Int64.toISize (-1))
  simp only [word numBits, ← ISize.toInt16_toInt64, toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint64Type long ScalarClight.signedIntType
        .uint32 .one)
      [.long 18446744073709551615] (.int 4294967295) := by
  have row := ISize.computes_toInt32 (program := program) (runtime := runtime) (first := .one)
    numBits (Int64.toISize (-1))
  simp only [word numBits, ← ISize.toInt32_toInt64, toInt64_toISize numBits] at row
  exact row

example (numBits : System.Platform.numBits = 64) :
    Computes program runtime
      (SignedHeaderClight.conversion ScalarClight.uint64Type long long .uint64 .one)
      [.long 18446744073709551615] (.long 18446744073709551615) := by
  have row := ISize.computes_toInt64 (program := program) (runtime := runtime) (first := .one)
    numBits (Int64.toISize (-1))
  simp only [word numBits, toInt64_toISize numBits] at row
  exact row

/--
error: ISize.add is implemented by the C function lean_isize_add, not lean_isize_sub
-/
#guard_msgs (whitespace := lax) in
@[header_row ISize.add "lean_isize_sub"]
theorem wrongSymbol (numBits : System.Platform.numBits = 64) {first second : Clight.Ident}
    (distinct : first ≠ second) (a b : ISize) :
    Computes program runtime (UIntHeaderClight.add .uint64 first second)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.long (ISize.add a b).toUSize.toUInt64) :=
  ISize.computes_add numBits distinct a b

end CertiLeanTest.Header.SignedWord
