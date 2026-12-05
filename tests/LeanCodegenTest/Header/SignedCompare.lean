/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the comparisons of the signed integer types of `lean.h`

* Every theorem of `Tactic.Header.SignedCompare` (and of the other modules of the namespaces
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

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header

#assert_axioms prefix LeanCodegen.Tactic.Header.Int8
#assert_axioms prefix LeanCodegen.Tactic.Header.Int16
#assert_axioms prefix LeanCodegen.Tactic.Header.Int32
#assert_axioms prefix LeanCodegen.Tactic.Header.Int64
#assert_axioms prefix LeanCodegen.Tactic.Header.ISize

namespace LeanCodegenTest.Header.SignedCompare

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    for (name, symbol) in [(`decEq, "dec_eq"), (`decLt, "dec_lt"), (`decLe, "dec_le")] do
      let cSymbol := s!"lean_{type.toString.toLower}_{symbol}"
      expectRow (type ++ name) cSymbol
        (some (`LeanCodegen.Tactic.Header ++ type ++ (`computes).appendAfter s!"_{name}"))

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
error: the hypothesis lhs = rhs of LeanCodegenTest.Header.SignedCompare.vacuousCompare is not decided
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
LeanCodegenTest.Header.SignedCompare.vacuousSize is not decided true at the distinct identifiers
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

end LeanCodegenTest.Header.SignedCompare
