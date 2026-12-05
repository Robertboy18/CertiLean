/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedBitwise
import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the bitwise operations of the signed integer types of `lean.h`

* Every theorem of `Tactic.Header.SignedBitwise` (and of the other modules of the namespaces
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms LeanCodegen.Tactic.Header.binary_bitwise

namespace LeanCodegenTest.Header.SignedBitwise

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for type in [`Int8, `Int16, `Int32, `Int64, `ISize] do
    for name in [`land, `lor, `xor, `complement] do
      let cSymbol := s!"lean_{type.toString.toLower}_{name}"
      expectRow (type ++ name) cSymbol
        (some (`LeanCodegen.Tactic.Header ++ type ++ (`computes).appendAfter s!"_{name}"))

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
error: the hypothesis lhs = rhs of LeanCodegenTest.Header.SignedBitwise.vacuousBitwise is not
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

end LeanCodegenTest.Header.SignedBitwise
