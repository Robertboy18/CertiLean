/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.SignedWord
import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the rows of `ISize` as the 64-bit word

* `ISize.toInt64_toISize` and the 12 header theorems of `Tactic.Header.SignedWord` depend on no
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
  (for `lean_int8_to_isize`) in `LeanCodegenTest.Header.Definitions`.
-/

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header
open LeanCodegen.Tactic.Header.ISize (toInt64_toISize)

#assert_axioms LeanCodegen.Tactic.Header.ISize.toInt64_toISize
  LeanCodegen.Tactic.Header.ISize.computes_add LeanCodegen.Tactic.Header.ISize.computes_sub
  LeanCodegen.Tactic.Header.ISize.computes_mul LeanCodegen.Tactic.Header.ISize.computes_neg
  LeanCodegen.Tactic.Header.Int8.computes_toISize LeanCodegen.Tactic.Header.Int16.computes_toISize
  LeanCodegen.Tactic.Header.Int32.computes_toISize LeanCodegen.Tactic.Header.Int64.computes_toISize
  LeanCodegen.Tactic.Header.ISize.computes_toInt8 LeanCodegen.Tactic.Header.ISize.computes_toInt16
  LeanCodegen.Tactic.Header.ISize.computes_toInt32 LeanCodegen.Tactic.Header.ISize.computes_toInt64

namespace LeanCodegenTest.Header.SignedWord

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta do
  for name in [`add, `sub, `mul, `neg] do
    expectRow (`ISize ++ name) s!"lean_isize_{name}"
      (some (`LeanCodegen.Tactic.Header.ISize ++ (`computes).appendAfter s!"_{name}"))
  for type in [`Int8, `Int16, `Int32, `Int64] do
    let symbol := type.toString.toLower
    expectRow (type ++ `toISize) s!"lean_{symbol}_to_isize"
      (some (`LeanCodegen.Tactic.Header ++ type ++ `computes_toISize))
    expectRow (`ISize ++ (`to).appendAfter type.toString) s!"lean_isize_to_{symbol}"
      (some (`LeanCodegen.Tactic.Header.ISize ++ (`computes_to).appendAfter type.toString))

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
  LeanCodegen.Tactic.Header.ISize.toUSize_toUInt64 numBits x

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

end LeanCodegenTest.Header.SignedWord
