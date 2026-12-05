/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.Log2
import LeanCodegen.Runtime.Header.Inline.Signed
import LeanCodegen.Runtime.Header.Inline.SignedArithmetic
import LeanCodegen.Runtime.Header.Inline.SizeShift
import LeanCodegen.Tactic.Header.Generate.Signed
import LeanCodegen.Tactic.LoweringCases

/-!
# The table of the integer and `Bool` header functions

`UIntHeaderClight.definitions` lists, for each of the 210 integer and `Bool` functions of `lean.h`
that a header row states (`@[header_row]`) and for the three conversions `lean_uint8_to_nat`,
`lean_uint16_to_nat` and `lean_uint32_to_nat`, the C symbol, the C names of its parameters in
`lean.h`, of its temporaries and of the functions and structures its body names, and its Clight1
body over every naming `ident : String → Clight.Ident` of these names:

* the 100 unsigned functions of `Tactic.Header.UInt8`, …, `Tactic.Header.USize`, with the bodies
  of `Runtime.Header.Inline.UInt`, for `lean_uint8_log2`, …, `lean_usize_log2` the loop
  `UIntHeaderClight.log2` of `Runtime.Header.Inline.Log2` (parameter `a`, variable `res`), and,
  for `lean_usize_shift_left` and `lean_usize_shift_right`,
  `UIntHeaderClight.sizeShiftLeft` and `sizeShiftRight` of `Runtime.Header.Inline.SizeShift` (the
  five conversions `lean_uintN_to_float` and `lean_usize_to_float` are rows of
  `Tactic.Header.LeanFloat` and are not listed); the rows of `lean_usize_add`, `_sub`, `_mul`,
  `_shift_left`, `_shift_right`, `_complement`, `_neg`, `_log2` and `lean_uint64_to_usize` assume
  `System.Platform.numBits = 64`, a family of rows for 64-bit targets only;
* the 16 signed functions of `Tactic.Header.Signed`, whose bodies are the unsigned ones (the four
  conversions `lean_intN_to_float` are rows of `Tactic.Header.LeanFloat` and are not listed);
* the 12 conversions between the signed types of `Tactic.Header.SignedConversion`, with the
  bodies of `Runtime.Header.Inline.Signed`;
* the 10 conversions of `Tactic.Header.Bool`, with the bodies of `Runtime.Header.Inline.UInt` and
  `Runtime.Header.Inline.Bool`;
* the 15 signed comparisons `lean_intN_dec_eq`, `_dec_lt` and `_dec_le` and `lean_isize_dec_eq`,
  `_dec_lt` and `_dec_le` of `Tactic.Header.SignedCompare`, with the body
  `SignedHeaderClight.compare`, generated from the signed types and the comparisons
  (`signed_compare_definitions%`, `Tactic.Header.Generate.Signed`); the rows of `ISize` assume
  `System.Platform.numBits = 64`, a family of rows for 64-bit targets only;
* the 20 bitwise operations `lean_intN_land`, `_lor`, `_xor` and `_complement` and
  `lean_isize_land`, `_lor`, `_xor` and `_complement` of `Tactic.Header.SignedBitwise`, with the
  bodies `SignedHeaderClight.bitwise` and `SignedHeaderClight.complement`, generated from the
  signed types and the bitwise operations (`signed_bitwise_definitions%`,
  `Tactic.Header.Generate.Signed`); the rows of `ISize` assume `System.Platform.numBits = 64`;
* the 10 shifts `lean_intN_shift_left` and `lean_intN_shift_right` of `Tactic.Header.SignedShift`
  and `lean_isize_shift_left` and `lean_isize_shift_right` of `Tactic.Header.SizeShift`, with the
  bodies `SignedHeaderClight.shiftLeft` and `SignedHeaderClight.shiftRight` of
  `Runtime.Header.Inline.SignedShift` and, at `ISize`, `SignedHeaderClight.sizeShiftLeft` and
  `sizeShiftRight` of `Runtime.Header.Inline.SizeShift`, generated from the same table
  (`signedShiftRows` in `signed_bitwise_definitions%`); the rows of `ISize` assume
  `System.Platform.numBits = 64`;
* the 5 functions `lean_intN_abs` and `lean_isize_abs` and the 10 functions `lean_intN_div`,
  `lean_intN_mod`, `lean_isize_div` and `lean_isize_mod` of `Tactic.Header.SignedArithmetic`, with
  the bodies `SignedHeaderClight.abs`, `SignedHeaderClight.widened` (at `int8_t` … `int32_t`) and
  `SignedHeaderClight.checked` (at `int64_t` and `ptrdiff_t`) of
  `Runtime.Header.Inline.SignedArithmetic`, generated from the tables `signedAbsRows` and
  `signedDivisionRows` (in `signed_bitwise_definitions%`); the rows of `ISize` assume
  `System.Platform.numBits = 64`;
* the 12 functions of `ISize` as the 64-bit word `lean_isize_add`, `_sub`, `_mul`, `_neg`,
  `lean_intN_to_isize` and `lean_isize_to_intN` of `Tactic.Header.SignedWord`, with the bodies of
  `Int64` (`UIntHeaderClight.add` … at `.uint64`, `SignedHeaderClight.conversion` at the types of
  `int64_t`), generated from the one table `Tactic.Header.Generate.wordRows`
  (`isize_word_definitions%`); their rows assume `System.Platform.numBits = 64`;
* the 3 conversions `lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` (the
  externs `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat`), with the body `toNat` at the sizes
  `.i8`, `.i16` and `.i32` (`toNatDefinitions`): they have no header row, since their result is a
  `lean_object *`; their source step is `Source.Model.Prim.uintToNat` and their route
  `Clight1Literal.callsRefine_uintToNat`;
* the conversion `lean_uint64_to_nat` (the extern `UInt64.toNat`), with the body `uint64ToNat`
  (`uint64ToNatDefinition`): it has no header row either; its source step is
  `Source.Model.Prim.uint64ToNat` and its route `Clight1Literal.callsRefine_uint64ToNat`.

The names are those of `lean.h`: `a1` and `a2` (or `a` and `b`) for the parameters of a binary
function, `a` for a unary function or a conversion; `div` and `mod` also name the temporary
`temporaryName` of their conditional, and a signed comparison or a signed `land`, `lor` or `xor` the
temporaries `lhs` and `rhs` of the signed values of its parameters, a signed `complement` the
temporary `arg` of the signed value of its parameter `a`, a signed `shift_right` the temporaries
`lhs` and `rhs` of the signed value of `a1` and of the shift amount, and a signed `shift_left` the
temporary `rhs` of the shift amount (at `ISize` both also the temporary `size` of
`sizeof(ptrdiff_t) * 8`, before `rhs`); `lean_uintN_to_nat` names its parameter
`a`, the temporary `temporaryName` of its call, the function `lean_usize_to_nat` it calls and the
structure `lean_object` of its result type (`toNatNames`); `lean_uint64_to_nat` names its parameter
`n`, the temporaries `temporaryName` and `bigTemporaryName` of its two calls, the functions
`lean_box` and `lean_big_uint64_to_nat` it calls and the structure `lean_object`
(`uint64ToNatNames`). The header
theorems take the identifiers of the names in this order.

`UIntHeaderClight.function? symbol ident` is the body of `symbol` over the naming `ident`. The
test `LeanCodegenTest.Header.Definitions` checks, in the kernel, that the symbols are those of the
integer and `Bool` header rows and that each body is the function of the theorem of its row. A
header build that defines these functions as internal functions (a prototype of a `static inline`
function of `lean.h` refers to its definition, C11 6.2.2p4-5) takes them from this table.

`UIntHeaderClight.headerDefinition context definition` is the definition of `definition` in a
lowering context: the identifier of its symbol with its body over the identifiers of the context
(`identifierOf`), when the context has an identifier for each of its names.
`exists_of_mem_mapM_headerDefinition` states what a successful traversal of a list of entries
contains.

The signed functions listed are thus `add`, `sub`, `mul`, `neg`, `div`, `mod`, `abs`, the
comparisons, the bitwise operations, the shifts and the conversions between the signed types, at
`Int8`, …, `Int64` and `ISize`. Not listed: the conversions to `Float` and to `Float32` of
`Tactic.Header.LeanFloat` (above) and `Tactic.Header.LeanFloat32`, `lean_isize_to_float` and
`lean_isize_to_float32` included, and the functions without a header row: those on `Nat` and
`Int` objects (`lean_uintN_of_nat`, `_of_nat_mk` and `_to_nat` beyond the four above,
`lean_intN_of_int`, `_of_nat` and `_to_int`, `lean_int64_to_int_sint`, at `usize` and `isize`
too), `lean_uint64_mix_hash`, `lean_uintN_once`, and `lean_usize_add_checked`, `_mul_checked`,
`_add_would_overflow` and `_mul_would_overflow` (`N` = 8, 16, 32, 64 and `usize`).
-/

namespace LeanCodegen.EmitC.UIntHeaderClight

open LeanCodegen.CompCert.V318

/-- An integer or `Bool` function of `lean.h`: its C symbol, the C names of its parameters in
`lean.h` and of its temporaries (`names`, the parameters first), and its Clight1 body over a naming
`ident` of the C names by Clight identifiers. -/
structure Definition where
  symbol : String
  names : List String
  function : (String → Clight.Ident) → Clight.Function

/-- The C name of the temporary of the conditional of `div` and `mod`, and of the call of
`lean_usize_to_nat` in `lean_uintN_to_nat`: the temporary
`Tactic.Header.Generate.compilerTemporary` of the generated signed rows. -/
def temporaryName : String := Tactic.Header.Generate.compilerTemporary

/-- The C names of `lean_uintN_to_nat`: its parameter `a`, the temporary of its call
(`temporaryName`), the function `lean_usize_to_nat` it calls and the structure `lean_object` of
its result type. -/
def toNatNames : List String := ["a", temporaryName, "lean_usize_to_nat", "lean_object"]

/-- The body `toNat` at the integer size `size` over the naming `ident` of the names
`toNatNames`: `lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` at `.i8`, `.i16`
and `.i32`. -/
def toNatFunction (size : Clight.IntSize) (ident : String → Clight.Ident) : Clight.Function :=
  toNat size (ident "a") (ident temporaryName) (ident "lean_usize_to_nat") (ident "lean_object")

/-- `lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` with the body `toNat` at
the sizes `.i8`, `.i16` and `.i32` over the names `toNatNames` (`toNatFunction`). -/
def toNatDefinitions : List Definition :=
  [(Clight.IntSize.i8, "lean_uint8_to_nat"), (.i16, "lean_uint16_to_nat"),
    (.i32, "lean_uint32_to_nat")].map fun (size, symbol) =>
    ⟨symbol, toNatNames, toNatFunction size⟩

/-- The C name of the temporary of the call of `lean_big_uint64_to_nat` in `lean_uint64_to_nat`. -/
def bigTemporaryName : String := "lean_header_big_temporary"

/-- The C names of `lean_uint64_to_nat`: its parameter `n`, the temporaries of its calls of
`lean_box` (`temporaryName`) and `lean_big_uint64_to_nat` (`bigTemporaryName`), the functions
`lean_box` and `lean_big_uint64_to_nat` it calls and the structure `lean_object` of its result
type. -/
def uint64ToNatNames : List String :=
  ["n", temporaryName, bigTemporaryName, "lean_box", "lean_big_uint64_to_nat", "lean_object"]

/-- The body `uint64ToNat` of `lean_uint64_to_nat` over the naming `ident` of the names
`uint64ToNatNames`. -/
def uint64ToNatFunction (ident : String → Clight.Ident) : Clight.Function :=
  uint64ToNat (ident "n") (ident temporaryName) (ident bigTemporaryName) (ident "lean_box")
    (ident "lean_big_uint64_to_nat") (ident "lean_object")

/-- `lean_uint64_to_nat` with the body `uint64ToNat` over the names `uint64ToNatNames`
(`uint64ToNatFunction`). -/
def uint64ToNatDefinition : Definition :=
  ⟨"lean_uint64_to_nat", uint64ToNatNames, uint64ToNatFunction⟩

/-- The integer and `Bool` functions of `lean.h` that the header rows state: the unsigned ones in
the order of their rows, then the signed ones, then the `Bool` conversions, then the signed
comparisons (`signed_compare_definitions%`); then the conversions `lean_uintN_to_nat`
(`toNatDefinitions`) and `lean_uint64_to_nat` (`uint64ToNatDefinition`), which have no row. -/
def definitions : List Definition := [
  ⟨"lean_uint8_add", ["a1", "a2"], fun ident => add .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_sub", ["a1", "a2"], fun ident => sub .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_mul", ["a1", "a2"], fun ident => mul .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_div", ["a1", "a2", temporaryName],
    fun ident => div .uint8 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint8_mod", ["a1", "a2", temporaryName],
    fun ident => mod .uint8 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint8_land", ["a", "b"], fun ident => land .uint8 (ident "a") (ident "b")⟩,
  ⟨"lean_uint8_lor", ["a", "b"], fun ident => lor .uint8 (ident "a") (ident "b")⟩,
  ⟨"lean_uint8_xor", ["a", "b"], fun ident => xor .uint8 (ident "a") (ident "b")⟩,
  ⟨"lean_uint8_shift_left", ["a", "b"], fun ident => shiftLeft .uint8 (ident "a") (ident "b")⟩,
  ⟨"lean_uint8_shift_right", ["a", "b"], fun ident => shiftRight .uint8 (ident "a") (ident "b")⟩,
  ⟨"lean_uint8_complement", ["a"], fun ident => complement .uint8 (ident "a")⟩,
  ⟨"lean_uint8_neg", ["a"], fun ident => neg .uint8 (ident "a")⟩,
  ⟨"lean_uint8_log2", ["a", "res"], fun ident => log2 .uint8 (ident "a") (ident "res")⟩,
  ⟨"lean_uint8_dec_eq", ["a1", "a2"], fun ident => decEq .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_dec_lt", ["a1", "a2"], fun ident => decLt .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_dec_le", ["a1", "a2"], fun ident => decLe .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint8_to_uint16", ["a"], fun ident => conversion .uint8 .uint16 (ident "a")⟩,
  ⟨"lean_uint8_to_uint32", ["a"], fun ident => conversion .uint8 .uint32 (ident "a")⟩,
  ⟨"lean_uint8_to_uint64", ["a"], fun ident => conversion .uint8 .uint64 (ident "a")⟩,
  ⟨"lean_uint8_to_usize", ["a"], fun ident => conversion .uint8 .usize (ident "a")⟩,
  ⟨"lean_uint16_add", ["a1", "a2"], fun ident => add .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_sub", ["a1", "a2"], fun ident => sub .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_mul", ["a1", "a2"], fun ident => mul .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_div", ["a1", "a2", temporaryName],
    fun ident => div .uint16 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint16_mod", ["a1", "a2", temporaryName],
    fun ident => mod .uint16 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint16_land", ["a", "b"], fun ident => land .uint16 (ident "a") (ident "b")⟩,
  ⟨"lean_uint16_lor", ["a", "b"], fun ident => lor .uint16 (ident "a") (ident "b")⟩,
  ⟨"lean_uint16_xor", ["a", "b"], fun ident => xor .uint16 (ident "a") (ident "b")⟩,
  ⟨"lean_uint16_shift_left", ["a", "b"], fun ident => shiftLeft .uint16 (ident "a") (ident "b")⟩,
  ⟨"lean_uint16_shift_right", ["a", "b"], fun ident => shiftRight .uint16 (ident "a") (ident "b")⟩,
  ⟨"lean_uint16_complement", ["a"], fun ident => complement .uint16 (ident "a")⟩,
  ⟨"lean_uint16_neg", ["a"], fun ident => neg .uint16 (ident "a")⟩,
  ⟨"lean_uint16_log2", ["a", "res"], fun ident => log2 .uint16 (ident "a") (ident "res")⟩,
  ⟨"lean_uint16_dec_eq", ["a1", "a2"], fun ident => decEq .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_dec_lt", ["a1", "a2"], fun ident => decLt .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_dec_le", ["a1", "a2"], fun ident => decLe .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint16_to_uint8", ["a"], fun ident => conversion .uint16 .uint8 (ident "a")⟩,
  ⟨"lean_uint16_to_uint32", ["a"], fun ident => conversion .uint16 .uint32 (ident "a")⟩,
  ⟨"lean_uint16_to_uint64", ["a"], fun ident => conversion .uint16 .uint64 (ident "a")⟩,
  ⟨"lean_uint16_to_usize", ["a"], fun ident => conversion .uint16 .usize (ident "a")⟩,
  ⟨"lean_uint32_add", ["a1", "a2"], fun ident => add .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_sub", ["a1", "a2"], fun ident => sub .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_mul", ["a1", "a2"], fun ident => mul .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_div", ["a1", "a2", temporaryName],
    fun ident => div .uint32 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint32_mod", ["a1", "a2", temporaryName],
    fun ident => mod .uint32 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint32_land", ["a", "b"], fun ident => land .uint32 (ident "a") (ident "b")⟩,
  ⟨"lean_uint32_lor", ["a", "b"], fun ident => lor .uint32 (ident "a") (ident "b")⟩,
  ⟨"lean_uint32_xor", ["a", "b"], fun ident => xor .uint32 (ident "a") (ident "b")⟩,
  ⟨"lean_uint32_shift_left", ["a", "b"], fun ident => shiftLeft .uint32 (ident "a") (ident "b")⟩,
  ⟨"lean_uint32_shift_right", ["a", "b"], fun ident => shiftRight .uint32 (ident "a") (ident "b")⟩,
  ⟨"lean_uint32_complement", ["a"], fun ident => complement .uint32 (ident "a")⟩,
  ⟨"lean_uint32_neg", ["a"], fun ident => neg .uint32 (ident "a")⟩,
  ⟨"lean_uint32_log2", ["a", "res"], fun ident => log2 .uint32 (ident "a") (ident "res")⟩,
  ⟨"lean_uint32_dec_eq", ["a1", "a2"], fun ident => decEq .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_dec_lt", ["a1", "a2"], fun ident => decLt .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_dec_le", ["a1", "a2"], fun ident => decLe .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint32_to_uint8", ["a"], fun ident => conversion .uint32 .uint8 (ident "a")⟩,
  ⟨"lean_uint32_to_uint16", ["a"], fun ident => conversion .uint32 .uint16 (ident "a")⟩,
  ⟨"lean_uint32_to_uint64", ["a"], fun ident => conversion .uint32 .uint64 (ident "a")⟩,
  ⟨"lean_uint32_to_usize", ["a"], fun ident => conversion .uint32 .usize (ident "a")⟩,
  ⟨"lean_uint64_add", ["a1", "a2"], fun ident => add .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_sub", ["a1", "a2"], fun ident => sub .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_mul", ["a1", "a2"], fun ident => mul .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_div", ["a1", "a2", temporaryName],
    fun ident => div .uint64 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint64_mod", ["a1", "a2", temporaryName],
    fun ident => mod .uint64 (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_uint64_land", ["a", "b"], fun ident => land .uint64 (ident "a") (ident "b")⟩,
  ⟨"lean_uint64_lor", ["a", "b"], fun ident => lor .uint64 (ident "a") (ident "b")⟩,
  ⟨"lean_uint64_xor", ["a", "b"], fun ident => xor .uint64 (ident "a") (ident "b")⟩,
  ⟨"lean_uint64_shift_left", ["a", "b"], fun ident => shiftLeft .uint64 (ident "a") (ident "b")⟩,
  ⟨"lean_uint64_shift_right", ["a", "b"], fun ident => shiftRight .uint64 (ident "a") (ident "b")⟩,
  ⟨"lean_uint64_complement", ["a"], fun ident => complement .uint64 (ident "a")⟩,
  ⟨"lean_uint64_neg", ["a"], fun ident => neg .uint64 (ident "a")⟩,
  ⟨"lean_uint64_log2", ["a", "res"], fun ident => log2 .uint64 (ident "a") (ident "res")⟩,
  ⟨"lean_uint64_dec_eq", ["a1", "a2"], fun ident => decEq .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_dec_lt", ["a1", "a2"], fun ident => decLt .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_dec_le", ["a1", "a2"], fun ident => decLe .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_uint64_to_uint8", ["a"], fun ident => conversion .uint64 .uint8 (ident "a")⟩,
  ⟨"lean_uint64_to_uint16", ["a"], fun ident => conversion .uint64 .uint16 (ident "a")⟩,
  ⟨"lean_uint64_to_uint32", ["a"], fun ident => conversion .uint64 .uint32 (ident "a")⟩,
  ⟨"lean_uint64_to_usize", ["a"], fun ident => conversion .uint64 .usize (ident "a")⟩,
  ⟨"lean_usize_add", ["a1", "a2"], fun ident => add .usize (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_sub", ["a1", "a2"], fun ident => sub .usize (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_mul", ["a1", "a2"], fun ident => sizeMul (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_div", ["a1", "a2", temporaryName],
    fun ident => div .usize (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_usize_mod", ["a1", "a2", temporaryName],
    fun ident => mod .usize (ident "a1") (ident "a2") (ident temporaryName)⟩,
  ⟨"lean_usize_land", ["a", "b"], fun ident => land .usize (ident "a") (ident "b")⟩,
  ⟨"lean_usize_lor", ["a", "b"], fun ident => lor .usize (ident "a") (ident "b")⟩,
  ⟨"lean_usize_xor", ["a", "b"], fun ident => xor .usize (ident "a") (ident "b")⟩,
  ⟨"lean_usize_shift_left", ["a", "b"], fun ident => sizeShiftLeft (ident "a") (ident "b")⟩,
  ⟨"lean_usize_shift_right", ["a", "b"], fun ident => sizeShiftRight (ident "a") (ident "b")⟩,
  ⟨"lean_usize_complement", ["a"], fun ident => complement .usize (ident "a")⟩,
  ⟨"lean_usize_neg", ["a"], fun ident => neg .usize (ident "a")⟩,
  ⟨"lean_usize_log2", ["a", "res"], fun ident => log2 .usize (ident "a") (ident "res")⟩,
  ⟨"lean_usize_dec_eq", ["a1", "a2"], fun ident => decEq .usize (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_dec_lt", ["a1", "a2"], fun ident => decLt .usize (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_dec_le", ["a1", "a2"], fun ident => decLe .usize (ident "a1") (ident "a2")⟩,
  ⟨"lean_usize_to_uint8", ["a"], fun ident => conversion .usize .uint8 (ident "a")⟩,
  ⟨"lean_usize_to_uint16", ["a"], fun ident => conversion .usize .uint16 (ident "a")⟩,
  ⟨"lean_usize_to_uint32", ["a"], fun ident => conversion .usize .uint32 (ident "a")⟩,
  ⟨"lean_usize_to_uint64", ["a"], fun ident => conversion .usize .uint64 (ident "a")⟩,
  ⟨"lean_int8_add", ["a1", "a2"], fun ident => add .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int8_sub", ["a1", "a2"], fun ident => sub .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int8_mul", ["a1", "a2"], fun ident => mul .uint8 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int8_neg", ["a"], fun ident => neg .uint8 (ident "a")⟩,
  ⟨"lean_int16_add", ["a1", "a2"], fun ident => add .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int16_sub", ["a1", "a2"], fun ident => sub .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int16_mul", ["a1", "a2"], fun ident => mul .uint16 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int16_neg", ["a"], fun ident => neg .uint16 (ident "a")⟩,
  ⟨"lean_int32_add", ["a1", "a2"], fun ident => add .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int32_sub", ["a1", "a2"], fun ident => sub .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int32_mul", ["a1", "a2"], fun ident => mul .uint32 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int32_neg", ["a"], fun ident => neg .uint32 (ident "a")⟩,
  ⟨"lean_int64_add", ["a1", "a2"], fun ident => add .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int64_sub", ["a1", "a2"], fun ident => sub .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int64_mul", ["a1", "a2"], fun ident => mul .uint64 (ident "a1") (ident "a2")⟩,
  ⟨"lean_int64_neg", ["a"], fun ident => neg .uint64 (ident "a")⟩,
  ⟨"lean_int8_to_int16", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type
      BoolHeaderClight.int16Type .uint16 (ident "a")⟩,
  ⟨"lean_int8_to_int32", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type
      ScalarClight.signedIntType .uint32 (ident "a")⟩,
  ⟨"lean_int8_to_int64", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type (.long .signed
      Clight.noAttr) .uint64 (ident "a")⟩,
  ⟨"lean_int16_to_int8", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type
      BoolHeaderClight.int8Type .uint8 (ident "a")⟩,
  ⟨"lean_int16_to_int32", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type
      ScalarClight.signedIntType .uint32 (ident "a")⟩,
  ⟨"lean_int16_to_int64", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type (.long .signed
      Clight.noAttr) .uint64 (ident "a")⟩,
  ⟨"lean_int32_to_int8", ["a"], fun ident =>
    SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType
      BoolHeaderClight.int8Type .uint8 (ident "a")⟩,
  ⟨"lean_int32_to_int16", ["a"], fun ident =>
    SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType
      BoolHeaderClight.int16Type .uint16 (ident "a")⟩,
  ⟨"lean_int32_to_int64", ["a"], fun ident =>
    SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType (.long
      .signed Clight.noAttr) .uint64 (ident "a")⟩,
  ⟨"lean_int64_to_int8", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
      BoolHeaderClight.int8Type .uint8 (ident "a")⟩,
  ⟨"lean_int64_to_int16", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
      BoolHeaderClight.int16Type .uint16 (ident "a")⟩,
  ⟨"lean_int64_to_int32", ["a"], fun ident =>
    SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
      ScalarClight.signedIntType .uint32 (ident "a")⟩,
  ⟨"lean_bool_to_uint8", ["a"], fun ident => BoolHeaderClight.toUInt8 (ident "a")⟩,
  ⟨"lean_bool_to_uint16", ["a"], fun ident => conversion .uint8 .uint16 (ident "a")⟩,
  ⟨"lean_bool_to_uint32", ["a"], fun ident => conversion .uint8 .uint32 (ident "a")⟩,
  ⟨"lean_bool_to_uint64", ["a"], fun ident => conversion .uint8 .uint64 (ident "a")⟩,
  ⟨"lean_bool_to_usize", ["a"], fun ident => conversion .uint8 .uint64 (ident "a")⟩,
  ⟨"lean_bool_to_int8", ["a"],
    fun ident => BoolHeaderClight.toSigned BoolHeaderClight.int8Type .uint8 (ident "a")⟩,
  ⟨"lean_bool_to_int16", ["a"],
    fun ident => BoolHeaderClight.toSigned BoolHeaderClight.int16Type .uint16 (ident "a")⟩,
  ⟨"lean_bool_to_int32", ["a"],
    fun ident => BoolHeaderClight.toSigned ScalarClight.signedIntType .uint32 (ident "a")⟩,
  ⟨"lean_bool_to_int64", ["a"],
    fun ident => BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .uint64 (ident "a")⟩,
  ⟨"lean_bool_to_isize", ["a"],
    fun ident => BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .usize (ident "a")⟩] ++
  signed_compare_definitions% ++ signed_bitwise_definitions% ++ isize_word_definitions% ++
    toNatDefinitions ++ [uint64ToNatDefinition]

/-- The C symbols of `definitions`. -/
def symbols : List String :=
  definitions.map (·.symbol)

/-- The Clight1 body of the function `symbol` of `definitions` over the naming `ident`, or `none`
when `definitions` does not list `symbol`. -/
def function? (symbol : String) (ident : String → Clight.Ident) : Option Clight.Function :=
  (definitions.find? (·.symbol == symbol)).map fun definition => definition.function ident

/-! ## The definitions in a lowering context -/

/-- The identifier of `name` in `context`; it fails with `missingIdentifier name` when `context`
has none. -/
def identifierIn (context : ToClight.Context) (name : String) : ToClight.Result Clight.Ident :=
  match context.identifier name with
  | some identifier => pure identifier
  | none => throw (.missingIdentifier name)

/-- The identifier of `name` in `context`, and `1` when `context` has none: the naming of the C
names of a header function in `context` (`headerDefinition` checks first that `context` has an
identifier for each of them). -/
def identifierOf (context : ToClight.Context) (name : String) : Clight.Ident :=
  (context.identifier name).getD .one

/-- The definition of `definition` in `context`: the identifier of its symbol with the internal
function `definition.function (identifierOf context)`. It fails when `context` has no identifier
for the symbol or for one of `definition.names`. -/
def headerDefinition (context : ToClight.Context) (definition : Definition) :
    ToClight.Result (Clight.Ident × Clight.GlobDef) := do
  let function ← identifierIn context definition.symbol
  let _ ← definition.names.mapM (identifierIn context)
  pure (function, .function (.internal (definition.function (identifierOf context))))

/-- Every definition of a successful `entries.mapM (headerDefinition context)` is the identifier
`function` of a function `definition` of `entries` with the internal function
`definition.function ident`, for some naming `ident`. -/
theorem exists_of_mem_mapM_headerDefinition {context : ToClight.Context}
    {entries : List Definition} {headers : List (Clight.Ident × Clight.GlobDef)}
    (built : entries.mapM (headerDefinition context) = .ok headers)
    {header : Clight.Ident × Clight.GlobDef} (member : header ∈ headers) :
    ∃ definition ∈ entries, ∃ function ident,
      header = (function, .function (.internal (definition.function ident))) := by
  induction entries generalizing headers with
  | nil =>
      cases built
      cases member
  | cons head tail inductionHypothesis =>
      lowering_cases built with headHeader tailHeaders
      subst built
      rcases List.mem_cons.mp member with rfl | tailMember
      · unfold headerDefinition at hheadHeader
        obtain ⟨_, -, built⟩ := LeanCodegen.Tactic.LoweringCases.bind_ok.mp hheadHeader
        obtain ⟨_, -, built⟩ := LeanCodegen.Tactic.LoweringCases.bind_ok.mp built
        cases built
        exact ⟨head, List.mem_cons_self, _, _, rfl⟩
      · obtain ⟨definition, definitionMember, rest⟩ := inductionHypothesis htailHeaders tailMember
        exact ⟨definition, List.mem_cons_of_mem _ definitionMember, rest⟩

end LeanCodegen.EmitC.UIntHeaderClight
