/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatCast
public import CertiLean.Simulation.Rows.Bool
public import CertiLean.Simulation.Rows.SignedWord
public import CertiLean.Simulation.Rows.UInt16
public import CertiLean.Simulation.Rows.UInt32
public import CertiLean.Simulation.Rows.UInt64
public import CertiLean.Simulation.Rows.USize
public import CertiLean.Source.Header

/-!
# The table bodies of the header rows

Each header row of the source model (`Source.rowTable`) is paired here with the Clight1
definition of its `lean.h` function (`UIntHeaderClight`) and the header theorem of that function
(`Tactic.Header.*`, a `Runtime.Header.Inline.Computes` statement):

* `scalarValue kind w`: the Clight value of a machine word (an `int` for `uint8_t`, `uint16_t` and
  `uint32_t`, a `long` for `uint64_t` and `size_t`). `rowValue kind w`, `rowValues kinds words`: the
  same for a word of a row kind, which can also be a `double` or a `float` with the bits `w`.
* `RowComputes row function`: for every program, runtime and injective naming of the C names by
  Clight identifiers, the words on which `row.eval` has a result make `function` compute the value
  of that result.
* `RowBody`: a row, a function and its `RowComputes` proof; the tactic `row_computes` proves
  `RowComputes` of a row from the header theorem of its function. `computes_of_toUSize` and
  `computes_of_toUSize₂`: on 64-bit targets, a body computes from the `size_t` words `a` what it
  computes from the `USize` values `UInt64.toUSize a` (the rows of `USize` and `UInt64.toUSize`
  evaluate to `none` unless `System.Platform.numBits = 64`, a family of rows for 64-bit targets
  only).
* `rowBodies`: the 268 table bodies (those of the signed comparisons, bitwise operations,
  shifts, `abs`, `div` and `mod` and of `ISize` as the 64-bit word generated,
  `signed_compare_row_bodies%`, `signed_bitwise_row_bodies%` and `isize_word_row_bodies%`, and
  those of the functions on floats, `float_row_bodies%`), with
  `rowBodies_rows`: their rows are `Source.rowTable`
  (by `rfl`), and `rowBodyOf? name`, the body of an extern, with `rowBodyOf?_row`: its row is
  `Source.rowOf? name`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Header

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline

/-- The Clight value of the word `w` of kind `kind`: an `int` for `uint8_t`, `uint16_t` and
`uint32_t` (zero-extended), a `long` for `uint64_t` and `size_t`. -/
def scalarValue : (kind : Source.ScalarKind) → kind.Word → Value
  | .uint8, w => .int w.toUInt32
  | .uint16, w => .int w.toUInt32
  | .uint32, w => .int w
  | .uint64, w => .long w
  | .usize, w => .long w

/-- The Clight value of the word `w` of the row kind `kind`: the value of a machine word
(`scalarValue`), or the `double` or `float` of the bits `w`. -/
def rowValue : (kind : Source.RowKind) → kind.Word → Value
  | .word kind, w => scalarValue kind w
  | .float, w => .float w
  | .float32, w => .single w

/-- The Clight values of the words `words` of the kinds `kinds` (`rowValue`), in order. -/
def rowValues : (kinds : List Source.RowKind) → Source.RowKind.Words kinds → List Value
  | [], _ => []
  | kind :: kinds, words => rowValue kind words.1 :: rowValues kinds words.2

/-- `RowComputes row function`: for every program, runtime and injective naming `ident` of the C
names of the parameters and temporaries by Clight identifiers, the words `words` on which
`row.eval` has the result `result` make `function ident` compute (`Computes`) the Clight value of
`result` from the Clight values of `words` (`rowValues`, `rowValue`). -/
def RowComputes (row : Source.Row) (function : (String → Clight.Ident) → Clight.Function) :
    Prop :=
  ∀ (program : CheckedProgram) (runtime : Runtime.Interface) (ident : String → Clight.Ident),
    Function.Injective ident →
    ∀ (words : Source.RowKind.Words row.arguments) (result : row.result.Word),
      row.eval words = some result →
        Computes program runtime (function ident)
          (rowValues row.arguments words) (rowValue row.result result)

/-- A table body: a header row, the Clight function of its `lean.h` function over a naming `ident`
of its C names (`UIntHeaderClight.Definition`), and its `RowComputes` proof. -/
structure RowBody where
  row : Source.Row
  function : (String → Clight.Ident) → Clight.Function
  computes : RowComputes row function

/-- On 64-bit targets (`System.Platform.numBits = 64`), a body that computes `value` from the
`UInt64` of `UInt64.toUSize a` computes it from the `size_t` word `a`
(`Tactic.Header.UInt64.toUSize_toUInt64`). -/
theorem computes_of_toUSize (numBits : System.Platform.numBits = 64) {program : CheckedProgram}
    {runtime : Runtime.Interface} {function : Clight.Function} {a : UInt64} {value : Value}
    (computes : Computes program runtime function [.long (UInt64.toUSize a).toUInt64] value) :
    Computes program runtime function [.long a] value := by
  rwa [Tactic.Header.UInt64.toUSize_toUInt64 numBits a] at computes

/-- On 64-bit targets (`System.Platform.numBits = 64`), a body that computes `value` from the
`UInt64`s of `UInt64.toUSize a` and `UInt64.toUSize b` computes it from the `size_t` words `a` and
`b` (`Tactic.Header.UInt64.toUSize_toUInt64`). -/
theorem computes_of_toUSize₂ (numBits : System.Platform.numBits = 64) {program : CheckedProgram}
    {runtime : Runtime.Interface} {function : Clight.Function} {a b : UInt64} {value : Value}
    (computes : Computes program runtime function
      [.long (UInt64.toUSize a).toUInt64, .long (UInt64.toUSize b).toUInt64] value) :
    Computes program runtime function [.long a, .long b] value := by
  rwa [Tactic.Header.UInt64.toUSize_toUInt64 numBits a,
    Tactic.Header.UInt64.toUSize_toUInt64 numBits b] at computes

/-- `row_computes header` proves `RowComputes row function` from the header theorem `header` of the
`lean.h` function of the row: for a row of two words whose kernel function returns `some` of its
result, `header` applied to the distinct identifiers of the two parameters (`injective.ne`; the
identifier of the temporary, for a division or a remainder; the distinct identifiers of the
temporaries `lhs` and `rhs`, for a signed comparison, bitwise operation or division; and those of
`lhs` and `rhs` from the temporary of the compiler, for `div` and `mod` at `Int64` and `ISize`) and
the two words; for a row of one word, `header` applied to the word (for `log2`, to the distinct
identifiers of the parameter `a` and the variable `res`, `injective.ne`, and the word); for a row
of one `Bool` word
(`Source.boolOf?`), `header` applied to the Boolean. The words of a signed row are the signed
integers of their bits (`Int8.ofUInt8` ... `Int64.ofUInt64`). A row of `USize` or `UInt64.toUSize`
returns its result when `System.Platform.numBits = 64` (`numBits`) and `none` otherwise: `header`
takes `numBits` when it assumes it, and the `USize` words `UInt64.toUSize a` (`computes_of_toUSize`,
`computes_of_toUSize₂`); the words of a comparison or a bitwise operation of `ISize` are
`ISize.ofUSize (UInt64.toUSize a)`. -/
macro "row_computes " header:term : tactic =>
  `(tactic| (
    intro _ _ ident injective words result evaluated
    first
      | (obtain ⟨a, b, ⟨⟩⟩ := words
         have value := Option.some.inj evaluated
         subst value
         first
           | exact $header (injective.ne (by decide)) a b
           | exact $header (injective.ne (by decide)) _ a b
           | exact $header (injective.ne (by decide)) (Int8.ofUInt8 a) (Int8.ofUInt8 b)
           | exact $header (injective.ne (by decide)) (Int16.ofUInt16 a) (Int16.ofUInt16 b)
           | exact $header (injective.ne (by decide)) (Int32.ofUInt32 a) (Int32.ofUInt32 b)
           | exact $header (injective.ne (by decide)) (Int64.ofUInt64 a) (Int64.ofUInt64 b)
           | exact $header (injective.ne (by decide)) (injective.ne (by decide))
               (Int8.ofUInt8 a) (Int8.ofUInt8 b)
           | exact $header (injective.ne (by decide)) (injective.ne (by decide))
               (Int16.ofUInt16 a) (Int16.ofUInt16 b)
           | exact $header (injective.ne (by decide)) (injective.ne (by decide))
               (Int32.ofUInt32 a) (Int32.ofUInt32 b)
           | exact $header (injective.ne (by decide)) (injective.ne (by decide))
               (Int64.ofUInt64 a) (Int64.ofUInt64 b)
           | exact $header (injective.ne (by decide)) (injective.ne (by decide))
               (injective.ne (by decide)) (injective.ne (by decide))
               (Int64.ofUInt64 a) (Int64.ofUInt64 b))
      | (obtain ⟨a, ⟨⟩⟩ := words
         have value := Option.some.inj evaluated
         subst value
         first
           | exact $header a
           | exact $header (Int8.ofUInt8 a)
           | exact $header (Int16.ofUInt16 a)
           | exact $header (Int32.ofUInt32 a)
           | exact $header (Int64.ofUInt64 a)
           | exact $header (injective.ne (by decide)) a)
      | (obtain ⟨w, ⟨⟩⟩ := words
         obtain ⟨b, decoded, value⟩ := Source.boolOf?_map evaluated
         have word : w = b.toUInt8 := decoded
         subst value word
         exact $header b)
      | (obtain ⟨a, b, ⟨⟩⟩ := words
         have platform : (if System.Platform.numBits = 64 then some _ else none) = some result :=
           evaluated
         split at platform
         next numBits =>
           have value := Option.some.inj platform
           subst value
           first
             | exact computes_of_toUSize₂ numBits
                 ($header numBits (injective.ne (by decide)) (UInt64.toUSize a) (UInt64.toUSize b))
             | exact computes_of_toUSize₂ numBits
                 ($header (injective.ne (by decide)) _ (UInt64.toUSize a) (UInt64.toUSize b))
             | exact computes_of_toUSize₂ numBits
                 ($header (injective.ne (by decide)) (UInt64.toUSize a) (UInt64.toUSize b))
             | exact computes_of_toUSize₂ numBits
                 ($header numBits (injective.ne (by decide)) (injective.ne (by decide))
                   (ISize.ofUSize (UInt64.toUSize a)) (ISize.ofUSize (UInt64.toUSize b)))
             | exact computes_of_toUSize₂ numBits
                 ($header numBits (injective.ne (by decide))
                   (ISize.ofUSize (UInt64.toUSize a)) (ISize.ofUSize (UInt64.toUSize b)))
             | exact computes_of_toUSize₂ numBits
                 ($header numBits (injective.ne (by decide)) (injective.ne (by decide))
                   (injective.ne (by decide)) (injective.ne (by decide))
                   (ISize.ofUSize (UInt64.toUSize a)) (ISize.ofUSize (UInt64.toUSize b)))
         next => cases platform)
      | (obtain ⟨a, ⟨⟩⟩ := words
         have platform : (if System.Platform.numBits = 64 then some _ else none) = some result :=
           evaluated
         split at platform
         next numBits =>
           have value := Option.some.inj platform
           subst value
           first
             | exact $header numBits a
             | exact computes_of_toUSize numBits ($header numBits (UInt64.toUSize a))
             | exact computes_of_toUSize numBits
                 ($header numBits (injective.ne (by decide)) (UInt64.toUSize a))
             | exact computes_of_toUSize numBits ($header (UInt64.toUSize a))
             | exact computes_of_toUSize numBits
                 ($header numBits (ISize.ofUSize (UInt64.toUSize a)))
             | exact $header numBits (Int8.ofUInt8 a)
             | exact $header numBits (Int16.ofUInt16 a)
             | exact $header numBits (Int32.ofUInt32 a)
             | exact $header numBits (Int64.ofUInt64 a)
         next => cases platform)))

/-- `signed_compare_row_bodies%` is the list of the table bodies of the comparisons of the signed
types, in the order of `signed_compare_rows%`: each row with the body `signedCompareBody` over a
naming `ident` and the `RowComputes` proof from its header theorem (`row_computes`). -/
syntax "signed_compare_row_bodies%" : term

macro_rules
  | `(signed_compare_row_bodies%) => do
    let ident := mkIdent `ident
    let name (c : String) : MacroM Term := `($ident $(quote c))
    let entries ← Tactic.Header.Generate.signedComparisons.toArray.mapM fun (s, op, relation) => do
      let header := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple s.type ++
        .mkSimple ("computes_" ++ op.name))
      let row := mkCIdent
        (`CertiLean.Source.Rows ++ Tactic.Header.Generate.signedCompareRowName s op)
      let body ← Tactic.Header.Generate.signedCompareBody s relation (← name "a1") (← name "a2")
        (← name "lhs") (← name "rhs")
      `(RowBody.mk $row (fun $ident => $body) (by row_computes $header))
    `([$entries,*])

/-- `signed_bitwise_row_bodies%` is the list of the table bodies of the bitwise operations and the
shifts of the signed types, in the order of `signed_bitwise_rows%`: each row with the body
`signedBitwiseBody` over a naming `ident` of the names `signedRowNames` and the `RowComputes`
proof from its header theorem (`row_computes`). -/
syntax "signed_bitwise_row_bodies%" : term

macro_rules
  | `(signed_bitwise_row_bodies%) => do
    let ident := mkIdent `ident
    let entries ← Tactic.Header.Generate.signedBitwiseRows.toArray.mapM fun (s, op) => do
      let header := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple s.type ++
        .mkSimple ("computes_" ++ op.name))
      let row := mkCIdent
        (`CertiLean.Source.Rows ++ Tactic.Header.Generate.signedCompareRowName s op)
      let body ← Tactic.Header.Generate.signedBitwiseBody s op
        (← (Tactic.Header.Generate.signedRowNames s op).toArray.mapM fun c =>
          `($ident $(quote c)))
      `(RowBody.mk $row (fun $ident => $body) (by row_computes $header))
    `([$entries,*])

/-- `isize_word_row_bodies%` is the list of the table bodies of the rows of `ISize` as the 64-bit
word, in the order of `isize_word_rows%`: each row of `Tactic.Header.Generate.wordRows` with the
body `WordRow.body` over a naming `ident` of the names `WordRow.names` and the `RowComputes` proof
from its header theorem (`row_computes`). -/
syntax "isize_word_row_bodies%" : term

macro_rules
  | `(isize_word_row_bodies%) => do
    let ident := mkIdent `ident
    let entries ← Tactic.Header.Generate.wordRows.toArray.mapM fun row => do
      let header := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple row.source.type ++
        .mkSimple ("computes_" ++ row.name))
      let body ← row.body (← row.names.toArray.mapM fun c => `($ident $(quote c)))
      `(RowBody.mk $(mkCIdent (`CertiLean.Source.Rows ++ row.rowName)) (fun $ident => $body)
          (by row_computes $header))
    `([$entries,*])

/-- `float_row_bodies%` is the list of the table bodies of the functions on `double` and `float`, in
the order of `float_rows%`: each row of `Tactic.Header.Generate.floatRows` with the body
`FloatRow.body` over a naming `ident` of the names `FloatRow.names` and the `RowComputes` proof
from its header theorem `FloatRow.header`, which holds for every bit pattern (`row_computes`). -/
syntax "float_row_bodies%" : term

macro_rules
  | `(float_row_bodies%) => do
    let ident := mkIdent `ident
    let entries ← Tactic.Header.Generate.floatRows.toArray.mapM fun row => do
      let body ← row.body (← row.names.toArray.mapM fun c => `($ident $(quote c)))
      `(RowBody.mk $(mkCIdent (`CertiLean.Source.Rows ++ row.rowName)) (fun $ident => $body)
          (by row_computes $(mkCIdent row.header)))
    `([$entries,*])

/-- The table bodies: each header row of `Source.rowTable`, in the order of the table, with the
Clight function of its `lean.h` function and the `RowComputes` proof from the header theorem of
that function (`row_computes`). -/
def rowBodies : List RowBody :=
  [⟨Source.Rows.uint8Add, fun ident => UIntHeaderClight.add .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_add⟩,
    ⟨Source.Rows.uint8Sub, fun ident => UIntHeaderClight.sub .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_sub⟩,
    ⟨Source.Rows.uint8Mul, fun ident => UIntHeaderClight.mul .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_mul⟩,
    ⟨Source.Rows.uint8Div,
      fun ident =>
        UIntHeaderClight.div .uint8 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt8.computes_div⟩,
    ⟨Source.Rows.uint8Mod,
      fun ident =>
        UIntHeaderClight.mod .uint8 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt8.computes_mod⟩,
    ⟨Source.Rows.uint8Land, fun ident => UIntHeaderClight.land .uint8 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt8.computes_land⟩,
    ⟨Source.Rows.uint8Lor, fun ident => UIntHeaderClight.lor .uint8 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt8.computes_lor⟩,
    ⟨Source.Rows.uint8Xor, fun ident => UIntHeaderClight.xor .uint8 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt8.computes_xor⟩,
    ⟨Source.Rows.uint8ShiftLeft,
      fun ident => UIntHeaderClight.shiftLeft .uint8 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt8.computes_shiftLeft⟩,
    ⟨Source.Rows.uint8ShiftRight,
      fun ident => UIntHeaderClight.shiftRight .uint8 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt8.computes_shiftRight⟩,
    ⟨Source.Rows.uint8Complement, fun ident => UIntHeaderClight.complement .uint8 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_complement⟩,
    ⟨Source.Rows.uint8Neg, fun ident => UIntHeaderClight.neg .uint8 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_neg⟩,
    ⟨Source.Rows.uint8Log2,
      fun ident => UIntHeaderClight.log2 .uint8 (ident "a") (ident "res"),
      by row_computes Tactic.Header.UInt8.computes_log2⟩,
    ⟨Source.Rows.uint8DecEq, fun ident => UIntHeaderClight.decEq .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_decEq⟩,
    ⟨Source.Rows.uint8DecLt, fun ident => UIntHeaderClight.decLt .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_decLt⟩,
    ⟨Source.Rows.uint8DecLe, fun ident => UIntHeaderClight.decLe .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt8.computes_decLe⟩,
    ⟨Source.Rows.uint8ToUInt16, fun ident => UIntHeaderClight.conversion .uint8 .uint16 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_toUInt16⟩,
    ⟨Source.Rows.uint8ToUInt32, fun ident => UIntHeaderClight.conversion .uint8 .uint32 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_toUInt32⟩,
    ⟨Source.Rows.uint8ToUInt64, fun ident => UIntHeaderClight.conversion .uint8 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_toUInt64⟩,
    ⟨Source.Rows.uint8ToUSize, fun ident => UIntHeaderClight.conversion .uint8 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt8.computes_toUSize⟩,
    ⟨Source.Rows.uint16Add, fun ident => UIntHeaderClight.add .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_add⟩,
    ⟨Source.Rows.uint16Sub, fun ident => UIntHeaderClight.sub .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_sub⟩,
    ⟨Source.Rows.uint16Mul, fun ident => UIntHeaderClight.mul .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_mul⟩,
    ⟨Source.Rows.uint16Div,
      fun ident =>
        UIntHeaderClight.div .uint16 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt16.computes_div⟩,
    ⟨Source.Rows.uint16Mod,
      fun ident =>
        UIntHeaderClight.mod .uint16 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt16.computes_mod⟩,
    ⟨Source.Rows.uint16Land, fun ident => UIntHeaderClight.land .uint16 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt16.computes_land⟩,
    ⟨Source.Rows.uint16Lor, fun ident => UIntHeaderClight.lor .uint16 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt16.computes_lor⟩,
    ⟨Source.Rows.uint16Xor, fun ident => UIntHeaderClight.xor .uint16 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt16.computes_xor⟩,
    ⟨Source.Rows.uint16ShiftLeft,
      fun ident => UIntHeaderClight.shiftLeft .uint16 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt16.computes_shiftLeft⟩,
    ⟨Source.Rows.uint16ShiftRight,
      fun ident => UIntHeaderClight.shiftRight .uint16 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt16.computes_shiftRight⟩,
    ⟨Source.Rows.uint16Complement, fun ident => UIntHeaderClight.complement .uint16 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_complement⟩,
    ⟨Source.Rows.uint16Neg, fun ident => UIntHeaderClight.neg .uint16 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_neg⟩,
    ⟨Source.Rows.uint16Log2,
      fun ident => UIntHeaderClight.log2 .uint16 (ident "a") (ident "res"),
      by row_computes Tactic.Header.UInt16.computes_log2⟩,
    ⟨Source.Rows.uint16DecEq, fun ident => UIntHeaderClight.decEq .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_decEq⟩,
    ⟨Source.Rows.uint16DecLt, fun ident => UIntHeaderClight.decLt .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_decLt⟩,
    ⟨Source.Rows.uint16DecLe, fun ident => UIntHeaderClight.decLe .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt16.computes_decLe⟩,
    ⟨Source.Rows.uint16ToUInt8, fun ident => UIntHeaderClight.conversion .uint16 .uint8 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_toUInt8⟩,
    ⟨Source.Rows.uint16ToUInt32,
      fun ident => UIntHeaderClight.conversion .uint16 .uint32 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_toUInt32⟩,
    ⟨Source.Rows.uint16ToUInt64,
      fun ident => UIntHeaderClight.conversion .uint16 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_toUInt64⟩,
    ⟨Source.Rows.uint16ToUSize,
      fun ident => UIntHeaderClight.conversion .uint16 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt16.computes_toUSize⟩,
    ⟨Source.Rows.uint32Add, fun ident => UIntHeaderClight.add .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_add⟩,
    ⟨Source.Rows.uint32Sub, fun ident => UIntHeaderClight.sub .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_sub⟩,
    ⟨Source.Rows.uint32Mul, fun ident => UIntHeaderClight.mul .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_mul⟩,
    ⟨Source.Rows.uint32Div,
      fun ident =>
        UIntHeaderClight.div .uint32 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt32.computes_div⟩,
    ⟨Source.Rows.uint32Mod,
      fun ident =>
        UIntHeaderClight.mod .uint32 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt32.computes_mod⟩,
    ⟨Source.Rows.uint32Land, fun ident => UIntHeaderClight.land .uint32 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt32.computes_land⟩,
    ⟨Source.Rows.uint32Lor, fun ident => UIntHeaderClight.lor .uint32 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt32.computes_lor⟩,
    ⟨Source.Rows.uint32Xor, fun ident => UIntHeaderClight.xor .uint32 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt32.computes_xor⟩,
    ⟨Source.Rows.uint32ShiftLeft,
      fun ident => UIntHeaderClight.shiftLeft .uint32 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt32.computes_shiftLeft⟩,
    ⟨Source.Rows.uint32ShiftRight,
      fun ident => UIntHeaderClight.shiftRight .uint32 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt32.computes_shiftRight⟩,
    ⟨Source.Rows.uint32Complement, fun ident => UIntHeaderClight.complement .uint32 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_complement⟩,
    ⟨Source.Rows.uint32Neg, fun ident => UIntHeaderClight.neg .uint32 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_neg⟩,
    ⟨Source.Rows.uint32Log2,
      fun ident => UIntHeaderClight.log2 .uint32 (ident "a") (ident "res"),
      by row_computes Tactic.Header.UInt32.computes_log2⟩,
    ⟨Source.Rows.uint32DecEq, fun ident => UIntHeaderClight.decEq .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_decEq⟩,
    ⟨Source.Rows.uint32DecLt, fun ident => UIntHeaderClight.decLt .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_decLt⟩,
    ⟨Source.Rows.uint32DecLe, fun ident => UIntHeaderClight.decLe .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt32.computes_decLe⟩,
    ⟨Source.Rows.uint32ToUInt8, fun ident => UIntHeaderClight.conversion .uint32 .uint8 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_toUInt8⟩,
    ⟨Source.Rows.uint32ToUInt16,
      fun ident => UIntHeaderClight.conversion .uint32 .uint16 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_toUInt16⟩,
    ⟨Source.Rows.uint32ToUInt64,
      fun ident => UIntHeaderClight.conversion .uint32 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_toUInt64⟩,
    ⟨Source.Rows.uint32ToUSize,
      fun ident => UIntHeaderClight.conversion .uint32 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt32.computes_toUSize⟩,
    ⟨Source.Rows.uint64Add, fun ident => UIntHeaderClight.add .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_add⟩,
    ⟨Source.Rows.uint64Sub, fun ident => UIntHeaderClight.sub .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_sub⟩,
    ⟨Source.Rows.uint64Mul, fun ident => UIntHeaderClight.mul .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_mul⟩,
    ⟨Source.Rows.uint64Div,
      fun ident =>
        UIntHeaderClight.div .uint64 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt64.computes_div⟩,
    ⟨Source.Rows.uint64Mod,
      fun ident =>
        UIntHeaderClight.mod .uint64 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.UInt64.computes_mod⟩,
    ⟨Source.Rows.uint64Land, fun ident => UIntHeaderClight.land .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt64.computes_land⟩,
    ⟨Source.Rows.uint64Lor, fun ident => UIntHeaderClight.lor .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt64.computes_lor⟩,
    ⟨Source.Rows.uint64Xor, fun ident => UIntHeaderClight.xor .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt64.computes_xor⟩,
    ⟨Source.Rows.uint64ShiftLeft,
      fun ident => UIntHeaderClight.shiftLeft .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt64.computes_shiftLeft⟩,
    ⟨Source.Rows.uint64ShiftRight,
      fun ident => UIntHeaderClight.shiftRight .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.UInt64.computes_shiftRight⟩,
    ⟨Source.Rows.uint64Complement, fun ident => UIntHeaderClight.complement .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_complement⟩,
    ⟨Source.Rows.uint64Neg, fun ident => UIntHeaderClight.neg .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_neg⟩,
    ⟨Source.Rows.uint64Log2,
      fun ident => UIntHeaderClight.log2 .uint64 (ident "a") (ident "res"),
      by row_computes Tactic.Header.UInt64.computes_log2⟩,
    ⟨Source.Rows.uint64DecEq, fun ident => UIntHeaderClight.decEq .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_decEq⟩,
    ⟨Source.Rows.uint64DecLt, fun ident => UIntHeaderClight.decLt .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_decLt⟩,
    ⟨Source.Rows.uint64DecLe, fun ident => UIntHeaderClight.decLe .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.UInt64.computes_decLe⟩,
    ⟨Source.Rows.uint64ToUInt8, fun ident => UIntHeaderClight.conversion .uint64 .uint8 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_toUInt8⟩,
    ⟨Source.Rows.uint64ToUInt16,
      fun ident => UIntHeaderClight.conversion .uint64 .uint16 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_toUInt16⟩,
    ⟨Source.Rows.uint64ToUInt32,
      fun ident => UIntHeaderClight.conversion .uint64 .uint32 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_toUInt32⟩,
    ⟨Source.Rows.uint64ToUSize,
      fun ident => UIntHeaderClight.conversion .uint64 .uint64 (ident "a"),
      by row_computes Tactic.Header.UInt64.computes_toUSize⟩,
    ⟨Source.Rows.usizeAdd, fun ident => UIntHeaderClight.add .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_add⟩,
    ⟨Source.Rows.usizeSub, fun ident => UIntHeaderClight.sub .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_sub⟩,
    ⟨Source.Rows.usizeMul, fun ident => UIntHeaderClight.sizeMul (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_mul⟩,
    ⟨Source.Rows.usizeDiv,
      fun ident =>
        UIntHeaderClight.div .uint64 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.USize.computes_div⟩,
    ⟨Source.Rows.usizeMod,
      fun ident =>
        UIntHeaderClight.mod .uint64 (ident "a1") (ident "a2")
          (ident UIntHeaderClight.temporaryName),
      by row_computes Tactic.Header.USize.computes_mod⟩,
    ⟨Source.Rows.usizeLand, fun ident => UIntHeaderClight.land .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.USize.computes_land⟩,
    ⟨Source.Rows.usizeLor, fun ident => UIntHeaderClight.lor .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.USize.computes_lor⟩,
    ⟨Source.Rows.usizeXor, fun ident => UIntHeaderClight.xor .uint64 (ident "a") (ident "b"),
      by row_computes Tactic.Header.USize.computes_xor⟩,
    ⟨Source.Rows.usizeShiftLeft,
      fun ident => UIntHeaderClight.sizeShiftLeft (ident "a") (ident "b"),
      by row_computes Tactic.Header.USize.computes_shiftLeft⟩,
    ⟨Source.Rows.usizeShiftRight,
      fun ident => UIntHeaderClight.sizeShiftRight (ident "a") (ident "b"),
      by row_computes Tactic.Header.USize.computes_shiftRight⟩,
    ⟨Source.Rows.usizeComplement, fun ident => UIntHeaderClight.complement .uint64 (ident "a"),
      by row_computes Tactic.Header.USize.computes_complement⟩,
    ⟨Source.Rows.usizeNeg, fun ident => UIntHeaderClight.neg .uint64 (ident "a"),
      by row_computes Tactic.Header.USize.computes_neg⟩,
    ⟨Source.Rows.usizeLog2,
      fun ident => UIntHeaderClight.log2 .uint64 (ident "a") (ident "res"),
      by row_computes Tactic.Header.USize.computes_log2⟩,
    ⟨Source.Rows.usizeDecEq, fun ident => UIntHeaderClight.decEq .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_decEq⟩,
    ⟨Source.Rows.usizeDecLt, fun ident => UIntHeaderClight.decLt .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_decLt⟩,
    ⟨Source.Rows.usizeDecLe, fun ident => UIntHeaderClight.decLe .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.USize.computes_decLe⟩,
    ⟨Source.Rows.usizeToUInt8,
      fun ident => UIntHeaderClight.conversion .uint64 .uint8 (ident "a"),
      by row_computes Tactic.Header.USize.computes_toUInt8⟩,
    ⟨Source.Rows.usizeToUInt16,
      fun ident => UIntHeaderClight.conversion .uint64 .uint16 (ident "a"),
      by row_computes Tactic.Header.USize.computes_toUInt16⟩,
    ⟨Source.Rows.usizeToUInt32,
      fun ident => UIntHeaderClight.conversion .uint64 .uint32 (ident "a"),
      by row_computes Tactic.Header.USize.computes_toUInt32⟩,
    ⟨Source.Rows.usizeToUInt64,
      fun ident => UIntHeaderClight.conversion .uint64 .uint64 (ident "a"),
      by row_computes Tactic.Header.USize.computes_toUInt64⟩,
    ⟨Source.Rows.int8Add, fun ident => UIntHeaderClight.add .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int8.computes_add⟩,
    ⟨Source.Rows.int8Sub, fun ident => UIntHeaderClight.sub .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int8.computes_sub⟩,
    ⟨Source.Rows.int8Mul, fun ident => UIntHeaderClight.mul .uint8 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int8.computes_mul⟩,
    ⟨Source.Rows.int8Neg, fun ident => UIntHeaderClight.neg .uint8 (ident "a"),
      by row_computes Tactic.Header.Int8.computes_neg⟩,
    ⟨Source.Rows.int16Add, fun ident => UIntHeaderClight.add .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int16.computes_add⟩,
    ⟨Source.Rows.int16Sub, fun ident => UIntHeaderClight.sub .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int16.computes_sub⟩,
    ⟨Source.Rows.int16Mul, fun ident => UIntHeaderClight.mul .uint16 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int16.computes_mul⟩,
    ⟨Source.Rows.int16Neg, fun ident => UIntHeaderClight.neg .uint16 (ident "a"),
      by row_computes Tactic.Header.Int16.computes_neg⟩,
    ⟨Source.Rows.int32Add, fun ident => UIntHeaderClight.add .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int32.computes_add⟩,
    ⟨Source.Rows.int32Sub, fun ident => UIntHeaderClight.sub .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int32.computes_sub⟩,
    ⟨Source.Rows.int32Mul, fun ident => UIntHeaderClight.mul .uint32 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int32.computes_mul⟩,
    ⟨Source.Rows.int32Neg, fun ident => UIntHeaderClight.neg .uint32 (ident "a"),
      by row_computes Tactic.Header.Int32.computes_neg⟩,
    ⟨Source.Rows.int64Add, fun ident => UIntHeaderClight.add .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int64.computes_add⟩,
    ⟨Source.Rows.int64Sub, fun ident => UIntHeaderClight.sub .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int64.computes_sub⟩,
    ⟨Source.Rows.int64Mul, fun ident => UIntHeaderClight.mul .uint64 (ident "a1") (ident "a2"),
      by row_computes Tactic.Header.Int64.computes_mul⟩,
    ⟨Source.Rows.int64Neg, fun ident => UIntHeaderClight.neg .uint64 (ident "a"),
      by row_computes Tactic.Header.Int64.computes_neg⟩,
    ⟨Source.Rows.int8ToInt16,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type
          BoolHeaderClight.int16Type .uint16 (ident "a"),
      by row_computes Tactic.Header.Int8.computes_toInt16⟩,
    ⟨Source.Rows.int8ToInt32,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type
          ScalarClight.signedIntType .uint32 (ident "a"),
      by row_computes Tactic.Header.Int8.computes_toInt32⟩,
    ⟨Source.Rows.int8ToInt64,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint8Type BoolHeaderClight.int8Type (.long
          .signed Clight.noAttr) .uint64 (ident "a"),
      by row_computes Tactic.Header.Int8.computes_toInt64⟩,
    ⟨Source.Rows.int16ToInt8,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type
          BoolHeaderClight.int8Type .uint8 (ident "a"),
      by row_computes Tactic.Header.Int16.computes_toInt8⟩,
    ⟨Source.Rows.int16ToInt32,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type
          ScalarClight.signedIntType .uint32 (ident "a"),
      by row_computes Tactic.Header.Int16.computes_toInt32⟩,
    ⟨Source.Rows.int16ToInt64,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint16Type BoolHeaderClight.int16Type (.long
          .signed Clight.noAttr) .uint64 (ident "a"),
      by row_computes Tactic.Header.Int16.computes_toInt64⟩,
    ⟨Source.Rows.int32ToInt8,
      fun ident =>
        SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType
          BoolHeaderClight.int8Type .uint8 (ident "a"),
      by row_computes Tactic.Header.Int32.computes_toInt8⟩,
    ⟨Source.Rows.int32ToInt16,
      fun ident =>
        SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType
          BoolHeaderClight.int16Type .uint16 (ident "a"),
      by row_computes Tactic.Header.Int32.computes_toInt16⟩,
    ⟨Source.Rows.int32ToInt64,
      fun ident =>
        SignedHeaderClight.conversion UIntHeaderClight.uint32Type ScalarClight.signedIntType (.long
          .signed Clight.noAttr) .uint64 (ident "a"),
      by row_computes Tactic.Header.Int32.computes_toInt64⟩,
    ⟨Source.Rows.int64ToInt8,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
          BoolHeaderClight.int8Type .uint8 (ident "a"),
      by row_computes Tactic.Header.Int64.computes_toInt8⟩,
    ⟨Source.Rows.int64ToInt16,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
          BoolHeaderClight.int16Type .uint16 (ident "a"),
      by row_computes Tactic.Header.Int64.computes_toInt16⟩,
    ⟨Source.Rows.int64ToInt32,
      fun ident =>
        SignedHeaderClight.conversion ScalarClight.uint64Type (.long .signed Clight.noAttr)
          ScalarClight.signedIntType .uint32 (ident "a"),
      by row_computes Tactic.Header.Int64.computes_toInt32⟩,
    ⟨Source.Rows.boolToUInt16, fun ident => UIntHeaderClight.conversion .uint8 .uint16 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toUInt16⟩,
    ⟨Source.Rows.boolToUInt32, fun ident => UIntHeaderClight.conversion .uint8 .uint32 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toUInt32⟩,
    ⟨Source.Rows.boolToUInt64, fun ident => UIntHeaderClight.conversion .uint8 .uint64 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toUInt64⟩,
    ⟨Source.Rows.boolToUSize, fun ident => UIntHeaderClight.conversion .uint8 .uint64 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toUSize⟩,
    ⟨Source.Rows.boolToUInt8, fun ident => BoolHeaderClight.toUInt8 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toUInt8⟩,
    ⟨Source.Rows.boolToInt8,
      fun ident => BoolHeaderClight.toSigned BoolHeaderClight.int8Type .uint8 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toInt8⟩,
    ⟨Source.Rows.boolToInt16,
      fun ident => BoolHeaderClight.toSigned BoolHeaderClight.int16Type .uint16 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toInt16⟩,
    ⟨Source.Rows.boolToInt32,
      fun ident => BoolHeaderClight.toSigned ScalarClight.signedIntType .uint32 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toInt32⟩,
    ⟨Source.Rows.boolToInt64,
      fun ident => BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .uint64 (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toInt64⟩,
    ⟨Source.Rows.boolToISize,
      fun ident => BoolHeaderClight.toSigned (.long .signed Clight.noAttr) .usize (ident "a"),
      by row_computes Tactic.Header.Bool.computes_toISize⟩] ++ signed_compare_row_bodies% ++
    signed_bitwise_row_bodies% ++ isize_word_row_bodies% ++ float_row_bodies%

-- The `rfl` unfolds one `List.map` step per row, past the default recursion depth at 143 rows
-- (268 now).
set_option maxRecDepth 4096 in
/-- The rows of the table bodies are the header rows of the source model. -/
theorem rowBodies_rows : rowBodies.map RowBody.row = Source.rowTable := rfl

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The table body of the extern `name`: the first of `rowBodies` whose row is named `name`. The
names are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def rowBodyOf? (name : Name) : Option RowBody :=
  rowBodies.find? (·.row.name == name)

end ByteComparisons

/-- The rows of the table bodies of a name are its header rows (`Source.rowOf?`). -/
theorem rowBodyOf?_row (name : Name) :
    (rowBodyOf? name).map RowBody.row = Source.rowOf? name := by
  rw [rowBodyOf?, Source.rowOf?, EmitC.Utf8.Name.bytesBEq_eq, ← rowBodies_rows, List.find?_map]
  rfl

/-- A name with a table body has the row of the body as its header row. -/
theorem rowOf?_of_rowBodyOf? {name : Name} {body : RowBody} (found : rowBodyOf? name = some body) :
    Source.rowOf? name = some body.row := by
  rw [← rowBodyOf?_row, found]
  rfl

end CertiLean.CompCert.V318.Concrete.Runtime.Header
