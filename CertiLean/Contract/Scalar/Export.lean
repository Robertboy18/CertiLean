/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatBits
public import CertiLean.Simulation.Concrete.Call.Rows
public import CertiLean.Simulation.Contract
public import CertiLean.Source.Claim.ScalarExport

/-!
# The contracts of the exported functions on scalars

The functions of `Source.Model.ScalarOp` are C functions of `libleanrt` that `lean.h` only declares.
They take unboxed scalars, return one, and read and write no memory of the program. This module says
what a call of them does:

* `Call row`: on the C values of words on which the kernel function of the row has a result, the call
  returns the C value of that result and leaves the memory unchanged.
* `entry op`: the registry entry with that rule and the C signature of the row, and `entries`, all of
  them. The attribute `contract_family` records them as one row.
* `exists_call`: the contract admits a call on every tuple of words, so in particular on every bit
  pattern of a float.
* `text op`: what the C++ text of the function (`object.cpp`) returns, as a function on the bits. The
  tests are `isnan`, `isfinite` and `isinf`. `lean_float_to_bits` and `lean_float_of_bits` return the
  bits they get, except for a NaN, which both replace by the quiet NaN without sign and payload
  (`FloatFormat.canonical`). `Call.text`: the contract admits exactly these results.

It is trusted that the compiled functions return `text op`. In `lean_float_of_bits` the text says
`std::numeric_limits<double>::quiet_NaN()`, whose bits the C++ standard leaves to the implementation;
with GCC and Clang they are `0x7ff8000000000000` (`0x7fc00000` for `float`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarExport

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Header (rowValue rowValues)
open CertiLean.EmitC
open CertiLean.Source (RowKind)
open CertiLean.Source.Model (ScalarOp)

/-- The C type of the values of a row kind. -/
def type : RowKind → Clight.CType
  | .word .uint8 => ScalarClight.uint8Type
  | .word .uint16 => ScalarClight.uint16Type
  | .word .uint32 => ScalarClight.uint32Type
  | .word .uint64 => ScalarClight.uint64Type
  | .word .usize => ScalarClight.sizeType LP64ClightContext.context
  | .float => ScalarClight.float64Type
  | .float32 => ScalarClight.float32Type

/-- The calls that the contract of a row admits: the values of some words, the value of the result
of the row on them, and the same memory. -/
def Call (row : Source.Row) (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ (words : RowKind.Words row.arguments) (word : row.result.Word),
    row.eval words = some word ∧ arguments = rowValues row.arguments words ∧
      result = rowValue row.result word ∧ finalMemory = memory

/-- The registry entry of an exported function, with the rule `Call` at every ghost. -/
def entry (op : ScalarOp) : Entry where
  spec := ⟨op.symbol, op.row.arguments.map type, type op.row.result⟩
  rule _ := Call op.row

/-- The entries of the exported functions. -/
def entries : List Entry :=
  ScalarOp.all.map entry

/-- What the C++ text of the function returns on the bits of its argument. -/
def text : (op : ScalarOp) → RowKind.Words op.row.arguments → op.row.result.Word
  | .floatToBits | .floatToModel | .floatOfBits | .floatOfModel =>
    fun (words : UInt64 × Unit) => (FloatFormat.canonical words.1 : UInt64)
  | .float32ToBits | .float32ToModel | .float32OfBits | .float32OfModel =>
    fun (words : UInt32 × Unit) => (FloatFormat.canonical words.1 : UInt32)
  | .floatIsNaN => fun (words : UInt64 × Unit) => (FloatFormat.isNaN words.1).toUInt8
  | .floatIsFinite => fun (words : UInt64 × Unit) => (FloatFormat.isFinite words.1).toUInt8
  | .floatIsInf => fun (words : UInt64 × Unit) => (FloatFormat.isInf words.1).toUInt8
  | .float32IsNaN => fun (words : UInt32 × Unit) => (FloatFormat.isNaN words.1).toUInt8
  | .float32IsFinite => fun (words : UInt32 × Unit) => (FloatFormat.isFinite words.1).toUInt8
  | .float32IsInf => fun (words : UInt32 × Unit) => (FloatFormat.isInf words.1).toUInt8

/-- The Lean function of the row, on the floats that `Float.ofBits` reads from the bits, is the C++
text on the bits. -/
theorem eval_eq_text (op : ScalarOp) (words : RowKind.Words op.row.arguments) :
    op.row.eval words = some (text op words) := by
  cases op with
  | floatToBits | floatToModel | floatOfBits | floatOfModel =>
    exact congrArg some (Binary64.toBits_ofBits words.1)
  | float32ToBits | float32ToModel | float32OfBits | float32OfModel =>
    exact congrArg some (Binary32.toBits_ofBits words.1)
  | floatIsNaN => exact congrArg (some ·.toUInt8) (Binary64.isNaN_ofBits words.1)
  | floatIsFinite => exact congrArg (some ·.toUInt8) (Binary64.isFinite_ofBits words.1)
  | floatIsInf => exact congrArg (some ·.toUInt8) (Binary64.isInf_ofBits words.1)
  | float32IsNaN => exact congrArg (some ·.toUInt8) (Binary32.isNaN_ofBits words.1)
  | float32IsFinite => exact congrArg (some ·.toUInt8) (Binary32.isFinite_ofBits words.1)
  | float32IsInf => exact congrArg (some ·.toUInt8) (Binary32.isInf_ofBits words.1)

/-- Every tuple of words has an admitted call. -/
theorem exists_call (op : ScalarOp) (words : RowKind.Words op.row.arguments)
    (memory : Memory.State) :
    ∃ result, Call op.row (rowValues op.row.arguments words) memory result memory :=
  ⟨_, words, _, eval_eq_text op words, rfl, rfl, rfl⟩

/-- **The contract is the C++ text.** The admitted calls are those on the values of some words that
return the value of `text op` on these words and leave the memory unchanged. -/
theorem Call.text {op : ScalarOp} {arguments : List Value} {memory finalMemory : Memory.State}
    {result : Value} :
    Call op.row arguments memory result finalMemory ↔
      ∃ words : RowKind.Words op.row.arguments, arguments = rowValues op.row.arguments words ∧
        result = rowValue op.row.result (ScalarExport.text op words) ∧ finalMemory = memory := by
  constructor
  · rintro ⟨words, word, value, rfl, rfl, rfl⟩
    cases (eval_eq_text op words).symm.trans value
    exact ⟨words, rfl, rfl, rfl⟩
  · rintro ⟨words, rfl, rfl, rfl⟩
    exact ⟨words, _, eval_eq_text op words, rfl, rfl, rfl⟩

attribute [contract_family ScalarOp.all Call.text ScalarOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarExport
