/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatCast
public import CertiLean.Contract.Rows.LeanFloat32
public import CertiLean.Contract.Rows.Strict
public import CertiLean.Simulation.Rows.Bool
public import CertiLean.Simulation.Rows.SignedWord
public import CertiLean.Simulation.Rows.UInt16
public import CertiLean.Simulation.Rows.UInt32
public import CertiLean.Simulation.Rows.UInt64
public import CertiLean.Simulation.Rows.USize

/-!
# The header theorems of the extern functions

`headerTheorem? f symbol` is the theorem stating that the Clight body of the `lean.h` function
`symbol` computes the extern Lean function `f` on the concrete model `Concrete.clightModel`,
when `symbol` is the C function of `f` and a theorem of the modules imported here is registered
for `f` and `symbol` by `@[header_row f "symbol"]` (`Tactic.Header.Row`):

* the 20 `uint32_t` functions of `Tactic.Header.UInt32`, `UInt32.add` to `UInt32.toUSize`, with
  `UInt32.log2`;
* the 20 `uint64_t` functions of `Tactic.Header.UInt64`, `UInt64.add` to `UInt64.toUSize`, with
  `UInt64.log2`, whose theorem `Tactic.Header.UInt64.computes_toUSize` assumes
  `System.Platform.numBits = 64`;
* the 20 `uint8_t` functions of `Tactic.Header.UInt8`, `UInt8.add` to `UInt8.toUSize`, and the 20
  `uint16_t` functions of `Tactic.Header.UInt16`, `UInt16.add` to `UInt16.toUSize`, with
  `UInt8.log2` and `UInt16.log2`;
* the 20 `size_t` functions of `Tactic.Header.USize`: `add`, `sub`, `mul`, `div`, `mod`, `land`,
  `lor`, `xor`, `shiftLeft`, `shiftRight`, `complement`, `neg`, `log2`, `decEq`, `decLt`, `decLe`
  and the conversions `toUInt8` to `toUInt64`. The theorems for `USize.add`, `USize.sub`,
  `USize.mul`, `USize.shiftLeft`, `USize.shiftRight`, `USize.complement`, `USize.neg` and
  `USize.log2` assume `System.Platform.numBits = 64` (`@[header_row]` takes this premise as
  stated): a family of rows for 64-bit targets only. The `lean.h` bodies of the shifts take the
  amount modulo `sizeof(size_t) * 8` (`UIntHeaderClight.sizeShiftLeft`, `sizeShiftRight`);
* the 16 functions of `Simulation.Rows.Signed`: `add`, `sub`, `mul` and `neg` of `Int8`, `Int16`,
  `Int32` and `Int64`, whose `lean.h` bodies are those of the unsigned functions on the bits;
* the 15 comparisons of `Simulation.Rows.SignedCompare`: `decEq`, `decLt` and `decLe` of `Int8`,
  `Int16`, `Int32`, `Int64` and `ISize` (those of `ISize` assume `System.Platform.numBits = 64`),
  whose `lean.h` bodies compare the sign extensions of the bits;
* the 12 conversions of `Simulation.Rows.SignedConversion` between `Int8`, `Int16`, `Int32` and
  `Int64`, `Int8.toInt16` to `Int64.toInt32`;
* the 20 bitwise operations of `Simulation.Rows.SignedBitwise`: `land`, `lor`, `xor` and
  `complement` of `Int8`, `Int16`, `Int32`, `Int64` and `ISize` (those of `ISize` assume
  `System.Platform.numBits = 64`), whose `lean.h` bodies operate on the casts of the bits to the
  signed type;
* the 8 shifts of `Simulation.Rows.SignedShift`: `shiftLeft` and `shiftRight` of `Int8`, `Int16`,
  `Int32` and `Int64`, and the 2 of `Tactic.Header.SizeShift`, `ISize.shiftLeft` and
  `ISize.shiftRight` (assuming `System.Platform.numBits = 64`), whose `lean.h` bodies take the
  amount modulo `sizeof(ptrdiff_t) * 8` (`SignedHeaderClight.sizeShiftLeft`, `sizeShiftRight`);
* the 15 functions of `Simulation.Rows.SignedArithmetic`: `abs`, `div` and `mod` of `Int8`, `Int16`,
  `Int32`, `Int64` and `ISize` (those of `ISize` assume `System.Platform.numBits = 64`);
* the 12 functions of `ISize` as the 64-bit word of `Simulation.Rows.SignedWord` (assuming
  `System.Platform.numBits = 64`): `add`, `sub`, `mul`, `neg` and the conversions from and to
  `Int8` … `Int64`;
* the 10 conversions of `Tactic.Header.Bool`, `Bool.toUInt8` to `Bool.toUSize` and `Bool.toInt8`
  to `Bool.toISize`;
* the 2 functions of `Contract.Rows.Strict`, `strictOr` and `strictAnd`, of the bodies of
  `return b1 || b2;` and `return b1 && b2;`;
* the 15 rows of `Tactic.Header.LeanFloat` at Lean's `Float`: `Float.beq`, `Float.lt`,
  `Float.decLt`, `Float.le` and `Float.decLe` on the bits `Float.toBits` of the arguments
  (`Tactic.Header.Float.computes_beq_toBits` to `computes_decLe_toBits`), and `UInt8.toFloat` to
  `USize.toFloat`, `Int8.toFloat` to `Int64.toFloat` and `ISize.toFloat` (assuming
  `System.Platform.numBits = 64`), whose results are the bits of the `Float`
  (`Tactic.Header.UInt8.computes_toFloat` and the others);
* the 10 rows of `Tactic.Header.LeanFloat32` at Lean's `Float32`: `UInt8.toFloat32` to
  `USize.toFloat32`, `Int8.toFloat32` to `Int64.toFloat32` and `ISize.toFloat32` (assuming
  `System.Platform.numBits = 64`), whose results are the bits of the `Float32`
  (`Tactic.Header.UInt8.computes_toFloat32` and the others);
* the 16 rows of `Tactic.Header.FloatCast` of the casts of `double` and `float`: `Float.toUInt8`
  to `Float.toUInt64` and `Float.toInt8` to `Float.toInt64` on the bits `Float.toBits` of the
  argument (`Tactic.Header.Float.computes_toUInt8` and the others), and `Float32.toUInt8` to
  `Float32.toUInt64` and `Float32.toInt8` to `Float32.toInt64` on the bits `Float32.toBits`
  (`Tactic.Header.Float32.computes_toUInt8` and the others).

The other `double` theorems of `Tactic.Header.Float` are not registered: they state the binary64
operations of the concrete model, and a row encodes each result by one value, while a `double`
represents the `Float` that `Float.ofBits` reads from its bits, several bit patterns for the NaN.
For `add`, `sub`, `mul`, `div` and `negate` the link to `Float` is proved and gives total correctness at
`Float.add` to `Float.div` and `Float.neg` with results represented by that relation
(`Tactic.Header.LeanFloat`); `Float.toFloat32` and `Float32.toFloat` are `opaque` in Lean, so
`toFloat32` and `ofFloat32` have no Lean definition to link to.

Every registered theorem is a `Computes` statement about a body with no call, so
`Tactic.Header.totalCorrect_of_computes` (`Contract.Rows.Claim`) gives total correctness for it, under
`System.Platform.numBits = 64` for the theorems that assume it.
`headerTheorem?` is read by `kindRejection` in `Tactic.Certify.Decision`, which still rejects an
extern function: the theorems are about the `lean.h` function alone, not about its call sites in
the generated C.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open Lean

/-- The theorem registered by `@[header_row f "symbol"]` for the extern function `f` and its C
function `symbol`, or `none`. -/
def headerTheorem? [Monad m] [MonadEnv m] (f : Name) (symbol : String) : m (Option Name) := do
  return (← headerRows).find? (fun row => row.function == f && row.symbol == symbol)
    |>.map (·.computes)

end CertiLean.Tactic.Header
