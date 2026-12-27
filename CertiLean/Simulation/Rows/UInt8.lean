/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Log2

/-!
# The `uint8_t` functions of `lean.h` compute their Lean definitions

For each `lean_uint8_*` function of `lean.h` modelled in `Runtime/Header/Inline/UInt.lean` at
`UIntHeaderClight.Width.uint8`, `computes_*` states that its Clight body, run by the concrete
model `Concrete.clightModel program runtime` on the `uint8_t` arguments `a` and `b` (passed as
the `int` values `.int a.toUInt32`, as CompCert passes a `uint8_t`), returns the Lean function
`UInt8.*` of the same arguments: a `uint8_t` value, a `uint8_t` value for the comparisons, and a
value of the target type for a conversion. The theorems hold for all arguments: `div` and `mod`
by zero included, and the shifts reduce the shift amount modulo 8, as `UInt8.shiftLeft` and
`UInt8.shiftRight` do.

CompCert promotes `uint8_t` to `int`, so the bodies compute with signed `int` operations on
values below `2 ^ 8`; the lemmas `*_toUInt32` and `signedDiv?_setWidth` to `signedRem?_bits`
state that these agree with the unsigned operations (`Simulation.Rows.Word`).
Each theorem is the instance at the width `.uint8` of the theorem of `Simulation.Rows.Unsigned` that
states it once over the width (`UIntType.computes_*`; `UIntType.computes_log2` of
`Simulation.Rows.Log2` for `log2`, the loop of `lean_uint8_log2`).
The theorems and their attributes `@[header_row]` are generated from the widths and the
operations by `unsigned_header_theorems UInt8` (`Tactic.Header.Generate`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.UInt8

unsigned_header_theorems UInt8

end CertiLean.Tactic.Header.UInt8
