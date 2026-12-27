/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Log2

/-!
# The `uint32_t` functions of `lean.h` compute their Lean definitions

For each `uint32_t` function of `lean.h` transcribed in `Runtime.Header.Inline.UInt` at the
width `Width.uint32`, the call of its Clight1 body at the concrete model
`clightModel program runtime` on the arguments `a` (and `b`) returns the value of the Lean
definition that the function implements (`Computes`), for every program, runtime, distinct
parameter identifiers and argument values:

* `computes_add`, `computes_sub`, `computes_mul`, `computes_div`, `computes_mod`: `UInt32.add`,
  `UInt32.sub`, `UInt32.mul`, `UInt32.div` and `UInt32.mod`, the zero divisor included;
* `computes_land`, `computes_lor`, `computes_xor`, `computes_shiftLeft`,
  `computes_shiftRight`, `computes_complement`, `computes_neg`: `UInt32.land`, `UInt32.lor`,
  `UInt32.xor`, `UInt32.shiftLeft`, `UInt32.shiftRight` (the shift amount reduced modulo 32),
  `UInt32.complement` and `UInt32.neg`;
* `computes_decEq`, `computes_decLt`, `computes_decLe`: the Boolean of `UInt32.decEq`,
  `UInt32.decLt` and `UInt32.decLe` as a `uint8_t`;
* `computes_toUInt8`, `computes_toUInt16`, `computes_toUInt64`, `computes_toUSize`:
  `UInt32.toUInt8`, `UInt32.toUInt16`, `UInt32.toUInt64` and `UInt32.toUSize` (on LP64, as
  its `UInt64`).

Each theorem is the instance at the width `.uint32` of the theorem of `Simulation.Rows.Unsigned` that
states it once over the width (`UIntType.computes_*`; `UIntType.computes_log2` of
`Simulation.Rows.Log2` for `log2`, the loop of `lean_uint32_log2`). The lemmas that relate the
words of the concrete model to the `UInt32` operations are in `Simulation.Rows.Word`.
The theorems and their attributes `@[header_row]` are generated from the widths and the
operations by `unsigned_header_theorems UInt32` (`Tactic.Header.Generate`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.UInt32

unsigned_header_theorems UInt32

end CertiLean.Tactic.Header.UInt32
