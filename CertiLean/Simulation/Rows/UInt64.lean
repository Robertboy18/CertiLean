/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Log2

/-!
# The `uint64_t` functions of `lean.h` compute their Lean definitions

For each `uint64_t` function of `lean.h` transcribed in `Runtime.Header.Inline.UInt` at the
width `Width.uint64`, the call of its Clight1 body at the concrete model
`clightModel program runtime` on the arguments `a` (and `b`) returns the value of the Lean
definition that the function implements (`Computes`), for every program, runtime, distinct
parameter identifiers and argument values:

* `computes_add`, `computes_sub`, `computes_mul`, `computes_div`, `computes_mod`: `UInt64.add`,
  `UInt64.sub`, `UInt64.mul`, `UInt64.div` and `UInt64.mod`, the zero divisor included;
* `computes_land`, `computes_lor`, `computes_xor`, `computes_shiftLeft`,
  `computes_shiftRight`, `computes_complement`, `computes_neg`: `UInt64.land`, `UInt64.lor`,
  `UInt64.xor`, `UInt64.shiftLeft`, `UInt64.shiftRight` (the shift amount reduced modulo 64),
  `UInt64.complement` and `UInt64.neg`;
* `computes_decEq`, `computes_decLt`, `computes_decLe`: the Boolean of `UInt64.decEq`,
  `UInt64.decLt` and `UInt64.decLe` as a `uint8_t`;
* `computes_toUInt8`, `computes_toUInt16`, `computes_toUInt32`: `UInt64.toUInt8`,
  `UInt64.toUInt16` and `UInt64.toUInt32`;
* `computes_toUSize`: `UInt64.toUSize`, as its `UInt64`, when `System.Platform.numBits = 64`
  (the LP64 targets of the transcription).

Each theorem is the instance at the width `.uint64` of the theorem of `Simulation.Rows.Unsigned` that
states it once over the width (`UIntType.computes_*`; `UIntType.computes_log2` of
`Simulation.Rows.Log2` for `log2`, the loop of `lean_uint64_log2`). The lemmas that relate the
words of the concrete model to the `UInt64` operations are in `Simulation.Rows.Word`.
The theorems and their attributes `@[header_row]` are generated from the widths and the
operations by `unsigned_header_theorems UInt64` (`Tactic.Header.Generate`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.UInt64

unsigned_header_theorems UInt64

end CertiLean.Tactic.Header.UInt64
