/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Certify
import CertiLeanAsm.Entry

/-!
# The assembly of a call of `scrambleHash` or `UInt8.toAsciiLower` computes the Lean definition

`Std.DHashMap.Internal.scrambleHash` (on `UInt64`) and `UInt8.toAsciiLower` (on `UInt8`) are
functions of `Std` and `Init`. `CertiLeanAsm.Certify` certifies them with `certilean`, from the
recordings that `recordImported` checks against their modules, on the call route; each gets
`f.certified.returns`, whose result is the Lean definition applied. `computes_witness`
(`CertiLeanAsm.Entry`) adds at it every premise of the theorem of the result row, each checked by
the kernel, and `computes`: at every external-call model, the only behaviour of the x86-64 assembly
`tp` that CompCert4Lean compiles from the entry `certilean_entry` calling the function on the
argument is to terminate with the empty trace and `Translate.int32` of a 32-bit word of the Lean
result: the low 32 bits of the `UInt64` result (the row `.uint64`, theorem `computes_uint64`), the
`UInt8` result zero-extended (the row `.uint8`, theorem `computes`).
- `Core.scrambleHash.computes`: `scrambleHash 5` (one example);
- `Core.toAsciiLower.computes`: `UInt8.toAsciiLower 65` (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).

For `scrambleHash`, `wide_witness` also proves `full` and `fullEvery`
by compiling a second entry that returns the upper half of the same word.
-/

open CertiLean.EmitC

wide_witness CertiLean.Core.scrambleHash
  (call := Std.DHashMap.Internal.scrambleHash 5)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Core.toAsciiLower
  (call := UInt8.toAsciiLower 65)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/-- error: wide_witness: expected a closing input with a UInt64, USize or tagged Nat result -/
#guard_msgs in
wide_witness CertiLean.Core.narrow
  (call := UInt8.toAsciiLower 65)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
