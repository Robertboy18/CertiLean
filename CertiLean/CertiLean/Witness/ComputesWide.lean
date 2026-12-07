/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# The assembly of a call of `second` or `mask` computes the low 32 bits of the Lean definition

`computes_witness` (`CertiLean.Entry`) with `(row := usize)` or `(row := uint64)` adds, at a
function of `LeanCodegen.EndToEnd.Examples` with a 64-bit result, every premise of
`computes_usize` or `computes_uint64`, each checked by the kernel, and `computes`: at every
external-call model, the only behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles
from the entry `lean_codegen_entry` calling the function on the arguments is to terminate with the
empty trace and `Translate.int32` of the low 32 bits of the Lean definition at the arguments (the
entry returns an `int`). The value comes from `f.codegen.returnsValue`; no run of the LCNF gives it.
- `Computes.second.computes`: `second 5 (USize.ofNat32 9 _)`, a `USize` result (one example);
- `Computes.mask.computes`: `mask 1 2`, a `UInt64` result (one example).

The `USize` argument is `USize.ofNat32 9 _`, whose word the kernel computes without the platform
width `System.Platform.numBits`.

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open LeanCodegen.EmitC

computes_witness CertiLean.Computes.second
  (call := LeanCodegen.EndToEnd.Examples.second 5 (USize.ofNat32 9 (by decide)))
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := usize)

computes_witness CertiLean.Computes.mask
  (call := LeanCodegen.EndToEnd.Examples.mask 1 2)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := uint64)
