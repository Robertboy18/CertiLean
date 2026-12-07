/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples.Cases

/-!
# The assembly of a call of `classify` or `mixed` computes the Lean definition

`computes_witness` (`CertiLean.Entry`) adds, at a function of `LeanCodegen.EndToEnd.Examples` with
nested `cases` blocks and a `UInt32` result, every premise of `computes_uint32`, each checked by the
kernel, and `computes`: at every external-call model, the only behaviour of the x86-64 assembly
`tp` that CompCert4Lean compiles from the entry `lean_codegen_entry` calling the function on the
arguments is to terminate with the empty trace and `Translate.int32` of the Lean definition at the
arguments. The value comes from `f.codegen.returnsValue`; no run of the LCNF gives it.
- `Computes.classify.computes`: `classify .red .green 5 7`, a `switch` with a nested one (one
  example);
- `Computes.mixed.computes`: `mixed .red false`, a `switch` with a nested `if` (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open LeanCodegen.EmitC

computes_witness CertiLean.Computes.classify
  (call := LeanCodegen.EndToEnd.Examples.classify .red .green 5 7)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.mixed
  (call := LeanCodegen.EndToEnd.Examples.mixed .red false)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
