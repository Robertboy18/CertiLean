/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLeanExamples.Examples.Cases

/-!
# The assembly of a call of `choose`, `colorCode` or `pick` computes the Lean definition

`computes_witness` (`CertiLeanAsm.Entry`) adds, at a function of `CertiLean.EndToEnd.Examples` with
one `cases` block on a byte and a `UInt32` result, every premise of `computes_uint32`, each checked
by the kernel, and `computes`: at every external-call model, the only behaviour of the x86-64
assembly `tp` that CompCert4Lean compiles from the entry `certilean_entry` calling the function
on the arguments is to terminate with the empty trace and `Translate.int32` of the Lean definition
at the arguments. The value comes from `f.certified.returnsValue`; no run of the LCNF gives it.
- `Computes.choose.computes`: `choose true 3 4` (one example);
- `Computes.colorCode.computes`: `colorCode .green` (one example);
- `Computes.pick.computes`: `pick .blue 1 2 3`, a `switch` on three alternatives (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open CertiLean.EmitC

computes_witness CertiLean.Computes.choose
  (call := CertiLean.EndToEnd.Examples.choose true 3 4)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.colorCode
  (call := CertiLean.EndToEnd.Examples.colorCode .green)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.pick
  (call := CertiLean.EndToEnd.Examples.pick .blue 1 2 3)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
