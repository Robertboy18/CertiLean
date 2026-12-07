/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Certify
import CertiLean.Entry

/-!
# The assembly of a call of `Bool.xor` or `Ordering.isEq` computes the Lean definition

`Bool.xor` and `Ordering.isEq` are functions of `Init` with one `cases` block on a byte and a
`Bool` result. `CertiLean.Certify` certifies them with `certify_imported`, from the recordings that
`recordImported` checks against their modules, on the casesLine route, which adds
`f.codegen.returnsValue`. `computes_witness` (`CertiLean.Entry`) adds at it every premise of
`computes` at the row `.uint8` (a `Bool` result is the byte `b.toUInt8`), each checked by the
kernel, and `computes`: at every external-call model, the only behaviour of the x86-64 assembly
`tp` that CompCert4Lean compiles from the entry `lean_codegen_entry` calling the function on the
arguments is to terminate with the empty trace and `Translate.int32` of the Lean result as a byte
zero-extended to 32 bits.
- `Core.xor.computes`: `Bool.xor true false` (one example);
- `Core.isEq.computes`: `Ordering.isEq .eq`, at an enumeration argument (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open LeanCodegen.EmitC

computes_witness CertiLean.Core.xor
  (call := Bool.xor true false)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Core.isEq
  (call := Ordering.isEq .eq)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
info: CertiLean.Core.xor.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Core.xor.tp) b ↔
    b =
      CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 (true ^^ false).toUInt8.toUInt32)
-/
#guard_msgs in
#check @CertiLean.Core.xor.computes

/--
info: CertiLean.Core.isEq.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Core.isEq.tp) b ↔
    b =
      CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 Ordering.eq.isEq.toUInt8.toUInt32)
-/
#guard_msgs in
#check @CertiLean.Core.isEq.computes
