/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Certify
import CertiLeanAsm.Entry

/-!
# The assembly of a call of `Lean.Char.utf16Size` computes the Lean definition

`Lean.Char.utf16Size : Char → UInt32` (of `Lean.Data.Lsp.Utf16`, the number of UTF-16 code units
of a character) is a function of `Lean` on a `Char`, the `uint32_t` scalar `c.val`.
`certilean_imported` (`CertiLean.Certify`) certifies it from the recording that `recordImported`
checks against its module, on the line route, and adds the declarations of that route (the
kernel checks each of its theorems), for this one function at every argument, among them
`Lean.Char.utf16Size.certified.refines`, `.returns` and `.total`; `returns` states the result as the
Lean definition applied. `computes_witness`
(`CertiLean.Entry`) adds at it every premise of `computes_uint32` (the row `.uint32`), each checked
by the kernel, and `computes`: at every external-call model, the only behaviour of the x86-64
assembly `tp` that CompCert4Lean compiles from the entry `certilean_entry` calling the function
on the argument is to terminate with the empty trace and `Translate.int32` of the `UInt32` result.
- `Core.utf16Size.computes`: `Lean.Char.utf16Size 'a'` (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open CertiLean.EmitC

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Lean.Char.utf16Size

computes_witness CertiLean.Core.utf16Size
  (call := Lean.Char.utf16Size 'a')
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
info: CertiLean.Core.utf16Size.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Core.utf16Size.tp) b ↔
    b =
      CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 (Lean.Char.utf16Size 'a'))
-/
#guard_msgs in
#check @CertiLean.Core.utf16Size.computes
