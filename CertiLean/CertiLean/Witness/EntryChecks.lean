/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# Checks given to `entry_witness` as compound terms

`entry_witness` (`CertiLean.Entry`) elaborates a check `f` that is not an identifier where the
command is written and reads its binder types from that elaborated term. Two tests, one example
each, at the checked entry of `Examples.identity` with the argument `3 : UInt32`: the check
`EntryCheck.check` in parentheses (`CertiLean.EntryParen`) and a function that applies it
(`CertiLean.EntryLambda`). The checks below state that `checked` is at that check and `behaves` at
the word `3`.
-/

namespace CertiLean

open LeanCodegen.EmitC

entry_witness EntryParen
  (recording := LeanCodegen.EndToEnd.Examples.identity.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .return⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 3) (word := 3)
  (check := (LeanCodegen.EndToEnd.EntryCheck.check))

example : LeanCodegen.EndToEnd.EntryCheck.check EntryParen.pipelineInput.program.input
    EntryParen.pipelineInput.identifier EntryParen.entry EntryParen.pipelineInput.function
    [.uint32 3] (.uint32 3) 3 EntryParen.certificate = true := EntryParen.checked

example (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (b : CompCert4Lean.Common.Behaviors.program_behavior) :
    CompCert4Lean.Common.Behaviors.program_behaves
        (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi EntryParen.tp) b ↔
      b = CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 3) := EntryParen.behaves xi b

entry_witness EntryLambda
  (recording := LeanCodegen.EndToEnd.Examples.identity.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .return⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 3) (word := 3)
  (check := fun i c e f a s w cert => LeanCodegen.EndToEnd.EntryCheck.check i c e f a s w cert)

example : LeanCodegen.EndToEnd.EntryCheck.check EntryLambda.pipelineInput.program.input
    EntryLambda.pipelineInput.identifier EntryLambda.entry EntryLambda.pipelineInput.function
    [.uint32 3] (.uint32 3) 3 EntryLambda.certificate = true := EntryLambda.checked

example (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (b : CompCert4Lean.Common.Behaviors.program_behavior) :
    CompCert4Lean.Common.Behaviors.program_behaves
        (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi EntryLambda.tp) b ↔
      b = CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 3) := EntryLambda.behaves xi b

end CertiLean
