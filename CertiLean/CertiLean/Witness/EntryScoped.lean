/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# A scoped instance of the namespace of `entry_witness`

`entry_witness` (`CertiLean.Entry`) adds its declarations inside its namespace, where the scoped
instances of that namespace are active. One test, one example: the namespace
`CertiLean.EntryScoped` exists before the command and has a scoped instance of high priority that
reads the numeral `3 : UInt32` as `5`; the arguments, the result and the word of the checked entry
of `Examples.identity` are written outside that namespace, where `3` is the standard numeral. The
checks below, written outside the namespace, state that `checked` and `behaves` are at the
standard `3`.
-/

namespace CertiLean.EntryScoped

/-- A scoped instance of high priority that reads the numeral `3 : UInt32` as `5`. -/
scoped instance (priority := high) three : OfNat UInt32 3 := ⟨5⟩

end CertiLean.EntryScoped

namespace CertiLean

open LeanCodegen.EmitC

entry_witness EntryScoped
  (recording := LeanCodegen.EndToEnd.Examples.identity.codegen.record)
  (certificate := ⟨recording, false, false, 0, .fragment .return⟩)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)
  (arguments := [.uint32 3]) (result := .uint32 3) (word := 3)

example : LeanCodegen.EndToEnd.EntryCheck.check EntryScoped.pipelineInput.program.input
    EntryScoped.pipelineInput.identifier EntryScoped.entry EntryScoped.pipelineInput.function
    [.uint32 3] (.uint32 3) 3 EntryScoped.certificate = true :=
  EntryScoped.checked

example (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (b : CompCert4Lean.Common.Behaviors.program_behavior) :
    CompCert4Lean.Common.Behaviors.program_behaves
        (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi EntryScoped.tp) b ↔
      b = CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 3) :=
  EntryScoped.behaves xi b

end CertiLean
