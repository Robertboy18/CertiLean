/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# A scoped instance of the namespace of `computes_witness`

`computes_witness` (`CertiLean.Entry`) adds its declarations inside its namespace, where the
scoped instances of that namespace are active. One test, one example: the namespace
`CertiLean.Scoped` exists before the command and has a scoped instance of high priority that reads
the numeral `7 : UInt32` as `9`; the call is `Examples.identity (7 : UInt32)` written outside
that namespace, where `7` is the standard numeral. The checks below, written outside the
namespace, state that the arguments and the theorem `computes` are those of the standard `7`.
-/

namespace CertiLean.Scoped

/-- A scoped instance of high priority that reads the numeral `7 : UInt32` as `9`. -/
scoped instance (priority := high) seven : OfNat UInt32 7 := ⟨9⟩

end CertiLean.Scoped

namespace CertiLean

open LeanCodegen.EmitC

computes_witness Scoped
  (call := LeanCodegen.EndToEnd.Examples.identity (7 : UInt32))
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

example : Scoped.arguments = [LeanCodegen.Runtime.Scalar.uint32 7] := rfl

example (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (b : CompCert4Lean.Common.Behaviors.program_behavior) :
    CompCert4Lean.Common.Behaviors.program_behaves
        (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi Scoped.tp) b ↔
      b = CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 (LeanCodegen.EndToEnd.Examples.identity 7)) :=
  Scoped.computes xi b

end CertiLean
