/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# The assembly of a call of `answer` or `identity` computes the Lean definition

`computes_witness` (`CertiLean.Entry`) adds, at a function of `LeanCodegen.EndToEnd.Examples` with
a `UInt32` result and one argument, every premise of `computes_uint32`, each checked by the kernel,
and `computes`: at every external-call model, the only behaviour of the x86-64 assembly `tp` that
CompCert4Lean compiles from the entry `lean_codegen_entry` calling the function on the argument is
to terminate with the empty trace and `Translate.int32` of the Lean definition at the argument.
The value comes from `f.codegen.returnsValue`; no run of the LCNF gives it.
- `Computes.answer.computes`: `answer 3` (one example);
- `Computes.identity.computes`: `identity 7` (one example).

`Computes.answer.initial_at`: the initial-state check of the entry of `answer` passes at every
argument, from its one kernel check at `3` (`initialCheck_callEntry`; one function).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

open LeanCodegen.EmitC

computes_witness CertiLean.Computes.answer
  (call := LeanCodegen.EndToEnd.Examples.answer 3)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.identity
  (call := LeanCodegen.EndToEnd.Examples.identity 7)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

namespace CertiLean.Computes.answer

open LeanCodegen.EmitC.EntryPointClight

/-- **The initial-state check of the entry of `answer` passes at every argument** (one function,
every argument): every checked program of the entry program that calls `answer` on `x`, with
`extra` appended, passes `initialCheck`. It is the one kernel check `initial` at `3`, by
`initialCheck_callEntry`. -/
theorem initial_at (x : UInt32) {p : LeanCodegen.CompCert.V318.Concrete.CheckedProgram}
    (h : p.input = zeroParameterProgram (Declarations.extend pipelineInput.program.input extra)
      entry (callEntry pipelineInput.identifier temp pipelineInput.function [.uint32 x])) :
    initialCheck p = true :=
  (initialCheck_callEntry h entryProgram).trans initial

end CertiLean.Computes.answer
