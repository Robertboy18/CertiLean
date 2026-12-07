/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.EndToEnd.Examples

/-!
# Arguments of the call named like the binders of `every`

`computes_witness` (`CertiLean.Entry`) states `every` with the binders `x` (one argument) or
`x₁ … xₖ` (several). The arguments of the call are elaborated as where the command is written, so
a global named like a binder is the argument of the call and not the quantified one. Two tests,
each one example at a global argument:
- `Computes.Seeds.identity`: `Examples.identity x` at the global `x : UInt32` (one argument);
- `Computes.Seeds.mask`: `Examples.mask x₁ 7` at the global `x₁ : UInt8` (two arguments).
In each namespace `computes` is the theorem at the global, and `every` is the statement at every
argument `x` or `x₁ x₂`, whose bound variables are the quantified arguments (the `#check` outputs
below print the globals by their full names).
-/

namespace CertiLean.Seeds

/-- A global named like the binder of `every` at one argument, the argument of the first test. -/
def x : UInt32 := 7

/-- A global named like the first binder of `every` at several arguments, the first argument of
the second test. -/
def x₁ : UInt8 := 5

open LeanCodegen.EmitC

computes_witness Computes.identity
  (call := LeanCodegen.EndToEnd.Examples.identity x)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness Computes.mask
  (call := LeanCodegen.EndToEnd.Examples.mask x₁ 7)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

end CertiLean.Seeds

/--
info: CertiLean.Seeds.Computes.identity.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Seeds.Computes.identity.tp) b ↔
    b =
      CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 (LeanCodegen.EndToEnd.Examples.identity CertiLean.Seeds.x))
-/
#guard_msgs in
#check @CertiLean.Seeds.Computes.identity.computes
/--
info: CertiLean.Seeds.Computes.identity.every : ∀ (x : UInt32),
  ∃ q,
    CertiLean.Translate.program
          (LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram
            (CertiLean.Declarations.extend CertiLean.Seeds.Computes.identity.pipelineInput.program.input
              CertiLean.Seeds.Computes.identity.extra)
            CertiLean.Seeds.Computes.identity.entry
            (LeanCodegen.EmitC.EntryPointClight.callEntry CertiLean.Seeds.Computes.identity.pipelineInput.identifier
              CertiLean.Seeds.Computes.identity.temp CertiLean.Seeds.Computes.identity.pipelineInput.function
              [LeanCodegen.Runtime.Scalar.uint32 x])) =
        CompCert4Lean.Common.Errors.OK q ∧
      ∀ (cfg : CompCert4Lean.Driver.Compiler.CompilerConfig✝)
        (selectionOracle : CompCert4Lean.Backend.Selection.SelectionOracle)
        (inlineCfg : CompCert4Lean.Backend.Inlining.InliningConfig)
        (regallocOracle : CompCert4Lean.Backend.Allocation.RegallocOracle)
        (enumerationService : CompCert4Lean.Backend.Linearize.EnumerationService) (tp : CompCert4Lean.X86.Asm.program),
        CompCert4Lean.Driver.Compiler.transf_clight_program cfg selectionOracle inlineCfg regallocOracle
              enumerationService q =
            CompCert4Lean.Common.Errors.OK tp →
          ∀ (xi : CompCert4Lean.X86.Asm.ExternalCalls✝) (b : CompCert4Lean.Common.Behaviors.program_behavior),
            CompCert4Lean.Common.Behaviors.program_behaves (CompCert4Lean.X86.Asm.semantics cfg xi tp) b ↔
              b =
                CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
                  (CertiLean.Translate.int32 (LeanCodegen.EndToEnd.Examples.identity x))
-/
#guard_msgs in
#check @CertiLean.Seeds.Computes.identity.every
/--
info: CertiLean.Seeds.Computes.mask.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Seeds.Computes.mask.tp) b ↔
    b =
      CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
        (CertiLean.Translate.int32 (LeanCodegen.EndToEnd.Examples.mask CertiLean.Seeds.x₁ 7).toUInt32)
-/
#guard_msgs in
#check @CertiLean.Seeds.Computes.mask.computes
/--
info: CertiLean.Seeds.Computes.mask.every : ∀ (x₁ : UInt8) (x₂ : UInt64),
  ∃ q,
    CertiLean.Translate.program
          (LeanCodegen.EmitC.EntryPointClight.zeroParameterProgram
            (CertiLean.Declarations.extend CertiLean.Seeds.Computes.mask.pipelineInput.program.input
              CertiLean.Seeds.Computes.mask.extra)
            CertiLean.Seeds.Computes.mask.entry
            (LeanCodegen.EmitC.EntryPointClight.callEntry CertiLean.Seeds.Computes.mask.pipelineInput.identifier
              CertiLean.Seeds.Computes.mask.temp CertiLean.Seeds.Computes.mask.pipelineInput.function
              [LeanCodegen.Runtime.Scalar.uint8 x₁, LeanCodegen.Runtime.Scalar.uint64 x₂])) =
        CompCert4Lean.Common.Errors.OK q ∧
      ∀ (cfg : CompCert4Lean.Driver.Compiler.CompilerConfig✝)
        (selectionOracle : CompCert4Lean.Backend.Selection.SelectionOracle)
        (inlineCfg : CompCert4Lean.Backend.Inlining.InliningConfig)
        (regallocOracle : CompCert4Lean.Backend.Allocation.RegallocOracle)
        (enumerationService : CompCert4Lean.Backend.Linearize.EnumerationService) (tp : CompCert4Lean.X86.Asm.program),
        CompCert4Lean.Driver.Compiler.transf_clight_program cfg selectionOracle inlineCfg regallocOracle
              enumerationService q =
            CompCert4Lean.Common.Errors.OK tp →
          ∀ (xi : CompCert4Lean.X86.Asm.ExternalCalls✝) (b : CompCert4Lean.Common.Behaviors.program_behavior),
            CompCert4Lean.Common.Behaviors.program_behaves (CompCert4Lean.X86.Asm.semantics cfg xi tp) b ↔
              b =
                CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0
                  (CertiLean.Translate.int32 (LeanCodegen.EndToEnd.Examples.mask x₁ x₂).toUInt32)
-/
#guard_msgs in
#check @CertiLean.Seeds.Computes.mask.every
