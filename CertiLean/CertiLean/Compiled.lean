/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Oracles
import CertiLean.Answer
import LeanCodegen.Program.Assemble

/-!
# One compiled program

The kernel checks the compile equation of `headline` at one program, `helperInput`: the function
`int main(void) { return 42; }` of `answerFunction` as `main` (identifier 1), with the external
declarations of the 19 runtime helpers of CompCert's C frontend, `FrontendHelpers.runtimeHelpers`
(identifiers 2 to 20; instruction selection looks up the 15 `__compcert_i64_*` among them). This is
one example, not a family.

- `translate`: `Translate.program helperInput = .OK q`;
- `compile`: `transf_clight_program Prototype.cfg Prototype.selectionOracle Prototype.inlineCfg
  (Oracles.allocation allocated) (Oracles.enumeration ordered) q = .OK tp`.

`q`, `tp` and the oracle tables `allocated` and `ordered` are the closed terms of the values that
compiled code computes (`def_eval`), never copied by hand: `allocated` holds the register
allocation of the one internal function (which the compiler checks with
`Allocation.check_function`), `ordered` the block order of its tunneled code (which `Linearize`
checks). The kernel evaluates the whole compiler on `q`, tunneling through its kernel variant
(`transf_clight_program.kernel_eq`, `Oracles`).
-/

namespace CertiLean.Compiled

open CompCert4Lean CompCert4Lean.Backend CompCert4Lean.Driver CompCert4Lean.Driver.Compiler
open LeanCodegen.CompCert.V318 LeanCodegen.EndToEnd
open CompCert4Lean.Prototype (cfg)

/-- `int main(void) { return 42; }` (`answerFunction`, public, identifier 1) with the external
declarations of the runtime helpers (`FrontendHelpers.definitions`, public, identifiers 2 to 20), and
no composite types. -/
def helperInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := (.one, .function (.internal answerFunction)) :: FrontendHelpers.definitions (.bit0 .one)
  publicNames := .one :: FrontendHelpers.identifiers (.bit0 .one)
  main := .one

/-- The CompCert4Lean Clight program of `helperInput`, computed by compiled code. -/
def_eval q : Cfrontend.Clight.program :=
  match Translate.program helperInput with
  | .OK q => q
  | .Error _ => answerClight

/-- The translation of `helperInput` is `q` (one example), checked by the kernel's evaluation. -/
theorem translate : Translate.program helperInput = .OK q := by
  kernel_rfl

/-- The allocation table of `q` (`Oracles.allocations`, one entry), computed by compiled code. -/
def_eval allocated : List (RTL.function × LTL.function) :=
  Oracles.allocations cfg Prototype.selectionOracle Prototype.inlineCfg q

/-- The enumeration table of `q` after allocation by the oracle of `allocated` (`Oracles.orders`,
one entry), computed by compiled code. -/
def_eval ordered : List (LTL.function × List LTL.node) :=
  Oracles.orders cfg Prototype.selectionOracle Prototype.inlineCfg allocated q

/-- The assembly program that `transf_clight_program` computes from `q`, computed by compiled code. -/
def_eval tp : X86.Asm.program :=
  match transf_clight_program cfg Prototype.selectionOracle Prototype.inlineCfg
      (Oracles.allocation allocated) (Oracles.enumeration ordered) q with
  | .OK tp => tp
  | .Error _ => { prog_defs := [], prog_public := [], prog_main := .xH }

/-- The compile equation at `q`: CompCert4Lean's compiler, at `Prototype.cfg` with the certificate
oracles of the tables `allocated` and `ordered`, compiles `q` to `tp` (one example). The kernel
checks it by evaluation, after rewriting with `transf_clight_program.kernel_eq`. -/
theorem compile : transf_clight_program cfg Prototype.selectionOracle Prototype.inlineCfg
    (Oracles.allocation allocated) (Oracles.enumeration ordered) q = .OK tp := by
  rw [transf_clight_program.kernel_eq]
  kernel_rfl

end CertiLean.Compiled
