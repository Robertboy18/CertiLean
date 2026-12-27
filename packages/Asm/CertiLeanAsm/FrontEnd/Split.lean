/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CompCert4Lean.Driver.Compiler
import CertiLeanAsm.Hypotheses

/-!
# CompCert's C compiler is SimplExpr followed by its Clight compiler

`transf_c_program` runs SimplExpr (`SimplExpr.transl_program`, CompCert C to Clight) and then
`transf_clight_program` on its result. `compiles_iff` says so as an equivalence of successful
compilations, for every program, context and configuration. `transf_clight_program` in turn runs
the passes up to RTL generation (`generated`) and then `transf_rtl_program`
(`transf_clight_program_eq`), so two Clight programs with the same `generated` image compile alike.
`compiles_eq`: a CompCert C program whose SimplExpr image `q'` generates the same RTL program as
`q` compiles as `q` does (at `q' = q` the second premise is `rfl`); so its compilation follows from
one of `q`. `compiles_of`, the direction that the front-end forms of the headline use
(`FrontEnd.Headline`): a successful compilation of such a program is one of `q`. The float
certificates of the compilers are the instances of `CertiLeanAsm.Hypotheses`, as in the headline.
-/

namespace CertiLean.FrontEnd

open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.Driver.Compiler

variable {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {ctx : SimplExpr.FreshIdentContext}
    {p : Csyntax.program} {tp : CompCert4Lean.X86.Asm.program}

/-- **CompCert's C compiler is SimplExpr followed by its Clight compiler (all programs).**
`transf_c_program` compiles the CompCert C program `p` at the context `ctx` to `tp` exactly when
SimplExpr translates `p` to some Clight program `q` and `transf_clight_program` compiles `q` to
`tp`. -/
theorem compiles_iff :
    transf_c_program cfg selectionOracle inlineCfg regallocOracle enumerationService ctx p =
        .OK tp ↔
      ∃ q, SimplExpr.transl_program ctx p = .OK q ∧
        transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
          .OK tp := by
  unfold transf_c_program
  simp only [apply_partial, time]
  cases SimplExpr.transl_program ctx p <;> simp

/-- The RTL program that `transf_clight_program` passes to `transf_rtl_program` (all programs):
SimplLocals, Cshmgen, Cminorgen, instruction selection and RTL generation, as in the driver. -/
def generated (cfg : CompCert4Lean.Config.CompilerConfig)
    (selectionOracle : Selection.SelectionOracle) (q : Clight.program) :
    CompCert4Lean.Common.Errors.res RTL.program :=
  let q := apply_partial _ _ (SimplLocals.transf_program cfg q) Cshmgen.transl_program
  let q := apply_partial _ _ q Cminorgen.transl_program
  let q := apply_partial _ _ q (Selection.sel_program cfg selectionOracle)
  apply_partial _ _ q RTLgen.transl_program

/-- **The Clight compiler is RTL generation followed by the RTL compiler (all programs).** -/
theorem transf_clight_program_eq (q : Clight.program) :
    transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
      apply_partial _ _ (generated cfg selectionOracle q)
        (transf_rtl_program cfg inlineCfg regallocOracle enumerationService) := by
  unfold transf_clight_program transf_cminor_program generated
  simp only [apply_total, print, time]
  have assoc {A B C : Type} (x : CompCert4Lean.Common.Errors.res A)
      (f : A → CompCert4Lean.Common.Errors.res B) (g : B → CompCert4Lean.Common.Errors.res C) :
      apply_partial _ _ (apply_partial _ _ x f) g =
        apply_partial _ _ x fun v => apply_partial _ _ (f v) g := by
    cases x <;> rfl
  have ok {A B : Type} (v : A) (f : A → CompCert4Lean.Common.Errors.res B) :
      apply_partial _ _ (.OK v) f = f v := rfl
  simp only [assoc, ok]

/-- **CompCert C compiles as every Clight program that generates the RTL of its SimplExpr image
(all programs).** If SimplExpr translates `p` at `ctx` to `q'` and `q'` and `q` generate the same
RTL program, then `transf_c_program` gives on `p` what `transf_clight_program` gives on `q`. -/
theorem compiles_eq {q q' : Clight.program} (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q) :
    transf_c_program cfg selectionOracle inlineCfg regallocOracle enumerationService ctx p =
      transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q := by
  unfold transf_c_program
  simp only [apply_partial, time, simplified]
  rw [transf_clight_program_eq, transf_clight_program_eq, lowered]

/-- **A compiled CompCert C program compiles every Clight program that generates the RTL of its
SimplExpr image (all programs).** `compiles_eq` at a successful compilation of `p` to `tp`. -/
theorem compiles_of {q q' : Clight.program}
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle enumerationService
      ctx p = .OK tp)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q) :
    transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
      .OK tp :=
  (compiles_eq simplified lowered).symm.trans compiled

/-- info: 'CertiLean.FrontEnd.transf_clight_program_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transf_clight_program_eq
/-- info: 'CertiLean.FrontEnd.compiles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compiles_iff
/-- info: 'CertiLean.FrontEnd.compiles_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compiles_eq
/-- info: 'CertiLean.FrontEnd.compiles_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compiles_of

end CertiLean.FrontEnd
