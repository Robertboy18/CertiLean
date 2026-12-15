/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
This file adapts the proof of `transf_c_program_correct` in CompCert4Lean's Driver/Compiler.lean
(commit 0aeaf3278af8), a translation of CompCert's driver/Compiler.v, Copyright Institut National
de Recherche en Informatique et en Automatique (INRIA), which CompCert4Lean distributes under the
INRIA Non-Commercial License Agreement for the CompCert verified compiler. This file is distributed
under the same agreement, for educational, research or evaluation use only; see the repository's
LICENSES/LicenseRef-INRIA-NC-CompCert.txt and NOTICE.
Authors: Robert Joseph George
-/

import CompCert4Lean.Driver.Compiler
import CertiLeanAsm.Determinate

/-!
# CompCert's Clight-to-Asm compiler is correct, and its terminating runs are the only behaviour

* `transf_clight_program_correct`: for every Clight program `p`, every choice of the compiler's
  oracles and configuration, and every external-call model `xi`, if
  `transf_clight_program … p = OK tp` then there is a forward simulation from
  `Clight.semantics1 xi p` to `Asm.semantics cfg xi tp`. CompCert4Lean proves the passes; this
  composes them from SimplLocals on (CompCert states no such theorem for `transf_clight_program`).
* `asm_behaves_iff`: so if `Terminates t r` is a behaviour of `Clight.semantics1 xi p` and `t` is
  an output trace (`E0` is one), then the behaviours of `Asm.semantics cfg xi tp` are exactly
  `Terminates t r` (Asm is determinate, `CertiLean.Determinate.terminates_unique`).

Both hold for every program, configuration, oracle and external-call model.
-/

namespace CertiLean.ClightAsm

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Errors
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

variable
  [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- **CompCert's `transf_clight_program` is correct (every program).** For every configuration
`cfg`, oracles, external-call model `xi` and Clight program `p`, if `transf_clight_program`
compiles `p` to `tp`, then `Clight.semantics1 xi p` is simulated forward by
`Asm.semantics cfg xi tp`. -/
theorem transf_clight_program_correct (cfg : CompCert4Lean.Config.CompilerConfig)
    (selectionOracle : Selection.SelectionOracle) (inlineCfg : Inlining.InliningConfig)
    (regallocOracle : Allocation.RegallocOracle)
    (enumerationService : Linearize.EnumerationService) (xi : ExternalCalls)
    (p : Clight.program) (tp : Asm.program)
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService p = .OK tp) :
    forward_simulation (Clight.semantics1 xi p) (Asm.semantics cfg xi tp) := by
  unfold transf_clight_program transf_cminor_program transf_rtl_program at compiled
  simp only [time, print, apply_total, apply_partial] at compiled
  repeat first
    | contradiction
    | split at *
  all_goals
    simp_all only [CompCert4Lean.Common.Errors.res.OK.injEq]
    subst_vars
    refine compose_forward_simulations _ _ _
      (SimplLocalsproof.transf_program_correct cfg xi _ _
        (SimplLocalsproof.match_transf_program cfg _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Cshmgenproof.transl_program_correct xi _ _
        (Cshmgenproof.transf_program_match _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Cminorgenproof.transl_program_correct xi _ _
        (Cminorgenproof.transf_program_match _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Selectionproof.transf_program_correct cfg selectionOracle xi _ _
        (Selectionproof.transf_program_match cfg selectionOracle _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (RTLgenproof.transf_program_correct xi _ _
        (RTLgenproof.transf_program_match _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (RTL.semantics xi)
        (fun _ => CompCert4Lean.Driver.Compopts.optim_tailcalls cfg) _ _ _
        (total_if_match _ _ _ _ _ (Tailcallproof.transf_program_match cfg))
        (Tailcallproof.transf_program_correct cfg xi)) ?_
    refine compose_forward_simulations _ _ _
      (Inliningproof.transf_program_correct xi inlineCfg _ _
        (Inliningproof.transf_program_match inlineCfg _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Renumberproof.transf_program_correct xi _ _ (Renumberproof.transf_program_match _)) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (RTL.semantics xi)
        (fun _ => CompCert4Lean.Driver.Compopts.optim_constprop cfg) _ _ _
        (total_if_match _ _ _ _ _ (Constpropproof.transf_program_match cfg))
        (Constpropproof.transf_program_correct cfg xi)) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (RTL.semantics xi)
        (fun _ => CompCert4Lean.Driver.Compopts.optim_constprop cfg) _ _ _
        (total_if_match _ _ _ _ _ Renumberproof.transf_program_match)
        (Renumberproof.transf_program_correct xi)) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (RTL.semantics xi)
        (fun _ => CompCert4Lean.Driver.Compopts.optim_CSE cfg) _ _ _
        (partial_if_match _ _ _ _ _ _ (CSEproof.transf_program_match cfg) (by assumption))
        (CSEproof.transf_program_correct cfg xi)) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (RTL.semantics xi)
        (fun _ => CompCert4Lean.Driver.Compopts.optim_redundancy cfg) _ _ _
        (partial_if_match _ _ _ _ _ _ (Deadcodeproof.transf_program_match cfg) (by assumption))
        (fun source target => Deadcodeproof.transf_program_correct cfg source target xi)) ?_
    refine compose_forward_simulations _ _ _
      (Unusedglobproof.transf_program_correct xi _ _
        (Unusedglobproof.transf_program_match _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Allocproof.transf_program_correct cfg regallocOracle xi _ _
        (Allocproof.transf_program_match cfg regallocOracle _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (Tunnelingproof.transf_program_correct cfg xi _ _ (Tunnelingproof.transf_program_match _)) ?_
    refine compose_forward_simulations _ _ _
      (Linearizeproof.transf_program_correct cfg xi enumerationService _ _
        (Linearizeproof.transf_program_match enumerationService _ _ (by assumption))) ?_
    refine compose_forward_simulations _ _ _
      (CleanupLabelsproof.transf_program_correct cfg xi _ _
        (CleanupLabelsproof.transf_program_match _)) ?_
    refine compose_forward_simulations _ _ _
      (match_if_simulation _ (Linear.semantics cfg xi)
        (fun _ => CompCert4Lean.Driver.Compopts.debug cfg) _ _ _
        (partial_if_match _ _ _ _ _ _ (Debugvarproof.transf_program_match cfg) (by assumption))
        (Debugvarproof.transf_program_correct cfg xi)) ?_
    refine compose_forward_simulations _ _ _
      (Stackingproof.transf_program_correct cfg xi Asmgenproof0.return_address_offset
        Asmgenproof.return_address_exists _ _
        (Bounds.function_bounds_bound_local_pos_proof cfg)
        (Bounds.function_bounds_bound_outgoing_pos_proof cfg)
        (Bounds.function_bounds_bound_stack_data_pos_proof cfg)
        (Bounds.function_bounds_used_callee_save_norepet_proof cfg)
        (Bounds.function_bounds_used_callee_save_prop_proof cfg)
        (Stackingproof.transf_program_match cfg _ _ (by assumption))) ?_
    exact Asmgenproof.transf_program_correct cfg xi _ _
      (Asmgenproof.transf_program_match _ _ compiled)

/-- **The behaviours of the compiled program (every program).** If `transf_clight_program`
compiles `p` to `tp` and `Terminates t r` with an output trace `t` is a behaviour of
`Clight.semantics1 xi p`, then the behaviours of `Asm.semantics cfg xi tp` are exactly
`Terminates t r`. -/
theorem asm_behaves_iff {cfg : CompCert4Lean.Config.CompilerConfig}
    {selectionOracle : Selection.SelectionOracle} {inlineCfg : Inlining.InliningConfig}
    {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {xi : ExternalCalls}
    {p : Clight.program} {tp : Asm.program}
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService p = .OK tp) {t : trace} {r}
    (runs : program_behaves (Clight.semantics1 xi p) (Terminates t r)) (output : output_trace t)
    (b : program_behavior) : program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates t r := by
  obtain ⟨b', hb', improves⟩ := forward_simulation_behavior_improves _ _
    (transf_clight_program_correct cfg selectionOracle inlineCfg regallocOracle enumerationService
      xi p tp compiled) _ runs
  have terminates : program_behaves (Asm.semantics cfg xi tp) (Terminates t r) := by
    rcases improves with rfl | ⟨_, wrong, _⟩
    · exact hb'
    · cases wrong
  exact ⟨fun h => Determinate.terminates_unique (Asm.semantics_determinate_proof cfg xi tp)
    terminates output b h, fun h => h ▸ terminates⟩

end CertiLean.ClightAsm
