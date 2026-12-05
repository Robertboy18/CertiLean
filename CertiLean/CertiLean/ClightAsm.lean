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
import CertiLean.Determinate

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
open CompCert4Lean.Driver
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Lib.IEEE754_extra (Bexact_inverse_certificate)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)

/-! The driver is a chain of steps, each `apply_partial` or `apply_total` of a pass. These read
the chain backwards: a step that returns `OK` had an input that returned `OK`. -/

/-- A partial step returns `OK y` only from an input `OK a` that the pass maps to `OK y`. -/
private theorem partial_step {A B : Type} {x : res A} {pass : A → res B} {y : B}
    (h : apply_partial A B x pass = .OK y) : ∃ a, x = .OK a ∧ pass a = .OK y := by
  cases x with
  | Error _ => nomatch h
  | OK a => exact ⟨a, rfl, h⟩

/-- A total step returns `OK y` only from an input `OK a` with `pass a = y`. -/
private theorem total_step {A B : Type} {x : res A} {pass : A → B} {y : B}
    (h : apply_total A B x pass = .OK y) : ∃ a, x = .OK a ∧ pass a = y := by
  cases x with
  | Error _ => nomatch h
  | OK a => exact ⟨a, rfl, res.OK.inj h⟩

/-- A printing step returns its input. -/
private theorem print_step {A : Type} {x : res A} {printer : A → Unit} {y : A}
    (h : apply_total A A x (print printer) = .OK y) : x = .OK y := by
  cases x with
  | Error _ => nomatch h
  | OK a => exact h

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]
  [Bexact_inverse_certificate (Z.of_nat 53) (Z.of_nat 1024)]
  [Bexact_inverse_certificate (Z.of_nat 24) (Z.of_nat 128)]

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
  -- The three stages of the driver, read from the last step back: each `obtain` names the program
  -- a pass returned and the equation of that pass (`rfl` for a total pass).
  obtain ⟨cminor, c1, cminorProgram⟩ := partial_step compiled
  obtain ⟨csharpminor, c2, cminorgen⟩ := partial_step c1
  obtain ⟨simplified, c3, cshmgen⟩ := partial_step c2
  obtain ⟨printed, c4, simplLocals⟩ := partial_step c3
  obtain rfl : p = printed := res.OK.inj (print_step c4)
  obtain ⟨rtl, m1, rtlProgram⟩ := partial_step cminorProgram
  obtain ⟨cminorSel, m2, rtlgen⟩ := partial_step m1
  obtain ⟨printedCminor, m3, selection⟩ := partial_step m2
  obtain rfl : cminor = printedCminor := res.OK.inj (print_step m3)
  obtain ⟨mach, r1, asmgen⟩ := partial_step rtlProgram
  obtain ⟨linear3, r2, stacking⟩ := partial_step (print_step r1)
  obtain ⟨linear2, r3, debugvar⟩ := partial_step r2
  obtain ⟨linear1, r4, rfl⟩ := total_step r3
  obtain ⟨ltl2, r5, linearize⟩ := partial_step r4
  obtain ⟨ltl1, r6, rfl⟩ := total_step r5
  obtain ⟨rtl8, r7, allocation⟩ := partial_step (print_step r6)
  obtain ⟨rtl7, r8, unusedglob⟩ := partial_step (print_step r7)
  obtain ⟨rtl6, r9, deadcode⟩ := partial_step (print_step r8)
  obtain ⟨rtl5, r10, cse⟩ := partial_step (print_step r9)
  obtain ⟨rtl4, r11, rfl⟩ := total_step (print_step r10)
  obtain ⟨rtl3, r12, rfl⟩ := total_step (print_step r11)
  obtain ⟨rtl2, r13, rfl⟩ := total_step (print_step r12)
  obtain ⟨rtl1, r14, inlining⟩ := partial_step (print_step r13)
  obtain ⟨rtl0, r15, rfl⟩ := total_step (print_step r14)
  obtain rfl : rtl = rtl0 := res.OK.inj (print_step r15)
  -- Then CompCert4Lean's simulation of each pass, composed from SimplLocals to Asmgen.
  refine compose_forward_simulations _ _ _ (SimplLocalsproof.transf_program_correct cfg xi _ _
    (SimplLocalsproof.match_transf_program cfg _ _ simplLocals)) ?_
  refine compose_forward_simulations _ _ _ (Cshmgenproof.transl_program_correct xi _ _
    (Cshmgenproof.transf_program_match _ _ cshmgen)) ?_
  refine compose_forward_simulations _ _ _ (Cminorgenproof.transl_program_correct xi _ _
    (Cminorgenproof.transf_program_match _ _ cminorgen)) ?_
  refine compose_forward_simulations _ _ _
    (Selectionproof.transf_program_correct cfg selectionOracle xi _ _
      (Selectionproof.transf_program_match cfg selectionOracle _ _ selection)) ?_
  refine compose_forward_simulations _ _ _ (RTLgenproof.transf_program_correct xi _ _
    (RTLgenproof.transf_program_match _ _ rtlgen)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi)
    (fun _ => Compopts.optim_tailcalls cfg) _ _ _
    (total_if_match _ _ _ _ _ (Tailcallproof.transf_program_match cfg))
    (Tailcallproof.transf_program_correct cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (Inliningproof.transf_program_correct xi inlineCfg _ _
    (Inliningproof.transf_program_match inlineCfg _ _ inlining)) ?_
  refine compose_forward_simulations _ _ _ (Renumberproof.transf_program_correct xi _ _
    (Renumberproof.transf_program_match _)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi)
    (fun _ => Compopts.optim_constprop cfg) _ _ _
    (total_if_match _ _ _ _ _ (Constpropproof.transf_program_match cfg))
    (Constpropproof.transf_program_correct cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi)
    (fun _ => Compopts.optim_constprop cfg) _ _ _
    (total_if_match _ _ _ _ _ Renumberproof.transf_program_match)
    (Renumberproof.transf_program_correct xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi)
    (fun _ => Compopts.optim_CSE cfg) _ _ _
    (partial_if_match _ _ _ _ _ _ (CSEproof.transf_program_match cfg) cse)
    (CSEproof.transf_program_correct cfg xi)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (RTL.semantics xi)
    (fun _ => Compopts.optim_redundancy cfg) _ _ _
    (partial_if_match _ _ _ _ _ _ (Deadcodeproof.transf_program_match cfg) deadcode)
    (fun source target => Deadcodeproof.transf_program_correct cfg source target xi)) ?_
  refine compose_forward_simulations _ _ _ (Unusedglobproof.transf_program_correct xi _ _
    (Unusedglobproof.transf_program_match _ _ unusedglob)) ?_
  refine compose_forward_simulations _ _ _
    (Allocproof.transf_program_correct cfg regallocOracle xi _ _
      (Allocproof.transf_program_match cfg regallocOracle _ _ allocation)) ?_
  refine compose_forward_simulations _ _ _ (Tunnelingproof.transf_program_correct cfg xi _ _
    (Tunnelingproof.transf_program_match _)) ?_
  refine compose_forward_simulations _ _ _
    (Linearizeproof.transf_program_correct cfg xi enumerationService _ _
      (Linearizeproof.transf_program_match enumerationService _ _ linearize)) ?_
  refine compose_forward_simulations _ _ _ (CleanupLabelsproof.transf_program_correct cfg xi _ _
    (CleanupLabelsproof.transf_program_match _)) ?_
  refine compose_forward_simulations _ _ _ (match_if_simulation _ (Linear.semantics cfg xi)
    (fun _ => Compopts.debug cfg) _ _ _
    (partial_if_match _ _ _ _ _ _ (Debugvarproof.transf_program_match cfg) debugvar)
    (Debugvarproof.transf_program_correct cfg xi)) ?_
  -- Stacking takes the return addresses of Asmgen and the five bound lemmas of `Bounds`.
  open CompCert4Lean.Backend.Bounds in
  refine compose_forward_simulations _ _ _ (Stackingproof.transf_program_correct cfg xi
    Asmgenproof0.return_address_offset Asmgenproof.return_address_exists _ _
    (function_bounds_bound_local_pos_proof cfg) (function_bounds_bound_outgoing_pos_proof cfg)
    (function_bounds_bound_stack_data_pos_proof cfg)
    (function_bounds_used_callee_save_norepet_proof cfg)
    (function_bounds_used_callee_save_prop_proof cfg)
    (Stackingproof.transf_program_match cfg _ _ stacking)) ?_
  exact Asmgenproof.transf_program_correct cfg xi _ _ (Asmgenproof.transf_program_match _ _ asmgen)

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
