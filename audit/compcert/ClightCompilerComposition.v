(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Composition of the generated Clight fixture through CompCert 3.18.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Errors Compiler.
Require Import CompilerConfigurationSemantics.
Require Import ClightCompilerPipeline.

Lemma leancodegen_after_simpl_locals_program_eq:
    forall configuration : lean_default_compiler_configuration,
      proj1_sig (leancodegen_after_simpl_locals configuration) =
        leancodegen_source_program.
Proof.
  intro configuration.
  unfold leancodegen_after_simpl_locals.
  cbn.
  unfold SimplLocals.add_debug_params, SimplLocals.add_debug_vars.
  repeat rewrite (lean_debug configuration).
  reflexivity.
Qed.

Lemma leancodegen_simpl_locals_eq:
    forall configuration : lean_default_compiler_configuration,
      SimplLocals.transf_program leancodegen_source_program =
        OK leancodegen_source_program.
Proof.
  intro configuration.
  rewrite (proj2_sig (leancodegen_after_simpl_locals configuration)).
  rewrite (leancodegen_after_simpl_locals_program_eq configuration).
  reflexivity.
Qed.

Record leancodegen_backend_invocation_evidence
    (configuration : lean_default_compiler_configuration) : Prop := {
  leancodegen_invocation_cse:
    CSE.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program;
  leancodegen_invocation_deadcode:
    Deadcode.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program;
  leancodegen_invocation_regalloc:
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main;
  leancodegen_invocation_allocation_analysis:
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis;
  leancodegen_invocation_enumeration:
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration;
  leancodegen_invocation_nonwindows:
    Archi.win64 = false
}.

Theorem leancodegen_configured_clight_compile_eq:
    forall configuration : lean_default_compiler_configuration,
    CSE.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program ->
    Deadcode.transf_program leancodegen_second_renumber_program =
      OK leancodegen_second_renumber_program ->
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main ->
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis ->
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration ->
    Archi.win64 = false ->
    Compiler.transf_clight_program leancodegen_source_program =
      OK leancodegen_asm_program.
Proof.
  intros configuration HCSE Hdeadcode Hregalloc Hanalyze
    Henumerate Hwin64.
  unfold Compiler.transf_clight_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  change
    (SimplLocals.transf_program leancodegen_source_program
      @@@ Cshmgen.transl_program
      @@@ Cminorgen.transl_program
      @@@ Compiler.transf_cminor_program =
        OK leancodegen_asm_program).
  rewrite (leancodegen_simpl_locals_eq configuration).
  cbn [Compiler.apply_partial].
  rewrite (proj2_sig leancodegen_after_cshmgen).
  cbn [Compiler.apply_partial].
  rewrite (proj2_sig leancodegen_after_cminorgen).
  cbn [Compiler.apply_partial].
  unfold Compiler.transf_cminor_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  change
    (Selection.sel_program (proj1_sig leancodegen_after_cminorgen)
      @@@ RTLgen.transl_program
      @@@ Compiler.transf_rtl_program =
        OK leancodegen_asm_program).
  rewrite leancodegen_selection_eq.
  cbn [Compiler.apply_partial].
  rewrite leancodegen_rtlgen_eq.
  cbn [Compiler.apply_partial].
  unfold Compiler.transf_rtl_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  unfold Compiler.total_if, Compiler.partial_if.
  rewrite (lean_optim_tailcalls configuration).
  cbn [Compiler.apply_total].
  rewrite leancodegen_tailcall_eq.
  cbn [Compiler.apply_partial].
  rewrite leancodegen_inlining_eq.
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_renumber_eq.
  rewrite (lean_optim_constprop configuration).
  cbn [Compiler.apply_total].
  rewrite leancodegen_constprop_eq.
  cbn [Compiler.apply_total].
  rewrite leancodegen_second_renumber_eq.
  rewrite (lean_optim_CSE configuration).
  cbn [Compiler.apply_partial].
  rewrite HCSE.
  rewrite (lean_optim_redundancy configuration).
  cbn [Compiler.apply_partial].
  rewrite Hdeadcode.
  cbn [Compiler.apply_partial].
  rewrite leancodegen_unusedglob_eq.
  cbn [Compiler.apply_partial].
  rewrite
    (leancodegen_allocation_program_of_invocation
      Hregalloc
      Hanalyze).
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_tunneled_program_eq.
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite
    (leancodegen_linearize_program_of_invocation
      Henumerate).
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_cleanup_labels_program_eq.
  rewrite (lean_debug configuration).
  cbn [Compiler.apply_partial].
  rewrite (leancodegen_stacking_program_eq Hwin64).
  cbn [Compiler.apply_partial Compiler.apply_total].
  exact leancodegen_asmgen_program_eq.
Qed.

Theorem leancodegen_configured_clight_compile_of_invocation:
    forall configuration : lean_default_compiler_configuration,
    leancodegen_backend_invocation_evidence configuration ->
    Compiler.transf_clight_program leancodegen_source_program =
      OK leancodegen_asm_program.
Proof.
  intros configuration evidence.
  destruct evidence as
    [HCSE Hdeadcode Hregalloc Hanalyze Henumerate Hwin64].
  exact
    (leancodegen_configured_clight_compile_eq
      configuration
      HCSE
      Hdeadcode
      Hregalloc
      Hanalyze
      Henumerate
      Hwin64).
Qed.

Definition leancodegen_after_simpl_locals_no_cse
    (configuration : lean_no_cse_redundancy_configuration) :
    { program : Clight.program |
      SimplLocals.transf_program leancodegen_source_program = OK program }.
Proof.
  unfold SimplLocals.transf_program.
  cbn.
  repeat rewrite (lean_no_cse_debug configuration).
  eexists.
  reflexivity.
Defined.

Lemma leancodegen_after_simpl_locals_no_cse_program_eq:
    forall configuration : lean_no_cse_redundancy_configuration,
      proj1_sig (leancodegen_after_simpl_locals_no_cse configuration) =
        leancodegen_source_program.
Proof.
  intro configuration.
  unfold leancodegen_after_simpl_locals_no_cse.
  cbn.
  unfold SimplLocals.add_debug_params, SimplLocals.add_debug_vars.
  repeat rewrite (lean_no_cse_debug configuration).
  reflexivity.
Qed.

Lemma leancodegen_simpl_locals_no_cse_eq:
    forall configuration : lean_no_cse_redundancy_configuration,
      SimplLocals.transf_program leancodegen_source_program =
        OK leancodegen_source_program.
Proof.
  intro configuration.
  rewrite (proj2_sig (leancodegen_after_simpl_locals_no_cse configuration)).
  rewrite (leancodegen_after_simpl_locals_no_cse_program_eq configuration).
  reflexivity.
Qed.

Record leancodegen_no_cse_backend_invocation_evidence
    (configuration : lean_no_cse_redundancy_configuration) : Prop := {
  leancodegen_no_cse_invocation_regalloc:
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main;
  leancodegen_no_cse_invocation_allocation_analysis:
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis;
  leancodegen_no_cse_invocation_enumeration:
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration;
  leancodegen_no_cse_invocation_nonwindows:
    Archi.win64 = false
}.

Theorem leancodegen_no_cse_redundancy_clight_compile_eq:
    forall configuration : lean_no_cse_redundancy_configuration,
    Allocation.regalloc leancodegen_second_renumber_main =
      OK leancodegen_ltl_main ->
    Allocation.analyze
        leancodegen_second_renumber_main
        leancodegen_allocation_regenv
        (Allocation.pair_codes
          leancodegen_second_renumber_main
          leancodegen_ltl_main) =
      Some leancodegen_allocation_analysis ->
    Linearize.enumerate_aux
        leancodegen_tunneled_main
        leancodegen_linear_reach =
      leancodegen_linear_enumeration ->
    Archi.win64 = false ->
    Compiler.transf_clight_program leancodegen_source_program =
      OK leancodegen_asm_program.
Proof.
  intros configuration Hregalloc Hanalyze Henumerate Hwin64.
  unfold Compiler.transf_clight_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  change
    (SimplLocals.transf_program leancodegen_source_program
      @@@ Cshmgen.transl_program
      @@@ Cminorgen.transl_program
      @@@ Compiler.transf_cminor_program =
        OK leancodegen_asm_program).
  rewrite (leancodegen_simpl_locals_no_cse_eq configuration).
  cbn [Compiler.apply_partial].
  rewrite (proj2_sig leancodegen_after_cshmgen).
  cbn [Compiler.apply_partial].
  rewrite (proj2_sig leancodegen_after_cminorgen).
  cbn [Compiler.apply_partial].
  unfold Compiler.transf_cminor_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  change
    (Selection.sel_program (proj1_sig leancodegen_after_cminorgen)
      @@@ RTLgen.transl_program
      @@@ Compiler.transf_rtl_program =
        OK leancodegen_asm_program).
  rewrite leancodegen_selection_eq.
  cbn [Compiler.apply_partial].
  rewrite leancodegen_rtlgen_eq.
  cbn [Compiler.apply_partial].
  unfold Compiler.transf_rtl_program, Compiler.time.
  rewrite ! Compiler.compose_print_identity.
  unfold Compiler.total_if, Compiler.partial_if.
  rewrite (lean_no_cse_optim_tailcalls configuration).
  cbn [Compiler.apply_total].
  rewrite leancodegen_tailcall_eq.
  cbn [Compiler.apply_partial].
  rewrite leancodegen_inlining_eq.
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_renumber_eq.
  rewrite (lean_no_cse_optim_constprop configuration).
  cbn [Compiler.apply_total].
  rewrite leancodegen_constprop_eq.
  cbn [Compiler.apply_total].
  rewrite leancodegen_second_renumber_eq.
  rewrite (lean_no_cse_optim_CSE configuration).
  cbn [Compiler.apply_partial].
  rewrite (lean_no_cse_optim_redundancy configuration).
  cbn [Compiler.apply_partial].
  rewrite leancodegen_unusedglob_eq.
  cbn [Compiler.apply_partial].
  rewrite
    (leancodegen_allocation_program_of_invocation
      Hregalloc
      Hanalyze).
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_tunneled_program_eq.
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite
    (leancodegen_linearize_program_of_invocation
      Henumerate).
  cbn [Compiler.apply_partial Compiler.apply_total].
  rewrite leancodegen_cleanup_labels_program_eq.
  rewrite (lean_no_cse_debug configuration).
  cbn [Compiler.apply_partial].
  rewrite (leancodegen_stacking_program_eq Hwin64).
  cbn [Compiler.apply_partial Compiler.apply_total].
  exact leancodegen_asmgen_program_eq.
Qed.

Theorem leancodegen_no_cse_redundancy_compile_of_invocation:
    forall configuration : lean_no_cse_redundancy_configuration,
    leancodegen_no_cse_backend_invocation_evidence configuration ->
    Compiler.transf_clight_program leancodegen_source_program =
      OK leancodegen_asm_program.
Proof.
  intros configuration evidence.
  destruct evidence as [Hregalloc Hanalyze Henumerate Hwin64].
  exact
    (leancodegen_no_cse_redundancy_clight_compile_eq
      configuration
      Hregalloc
      Hanalyze
      Henumerate
      Hwin64).
Qed.
