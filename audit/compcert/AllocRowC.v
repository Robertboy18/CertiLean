(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The runtime model's assembly at a recorded-oracle row (K61 (1) at [tm])

  ONE PROGRAM, [Bridge.AllocModelC.prog] (clightgen's output of audit/runtime/alloc-model/alloc_model.c
  after SimplLocals, alloc-model.sh), at ONE COMPILER: [Endpoint_AllocModel.RowC] of the row
  AllocModel, certify's [CompCertP7.Make] (CompCert 3.18's compiler as a functor) at the answers that
  ccomp-cert's OCaml oracles gave when a recording ccomp compiled alloc_model.c (compose/alloc-row.sh:
  ccomp-cert's tree with params/record-params.py's hooks, numbering identifiers canonically as
  clightgen does, so that the row's programs and [AllocModelC.prog] share their identifiers).
  - [back_with cm]: [ClightBackendSemantics.back_program] with [cm] for its last part;
    [back_program_with]: [back_program] is [back_with] at CompCert's
    [Compiler.transf_cminor_program].  Every program.
  - [model_simpl_out]: the row's SimplLocals output [Row1_AllocModel.simpl_locals_out] (SimplLocals
    at the row of the recording ccomp's export AllocModelWrap.prog) is [AllocModelC.prog].
  - [model_back_rowC]: [back_with] at [RowC]'s [transf_cminor_program] sends [AllocModelC.prog] to
    [RowVal_AllocModel.asm13], the row's assembly; it also shows the premise of
    [model_row_builtins_in] satisfiable.
  - [model_row_builtins_in]: every [tm] that it gives passes [PermPass.builtins_in ccomp_names37]
    (a [vm_compute] at [asm13]).
  That is [PermLink.ccomp_link_asm_behaves_names]'s premise at [tm] for this compiler, not for
  CompCert's own: no theorem shows that [back_program] (CompCert's [Compiler.transf_cminor_program]
  at CompCert's Parameters) gives [asm13] (Endpoint_AllocModel.v's [bridge_equation] is a
  definition that no theorem proves). *)
From compcert Require Import Coqlib Errors AST.
From compcert Require Clight Csharpminor Cminor Asm Cshmgen Cminorgen Compiler.
From LeanCodegenParams Require Endpoint_AllocModel RowVal_AllocModel Row1_AllocModel Row2_AllocModel.
From LeanCodegenParams Require RowCClight_AllocModel RowCRtl_AllocModel.
Require Bridge.AllocModelC Bridge.ClightBackendSemantics Bridge.PermPass.

(** [ClightBackendSemantics.back_program] with [cm] for its last part. *)
Definition back_with (cm : Cminor.program -> res Asm.program) (p2 : Clight.program) : res Asm.program :=
  match Cshmgen.transl_program p2 with
  | OK p3 =>
      match Cminorgen.transl_program p3 with
      | OK p4 => cm p4
      | Error e => Error e
      end
  | Error e => Error e
  end.

Lemma back_program_with (p2 : Clight.program) :
  Bridge.ClightBackendSemantics.back_program p2 = back_with Compiler.transf_cminor_program p2.
Proof. reflexivity. Qed.

(** The two programs are equal, proof field [prog_comp_env_eq] included (by [vm_compute]). *)
Lemma model_simpl_out : Row1_AllocModel.simpl_locals_out = Bridge.AllocModelC.prog.
Proof. vm_compute. reflexivity. Qed.

Ltac comb := cbv beta iota zeta delta [compcert.driver.Compiler.apply_partial
  compcert.driver.Compiler.apply_total compcert.driver.Compiler.print compcert.driver.Compiler.time].

Theorem model_back_rowC :
  back_with Endpoint_AllocModel.RowC.Compiler.transf_cminor_program Bridge.AllocModelC.prog =
    OK RowVal_AllocModel.asm13.
Proof.
  unfold back_with. rewrite <- model_simpl_out, Row2_AllocModel.cshmgen_at_row; cbv beta iota.
  rewrite Row2_AllocModel.cminorgen_at_row; cbv beta iota.
  unfold Endpoint_AllocModel.RowC.Compiler.transf_cminor_program. comb.
  rewrite RowCClight_AllocModel.selection_C; cbv beta iota.
  rewrite RowCClight_AllocModel.rtlgen_C; cbv beta iota.
  exact RowCRtl_AllocModel.transf_rtl_program_C_eq.
Qed.

Theorem model_row_builtins_in (tm : Asm.program) :
  back_with Endpoint_AllocModel.RowC.Compiler.transf_cminor_program Bridge.AllocModelC.prog = OK tm ->
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 tm = true.
Proof. intro E. rewrite model_back_rowC in E. injection E; intro H; subst tm. vm_compute. reflexivity. Qed.
