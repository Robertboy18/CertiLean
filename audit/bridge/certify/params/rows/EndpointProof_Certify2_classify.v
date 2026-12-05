(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/EndpointProof_Certify2_classify.v (the semantics form of the
   bridge is AsmBridge.v's, for every P, taken here at Row): [row_endpoint], [asm_step_bridge] and
   [stock_endpoint_at_row] proved. Each covers one program, the row's Certify2_classifyWrap.prog
   (AsmBridge.v's [stock_correct] is the same for every program and every P); every name RowC.* is
   Make(Row), never CompCert's. *)
From compcert Require Import Coqlib Errors AST Smallstep.
From compcert Require Clight Asm Archi.
From LeanCodegenParams Require Import Endpoint_Certify2_classify.
From LeanCodegenParams Require Certify2_classifyWrap.

(** [row_endpoint] PROVED: ClightAt's theorem at Row (Make(Row) is RowCA.M,
    Endpoint_Certify2_classify.v). *)
Theorem row_endpoint_holds : row_endpoint.
Proof. intros tp H. exact (RowCA.transf_clight_program_correct _ _ H). Qed.

(** [asm_step_bridge] PROVED: for every genv, every state and every trace, Make(Row)'s Asm step is
    CompCert's, under the one agreement win64 (AsmBridge's [asm_step_eq] at Row). *)
Theorem asm_step_bridge_holds : asm_step_bridge.
Proof. exact RowAB.asm_step_eq. Qed.

(** The same at the row's recorded value (Recorded_Certify2_classify: [win64 := false]). *)
Corollary asm_step_bridge_at_false : Archi.win64 = false ->
  forall ge s t s', RowC.C4.Asm.step ge s t s' <-> Asm.step ge s t s'.
Proof. intros W0. exact (RowAB.asm_step_eq (eq_trans W0 (eq_refl : false = Row.win64))). Qed.

(** [stock_endpoint_at_row] PROVED: under win64 alone, Make(Row)'s equation at the row gives a
    forward simulation from its Clight program to CompCert's own Asm semantics of Make(Row)'s
    program (AsmBridge's [stock_correct] at Row and this program). *)
Theorem stock_endpoint_at_row_holds : stock_endpoint_at_row.
Proof. intros W. exact (RowAB.stock_correct W Certify2_classifyWrap.prog). Qed.

(** The same under the parameter-agreement premise (i) ([win64_of_agree]). *)
Corollary stock_endpoint_at_row_of_agree : RowAgree ->
  forall tp, RowC.Compiler.transf_clight_program Certify2_classifyWrap.prog = OK tp ->
             forward_simulation (Clight.semantics1 Certify2_classifyWrap.prog) (Asm.semantics tp).
Proof. intros A. exact (stock_endpoint_at_row_holds (win64_of_agree A)). Qed.

Print Assumptions row_endpoint_holds.
Print Assumptions asm_step_bridge_holds.
Print Assumptions stock_endpoint_at_row_holds.
