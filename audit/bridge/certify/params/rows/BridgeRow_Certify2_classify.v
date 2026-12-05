(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/BridgeRow_Certify2_classify.v:
   the bridge for the first pass at the row Certify2_classifyWrap. Under the row's agreement
   premise (i) (Endpoint_Certify2_classify.RowAgree, over CompCert's own Parameters), Make(Row)'s
   SimplLocals is CompCert's, so on the row's Clight program Make(Row)'s first pass gives what
   CompCert's own first pass gives. RowC.* is Make(Row); SimplLocals.* is CompCert's. *)
From compcert Require Import Coqlib Errors AST.
From compcert Require Compopts Clight SimplLocals.
From LeanCodegenParams Require Import CompilerParams Endpoint Endpoint_Certify2_classify.
From LeanCodegenParams Require Bridge1 Certify2_classifyWrap.

Module B1 := Bridge1.Bridge1 Row.

(** The one agreement chunk 1 needs, [debug] at [tt], is part of (i): q_row reads [debug]. *)
Lemma debug_of_agree : RowAgree -> Compopts.debug tt = Row.debug tt.
Proof.
  unfold RowAgree, AS.agree. intros [F _].
  assert (I1 : In F_debug (q_flags q_row)).
  { first [ (unfold q_row; simpl; auto 10) | (cbn; tauto) ]. }
  exact (F F_debug I1).
Qed.

Theorem simpl_locals_at_row :
  RowAgree -> RowC.C1.SimplLocals.transf_program = SimplLocals.transf_program.
Proof.
  intro A. exact (B1.simpl_locals_bridge (debug_of_agree A)).
Qed.

Corollary simpl_locals_at_row_prog (p2 : Clight.program) :
  RowAgree ->
  RowC.C1.SimplLocals.transf_program Certify2_classifyWrap.prog = OK p2 ->
  SimplLocals.transf_program Certify2_classifyWrap.prog = OK p2.
Proof. intros A E. rewrite <- (simpl_locals_at_row A). exact E. Qed.
