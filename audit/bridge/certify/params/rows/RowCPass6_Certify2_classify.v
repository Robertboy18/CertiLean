(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCPass6_Certify2_classify.v:
   the pass equations at Make(Row) = Endpoint_Certify2_classify.RowC (CompCertP7.Make Row),
   with RowVal_Certify2_classify's closed values:
   Make(Row) at the row Certify2_classifyWrap, one program: prefix 6 of transf_rtl_program (Tail calls
   to Unused globals, [prefixC6]) sends the row's RTL program [rtl_closed] to
   [rtl6]. Proof: the definitions that reach CompCert's opaque iterations unfolded (cbv delta), each
   PrimIter.iterate rewritten to AccIter's computing copy (primiter_iterate_eq, proved), Postorder's
   postorder likewise (postorder_eq, proved), and ValueDomain's CountedLoop.up likewise
   (countedloop_up_eq, proved), then vm_compute. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler.
From compcert Require RTL Iteration Postorder Kildall Liveness Renumber Unusedglob ValueDomain.
From LeanCodegenParams Require Import AccIter RowVal_Certify2_classify.
From LeanCodegenParams Require Import Endpoint_Certify2_classify RowCVal_Certify2_classify.

Theorem passC6_eq : prefixC6 rtl_closed = OK rtl6.
Proof.
  unfold prefixC6.
  cbv delta [Renumber.transf_program Renumber.transf_fundef Renumber.transf_function RowC.C5.Constprop.transf_program RowC.C5.Constprop.transf_fundef RowC.C5.Constprop.transf_function RowC.C5.ValueAnalysis.analyze RowC.C5.Liveness.last_uses RowC.C5.Liveness.analyze RowC.C5.Liveness.DS.fixpoint RowC.C5.Liveness.DS.DS.fixpoint_nodeset RowC.C5.Liveness.DS.DS.fixpoint_from RowC.C5.ValueAnalysis.romem_for RowC.C5.ValueAnalysis.alloc_global RowC.C5.ValueAnalysis.store_init_data_list RowC.C5.ValueAnalysis.store_init_data RowC.C5.ValueAnalysis.DS.fixpoint RowC.C5.ValueAnalysis.DS.fixpoint_from Unusedglob.transform_program Unusedglob.used_globals RowC.C5.ValueAnalysis.transfer' RowC.C5.ValueAnalysis.transfer RowC.C5.ValueAnalysis.transfer_builtin RowC.C5.ValueDomain.storev compcert.backend.ValueDomain.store compcert.backend.ValueDomain.storebytes compcert.backend.ValueDomain.ablock_store compcert.backend.ValueDomain.ablock_storebytes compcert.backend.ValueDomain.inval_after compcert.backend.ValueDomain.inval_before] beta.
  repeat rewrite primiter_iterate_eq.
  rewrite postorder_eq.
  repeat rewrite countedloop_up_eq.
  vm_compute. reflexivity.
Qed.

Print Assumptions passC6_eq.
