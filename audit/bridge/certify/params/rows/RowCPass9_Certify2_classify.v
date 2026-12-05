(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCPass9_Certify2_classify.v:
   the pass equations at Make(Row) = Endpoint_Certify2_classify.RowC (CompCertP7.Make Row),
   with RowVal_Certify2_classify's closed values:
   Make(Row) at the row Certify2_classifyWrap, one program: pass 9, CFG linearization (chunk 6's
   Linearize at the row's enumerate_aux oracle), sends [ltl8] to [lin9]. Proof: Linearize's reachability
   solver unfolded (cbv delta), each PrimIter.iterate rewritten to AccIter's computing copy
   (primiter_iterate_eq), then vm_compute. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST.
From compcert Require LTL Linear Iteration Kildall Linearize.
From LeanCodegenParams Require Import AccIter RowVal_Certify2_classify.
From LeanCodegenParams Require Import Endpoint_Certify2_classify RowCVal_Certify2_classify.

Theorem passC9_eq : RowC.C6.Linearize.transf_program ltl8 = OK lin9.
Proof.
  cbv delta [RowC.C6.Linearize.transf_program RowC.C6.Linearize.transf_fundef
             RowC.C6.Linearize.transf_function RowC.C6.Linearize.enumerate
             compcert.backend.Linearize.reachable compcert.backend.Linearize.reachable_aux
             compcert.backend.Linearize.DS.fixpoint compcert.backend.Linearize.DS.fixpoint_from] beta.
  repeat rewrite primiter_iterate_eq.
  vm_compute. reflexivity.
Qed.

Print Assumptions passC9_eq.
