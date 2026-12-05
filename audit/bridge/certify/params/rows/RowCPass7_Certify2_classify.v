(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCPass7_Certify2_classify.v:
   the pass equations at Make(Row) = Endpoint_Certify2_classify.RowC (CompCertP7.Make Row),
   with RowVal_Certify2_classify's closed values:
   Make(Row) at the row Certify2_classifyWrap, one program: pass 7, Register allocation (chunk 6's
   Allocation at the row's regalloc oracle), sends [rtl6] to [ltl7]. Allocation types each function with
   RTLtyping, whose S.solve_constraints is a Function by measure with an opaque termination proof
   (common/Unityping.v:161). Proof: Allocation's checker and its solver unfolded (cbv delta), each
   PrimIter.iterate rewritten to AccIter's computing copy (primiter_iterate_eq), solve_constraints
   rewritten to its 1000-th unfolding (IterUnfold.iter_unfold at IterUnfold's
   rtltyping_solve_constraints_eqn, from Recdef's solve_constraints_equation),
   then vm_compute. *)
From Stdlib Require Import ZArith List Bool String Recdef.
From compcert Require Import Coqlib Maps Errors AST.
From compcert Require RTL LTL RTLtyping Unityping Iteration Kildall.
From LeanCodegenParams Require Import AccIter IterUnfold RowVal_Certify2_classify.
From LeanCodegenParams Require Import Endpoint_Certify2_classify RowCVal_Certify2_classify.

Theorem passC7_eq : RowC.C6.Allocation.transf_program rtl6 = OK ltl7.
Proof.
  cbv delta [RowC.C6.Allocation.transf_program RowC.C6.Allocation.transf_fundef
             RowC.C6.Allocation.transf_function RowC.C6.Allocation.check_function
             RowC.C6.Allocation.analyze RowC.C6.Allocation.DS.fixpoint_allnodes
             RowC.C6.Allocation.DS.DS.fixpoint_allnodes RowC.C6.Allocation.DS.DS.fixpoint_from
             RowC.C6.RTLtyping.type_function compcert.backend.RTLtyping.type_function
             compcert.backend.RTLtyping.S.solve] beta.
  repeat rewrite primiter_iterate_eq.
  rewrite <- (iter_unfold _ _ compcert.backend.RTLtyping.S.solve_constraints_F
                compcert.backend.RTLtyping.S.solve_constraints rtltyping_solve_constraints_eqn 1000).
  vm_compute. reflexivity.
Qed.

Print Assumptions passC7_eq.
