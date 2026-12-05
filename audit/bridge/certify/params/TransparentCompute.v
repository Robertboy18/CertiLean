(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/TransparentCompute.v: the transparent copy
   of Kildall.v:938's Backward_Dataflow_Solver (functorize.py transparent, TKildall.v) computes, at
   Allocation's lattice: on a one-node graph its fixpoint_allnodes is [Some], by vm_compute after
   AccIter.v's equation for PrimIter.iterate (Kildall.v's forward solver runs PrimIter.iterate,
   lib/Iteration.v:158, at an opaque Acc proof). *)
From compcert Require Import Coqlib Maps Lattice Kildall.
From compcert Require Allocation.
From LeanCodegenParams Require TKildall.
From LeanCodegenParams Require Import AccIter.

Module TDS := TKildall.Backward_Dataflow_Solver Allocation.LEq NodeSetBackward.

Example tds_computes :
  match TDS.fixpoint_allnodes (PTree.set 1%positive tt (PTree.empty unit)) (fun _ => nil)
          (fun _ x => x) with Some _ => True | None => False end.
Proof.
  cbv delta [TDS.fixpoint_allnodes TDS.DS.fixpoint_allnodes TDS.DS.fixpoint_from] beta.
  repeat rewrite primiter_iterate_eq.
  first [ time (vm_compute; exact I) | idtac "TransparentCompute: tds_computes does not compute"; fail 1 ].
Qed.

Print Assumptions tds_computes.
