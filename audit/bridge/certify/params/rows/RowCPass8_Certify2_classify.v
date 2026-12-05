(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowCPass8_Certify2_classify.v:
   the pass equations at Make(Row) = Endpoint_Certify2_classify.RowC (CompCertP7.Make Row),
   with RowVal_Certify2_classify's closed values:
   Make(Row) at the row Certify2_classifyWrap, one program: pass 8, Branch tunneling (chunk 6's
   Tunneling), sends [ltl7] to [ltl8]. Two obstacles to vm_compute, each removed by a proved rewrite:
   - record_conds (Tunneling.v:122) is a Function by measure with an opaque termination proof: it is
     rewritten to its 1000-th unfolding (IterUnfold.iter_unfold from record_conds_equation). This step
     stands in for WfFunction.wf_value at record_conds' closed argument (Tunneling.v:155): the same fact
     (record_conds equals its unfoldings), used before vm_compute instead of after it.
   - U.repr is a Fix on the union-find record's well-foundedness proof, and TUnionFind's U.empty and
     U.identify hold opaque proofs (wf_empty, identify_wf): every such record is rewritten to the same
     record with its proof behind Acc_intro_generator 30 ([uf_regen], [identify_regen], from
     IterUnfold.well_founded_irrel), whose Acc_intro layers the VM unfolds.
   Then vm_compute. *)
From Stdlib Require Import ZArith List Bool String Recdef FunctionalExtensionality.
From compcert Require Import Coqlib Maps Errors AST.
From compcert Require LTL.
From LeanCodegenParams Require Import IterUnfold RowVal_Certify2_classify.
From LeanCodegenParams Require Import Endpoint_Certify2_classify RowCVal_Certify2_classify.

Lemma record_conds_eqnC : forall cu,
  RowC.C6.Tunneling.record_conds cu = RowC.C6.Tunneling.record_conds_F RowC.C6.Tunneling.record_conds cu.
Proof.
  intro cu.
  first [ exact (RowC.C6.Tunneling.record_conds_equation cu)
        | (rewrite RowC.C6.Tunneling.record_conds_equation; reflexivity) ].
Qed.

(** A union-find record equals the same record with its well-foundedness proof behind
    Acc_intro_generator 30. *)
Lemma uf_regenC : forall uf : RowC.C6.Tunneling.U.t,
  uf = RowC.C6.Tunneling.U.mk (RowC.C6.Tunneling.U.m uf)
                            (@Acc_intro_generator _ _ 30 (RowC.C6.Tunneling.U.mwf uf)).
Proof.
  intros [m w].
  exact (f_equal (RowC.C6.Tunneling.U.mk m) (well_founded_irrel _ _ w (@Acc_intro_generator _ _ 30 w))).
Qed.

(** U.identify (TUnionFind.v:203) equals the function that rebuilds its result that way. *)
Lemma identify_regenC :
  RowC.C6.Tunneling.U.identify =
  (fun uf a b H N =>
     let r := RowC.C6.Tunneling.U.identify uf a b H N in
     RowC.C6.Tunneling.U.mk (RowC.C6.Tunneling.U.m r) (@Acc_intro_generator _ _ 30 (RowC.C6.Tunneling.U.mwf r))).
Proof.
  apply functional_extensionality_dep; intro uf.
  apply functional_extensionality_dep; intro a.
  apply functional_extensionality_dep; intro b.
  apply functional_extensionality_dep; intro H.
  apply functional_extensionality_dep; intro N.
  exact (uf_regenC (RowC.C6.Tunneling.U.identify uf a b H N)).
Qed.

Theorem passC8_eq : RowC.C6.Tunneling.tunnel_program ltl7 = ltl8.
Proof.
  cbv delta [RowC.C6.Tunneling.tunnel_program RowC.C6.Tunneling.tunnel_fundef
             RowC.C6.Tunneling.tunnel_function RowC.C6.Tunneling.record_gotos] beta.
  rewrite <- (iter_unfold _ _ RowC.C6.Tunneling.record_conds_F RowC.C6.Tunneling.record_conds record_conds_eqnC 1000).
  cbv delta [RowC.C6.Tunneling.record_conds_F RowC.C6.Tunneling.record_conds_1
             RowC.C6.Tunneling.record_cond RowC.C6.Tunneling.record_branches
             RowC.C6.Tunneling.record_branch RowC.C6.Tunneling.U.union] beta.
  rewrite identify_regenC.
  rewrite (uf_regenC RowC.C6.Tunneling.U.empty).
  vm_compute. reflexivity.
Qed.

Print Assumptions passC8_eq.
