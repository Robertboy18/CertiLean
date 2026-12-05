(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/measure/CountedLoopC.v (a measurement driver, compiled in fail mode
   by ../check-asmbridge.sh): CompCert's
   CountedLoop.up (lib/Iteration.v:351-358) is up_rec, a Fixpoint structural on an Acc proof, started at
   Zwf_up_well_founded (Stdlib Zwf, opaque) and stepped by Acc_inv with up_aux (opaque).  The stock
   ValueDomain's inval_after and inval_before (backend/ValueDomain.v:3657-3667) are CountedLoop.up, and
   ablock_store calls them, so ValueAnalysis's transfer of a store reaches the opaque proof.  This file shows
   (1) that the VM does not reduce CountedLoop.up at a closed range, (2) a computing copy, structural on
   nat, and (3) its equation with CountedLoop.up, proved from CountedLoop.unroll_up.  A diagnostic. *)
From Stdlib Require Import ZArith List Lia String.
From compcert Require Import Coqlib.
From compcert Require Iteration ValueDomain.
From Stdlib Require FunctionalExtensionality.
Import ListNotations.

Section UP.
Context {A : Type} (f : Z -> A -> A).

Fixpoint countedloop_up_n (n : nat) (lo : Z) (a : A) : A :=
  match n with
  | O => a
  | S n' => countedloop_up_n n' (Z.succ lo) (f lo a)
  end.

Definition countedloop_up_c (lo hi : Z) (a : A) : A :=
  countedloop_up_n (Z.to_nat (hi - lo)) lo a.

Lemma countedloop_up_n_eq :
  forall n lo hi a, Z.to_nat (hi - lo) = n -> Iteration.CountedLoop.up f lo hi a = countedloop_up_n n lo a.
Proof.
  induction n as [| n IH]; intros lo hi a E; rewrite Iteration.CountedLoop.unroll_up; cbn [countedloop_up_n].
  - destruct (zlt lo hi) as [L | L]; [exfalso; lia | reflexivity].
  - destruct (zlt lo hi) as [L | L]; [| exfalso; lia]. apply IH. lia.
Qed.

Lemma countedloop_up_eq :
  forall lo hi a, Iteration.CountedLoop.up f lo hi a = countedloop_up_c lo hi a.
Proof. intros. unfold countedloop_up_c. apply countedloop_up_n_eq. reflexivity. Qed.
End UP.

(** The equation as one of functions at each type, for [rewrite] of the closed constant under the
    binders of ValueAnalysis's transfer (UGH3c). Uses functional extensionality (a diagnostic). *)
Lemma countedloop_up_fun_eq (A : Type) : @Iteration.CountedLoop.up A = @countedloop_up_c A.
Proof.
  apply FunctionalExtensionality.functional_extensionality; intros f.
  apply FunctionalExtensionality.functional_extensionality; intros lo.
  apply FunctionalExtensionality.functional_extensionality; intros hi.
  apply FunctionalExtensionality.functional_extensionality; intros a.
  apply countedloop_up_eq.
Qed.

Check ("UGCL stock CountedLoop.up at [0, 3)")%string.
Time Eval vm_compute in Iteration.CountedLoop.up (fun i c => i :: c) 0%Z 3%Z (@nil Z).
Check ("UGCL the copy at [0, 3)")%string.
Time Eval vm_compute in countedloop_up_c (fun i c => i :: c) 0%Z 3%Z (@nil Z).
Check ("UGCL stock ValueDomain.inval_after 0 8 at the empty tree")%string.
Time Eval vm_compute in ValueDomain.inval_after 0%Z 8%Z (Maps.ZTree.empty ValueDomain.acontent).
Print Assumptions countedloop_up_eq.
Print Assumptions countedloop_up_fun_eq.
