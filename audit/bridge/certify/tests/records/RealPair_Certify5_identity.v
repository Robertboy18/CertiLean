(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* A regression case in Rocq: a REAL recorded pair.  The record
   Certify5_identityWrap.rec.txt (beside this file: ccomp-cert at the recorder, row
   Certify5_identityWrap) has regalloc calls #1 and #3 at two different RTL functions whose entry
   node is 2 for both, with different answers.  OraclesLTL_Certify5_identity.v is the file that
   `record-params.py oracles Certify5_identityWrap.rec.txt Certify5_identity ltl` writes (a build
   artifact).  Here: the recorded [regalloc] gives those two functions their own answers, and no
   function of the entry node alone agrees with it (so a table keyed by the entry node could not hold
   this record). *)
From Stdlib Require Import List.
From compcert Require Import Coqlib Errors AST.
From compcert Require RTL LTL.
From LeanCodegenParams Require Import OraclesLTL_Certify5_identity.
Import Certify5_identity_ltl.

Lemma neq_of_dec {A : Type} (d : forall x y : A, {x = y} + {x <> y}) (x y : A) :
  proj_sumbool (d x y) = false -> x <> y.
Proof. destruct (d x y); [discriminate | auto]. Qed.

(** Calls #1 and #3 of the record (entries 0 and 2 of the table): the same entry node 2,
    different RTL functions, different LTL answers, and [regalloc] gives each its own. *)
Lemma real_pair : exists f g a b,
  nth_error regalloc_answers 0 = Some (f, OK a) /\ nth_error regalloc_answers 2 = Some (g, OK b) /\
  RTL.fn_entrypoint f = 2%positive /\ RTL.fn_entrypoint g = 2%positive /\
  f <> g /\ a <> b /\ regalloc f = OK a /\ regalloc g = OK b.
Proof.
  do 4 eexists.
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [apply (neq_of_dec rtl_function_eq); vm_compute; reflexivity|].
  split; [apply (neq_of_dec ltl_function_eq); vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** No function of the entry node alone is the recorded [regalloc]. *)
Theorem regalloc_not_keyed_by_entry :
  ~ exists h : positive -> res LTL.function, forall f, regalloc f = h (RTL.fn_entrypoint f).
Proof.
  intros [h H]. destruct real_pair as (f & g & a & b & _ & _ & Ef & Eg & _ & Hab & Ra & Rb).
  apply Hab. rewrite (H f), Ef in Ra. rewrite (H g), Eg in Rb. rewrite Ra in Rb. injection Rb; auto.
Qed.
