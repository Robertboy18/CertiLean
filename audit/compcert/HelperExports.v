(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1: the debug wrapper of CompCert's SimplLocals

  [SimplLocals.transf_function] puts [SimplLocals.add_debug_params] around each body: under
  [-g] ([Compopts.debug tt = true], a CompCert Parameter) one [Sdebug_temp] annotation per
  parameter, and otherwise none.  [debug_ok_simpl] proves [HelperBodies.debug_ok] for it in
  both cases, so the theorems of HelperBodies.v hold at the bodies that SimplLocals gives,
  with or without [-g].  [sset_debug_l2i] proves [HelperBodies.sets_l2i] for the
  assignment [Sset_debug] that SimplLocals makes of [sz = lean_align(sz, 8)] in
  [lean_alloc_small_object], with and without [-g], and [sset_debug_ptr] proves
  [HelperBodies.sets_ptr] for its assignments [mem = mi_malloc(sz)] and
  [o = (lean_object * )mem] of a pointer to a pointer-typed temporary.
  audit/compcert/helper_exports.sh checks that each body of
  HelperBodies.v is, at [SimplLocals.add_debug_params], SimplLocals' output on ccomp's export
  of the helper. *)
From compcert Require Import Coqlib Maps Integers Values Memory Events Globalenvs Smallstep
  Ctypes Cop Clight Clightdefs SimplLocals.
Require Import Bridge.HelperBodies.

Lemma debug_ok_simpl: forall ge, debug_ok ge SimplLocals.add_debug_params.
Proof.
  intros ge f ps s k e le m P. unfold SimplLocals.add_debug_params.
  destruct (Compopts.debug tt); [|apply star_refl].
  induction ps as [|[id ty] ps IH]; simpl; [apply star_refl|].
  destruct (P id ty (or_introl eq_refl)) as (v & v' & L & C).
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0); [eapply step_builtin with (optid := None) | | reflexivity].
  - econstructor; [constructor; exact L | exact C | constructor].
  - constructor.
  - eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
    apply IH. intros id' ty' I. apply P. right. exact I.
Qed.

(** [HelperBodies.sets_l2i] at SimplLocals' [Sset_debug sz tuint (Etempvar t1 tulong)], the
    assignment of the aligned size in [lean_alloc_small_object], with and without [-g]. *)
Lemma sset_debug_l2i: forall ge sz t1,
  sets_l2i ge (SimplLocals.Sset_debug sz tuint (Etempvar t1 tulong)) sz t1.
Proof.
  intros ge sz t1 f k le m x L. unfold SimplLocals.Sset_debug, SimplLocals.make_cast. simpl.
  destruct (Compopts.debug tt).
  - eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0);
      [apply step_set; econstructor; [constructor; exact L | reflexivity] | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0); [eapply step_builtin with (optid := None) | | reflexivity].
    + econstructor; [constructor; apply PTree.gss | reflexivity | constructor].
    + constructor.
    + apply star_refl.
  - apply star_one. apply step_set. econstructor; [constructor; exact L | reflexivity].
Qed.

(** [HelperBodies.sets_ptr] at SimplLocals' [Sset_debug id ty a] for a pointer type [ty] and a
    pointer-typed [a] (the cast is then no cast), with and without [-g]. *)
Lemma sset_debug_ptr: forall ge id t att a t' att',
  typeof a = Tpointer t' att' ->
  sets_ptr ge (SimplLocals.Sset_debug id (Tpointer t att) a) id a.
Proof.
  intros ge id t att a t' att' T f k le m b ofs E.
  unfold SimplLocals.Sset_debug, SimplLocals.make_cast. rewrite T. simpl.
  destruct (Compopts.debug tt).
  - eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0); [apply step_set; exact E | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
    eapply star_step with (t1 := E0) (t2 := E0); [eapply step_builtin with (optid := None) | | reflexivity].
    + econstructor; [constructor; apply PTree.gss | reflexivity | constructor].
    + constructor.
    + apply star_refl.
  - apply star_one. apply step_set. exact E.
Qed.
