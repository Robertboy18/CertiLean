(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Regression: a weaker external-call premise of T3 is false

  [weak_inject] is a weaker form of the external-call premise (its body is named [weak_at]).
  It asks of the injection [f] only that a block that
  carries a symbol go to the block of that symbol in the target, with the same public flag and
  volatility; CompCert's [Events.symbols_inject] (common/Events.v:450) also asks displacement 0
  on such blocks and that every public symbol be mapped.  Two counterexamples, each an actual
  injection of two actual memories:

  - [annot_counter]: the public symbol [g] at block 1 of a source
    memory of size 8, mapped to block 1 of a target memory of size 16 at displacement 8.  The
    annotation [EF_annot_val _ _ Tptr] of [Vptr 1 0] emits [EVptr_global g 0] in the source;
    the argument injects to [Vptr 1 8], at which the target can only emit [EVptr_global g 8]
    (Events.v:279, :1325).
  - [vload_counter]: displacement 0.  A volatile global [v] at block 1, mapped
    to block 1, and a public global [g] at block 2, unmapped and valid.  The volatile load of
    [v] at chunk [Mptr] whose event carries [EVptr_global g 0] returns [Vptr 2 0] in the
    source; the target's load returns the same pointer, and no injection that extends [f] and
    is separated from [f] on the valid blocks (as the conclusion asks) maps block 2.

  Each also proves [~ Events.symbols_inject f ge ge] for its injection: the repaired premise
  (rocq/InjectCall.v, [inject_at]) excludes both.  [weak_inject_false]: the old statement is
  false (every theorem over it would be vacuous). *)

From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events.

(** The body of the weak premise. *)
Definition weak_at ef (ge1 ge2 : Senv.t) f vargs m1 t vres m1' m2 vargs' : Prop :=
    (forall id b1 b2 d, f b1 = Some (b2, d) -> Senv.find_symbol ge1 id = Some b1 ->
       Senv.find_symbol ge2 id = Some b2 /\ Senv.public_symbol ge2 id = Senv.public_symbol ge1 id) ->
    (forall b1 b2 d, f b1 = Some (b2, d) -> Senv.block_is_volatile ge2 b2 = Senv.block_is_volatile ge1 b1) ->
    Events.external_call ef ge1 vargs m1 t vres m1' ->
    Mem.inject f m1 m2 -> Val.inject_list f vargs vargs' ->
    exists f' vres' m2', Events.external_call ef ge2 vargs' m2 t vres' m2' /\
      Val.inject f' vres vres' /\ Mem.inject f' m1' m2' /\ inject_incr f f' /\
      Mem.unchanged_on (Events.loc_unmapped f) m1 m1' /\
      Mem.unchanged_on (Events.loc_out_of_reach f m1) m2 m2' /\ Events.inject_separated f f' m1 m2.

(** The weak premise. *)
Definition weak_inject : Prop :=
  forall ef (ge1 ge2 : Senv.t) f vargs m1 t vres m1' m2 vargs',
  weak_at ef ge1 ge2 f vargs m1 t vres m1' m2 vargs'.

(** A writable global of 8 bytes, volatile or not. *)
Definition var8 (vol : bool) : globvar unit :=
  {| gvar_info := tt; gvar_init := Init_space 8 :: nil; gvar_readonly := false; gvar_volatile := vol |}.

(** The first program: the public global [1] at block 1. *)
Definition prog1 : AST.program unit unit :=
  {| prog_defs := (1%positive, Gvar (var8 false)) :: nil; prog_public := 1%positive :: nil;
     prog_main := 1%positive |}.

(** The second: the public volatile global [1] at block 1, the public global [2] at block 2. *)
Definition prog2 : AST.program unit unit :=
  {| prog_defs := (1%positive, Gvar (var8 true)) :: (2%positive, Gvar (var8 false)) :: nil;
     prog_public := 1%positive :: 2%positive :: nil; prog_main := 1%positive |}.

Definition ge1 : Senv.t := Genv.to_senv (Genv.globalenv prog1).
Definition ge2 : Senv.t := Genv.to_senv (Genv.globalenv prog2).

Lemma flat_empty b : Mem.flat_inj (Mem.nextblock Mem.empty) b = None.
Proof.
  unfold Mem.flat_inj. destruct (plt b (Mem.nextblock Mem.empty)) as [P|]; [|reflexivity].
  exfalso. exact (Pos.nlt_1_r b P).
Qed.

Lemma base_inject : Mem.inject (Mem.flat_inj (Mem.nextblock Mem.empty)) Mem.empty Mem.empty.
Proof. exact (Mem.neutral_inject Mem.empty (Mem.empty_inject_neutral _)). Qed.

Lemma max8 : 16 < Ptrofs.max_unsigned.
Proof. unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize,
  Wordsize_Ptrofs.wordsize. destruct Archi.ptr64; cbn; lia. Qed.

Lemma load_mptr b o : Val.load_result Mptr (Vptr b o) = Vptr b o.
Proof. unfold Mptr, Val.load_result. destruct Archi.ptr64; reflexivity. Qed.

(** Two memories of one block each, of sizes 8 and 16, and an injection of the first into the
    second at displacement 8, unmapped elsewhere. *)
Lemma mem1 : exists f m1 m2, Mem.inject f m1 m2 /\ f 1%positive = Some (1%positive, 8) /\
  forall b, b <> 1%positive -> f b = None.
Proof.
  destruct (Mem.alloc Mem.empty 0 16) as [m2 b2] eqn:A2.
  destruct (Mem.alloc Mem.empty 0 8) as [m1 b1] eqn:A1.
  pose proof (Mem.alloc_result _ _ _ _ _ A1) as B1. pose proof (Mem.alloc_result _ _ _ _ _ A2) as B2.
  cbn in B1, B2. subst b1 b2.
  pose proof (Mem.alloc_right_inject _ _ _ _ _ _ _ base_inject A2) as I0.
  pose proof max8 as M.
  edestruct (Mem.alloc_left_mapped_inject _ _ _ _ _ _ _ 1%positive 8 I0 A1) as (f & I & _ & F1 & F2).
  - eapply Mem.valid_new_block; eauto.
  - lia.
  - right; lia.
  - intros ofs k p P. right. apply (Mem.perm_alloc_3 _ _ _ _ _ A2) in P. lia.
  - intros ofs k p R. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto; lia | constructor].
  - exists 1; reflexivity.
  - intros b d ofs k p F. rewrite flat_empty in F. discriminate.
  - exists f, m1, m2. split; [exact I | split; [exact F1 |]].
    intros b N. rewrite (F2 b N). apply flat_empty.
Qed.

(** Counterexample 1: [EF_annot_val] at displacement 8. *)
Theorem annot_counter : exists f m1 m2,
  Mem.inject f m1 m2 /\ f 1%positive = Some (1%positive, 8) /\
  ~ weak_at (EF_annot_val 1%positive EmptyString Tptr) ge1 ge1 f (Vptr 1%positive Ptrofs.zero :: nil) m1
      (Event_annot EmptyString (EVptr_global 1%positive Ptrofs.zero :: nil) :: E0)
      (Vptr 1%positive Ptrofs.zero) m1 m2
      (Vptr 1%positive (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)) :: nil) /\
  ~ symbols_inject f ge1 ge1.
Proof.
  destruct mem1 as (f & m1 & m2 & I & F1 & F2).
  assert (Fb : forall b1 b2 d, f b1 = Some (b2, d) -> b1 = 1%positive /\ b2 = 1%positive /\ d = 8).
  { intros b1 b2 d E. destruct (peq b1 1%positive) as [->|N];
      [rewrite F1 in E; inv E; auto | rewrite (F2 _ N) in E; discriminate]. }
  assert (Pg : Senv.public_symbol ge1 1%positive = true) by reflexivity.
  assert (Sg : Senv.find_symbol ge1 1%positive = Some 1%positive) by reflexivity.
  exists f, m1, m2. split; [exact I | split; [exact F1 | split]].
  - intros W. edestruct W as (f' & v' & m2' & C & _).
    + intros id b1 b2 d E S. destruct (Fb _ _ _ E) as (-> & -> & _). auto.
    + intros b1 b2 d E. destruct (Fb _ _ _ E) as (-> & -> & _). reflexivity.
    + constructor. constructor; assumption.
    + exact I.
    + constructor; [econstructor; [exact F1 | reflexivity] | constructor].
    + inv C. match goal with H : eventval_match _ _ _ _ |- _ => inv H end.
  - intros (_ & S & _). destruct (S _ _ _ _ F1 Sg) as [D _]. discriminate.
Qed.

(** Two memories, an injection of block 1 into block 1 at displacement 0, and block 2 valid in
    the first and unmapped. *)
Lemma mem2 : exists f m1 m2, Mem.inject f m1 m2 /\ f 1%positive = Some (1%positive, 0) /\
  (forall b, b <> 1%positive -> f b = None) /\ Mem.valid_block m1 2%positive.
Proof.
  destruct (Mem.alloc Mem.empty 0 8) as [m1a b1] eqn:A1.
  edestruct (Mem.alloc_parallel_inject _ _ _ 0 8 _ _ 0 8 base_inject A1) as (f1 & m2 & b2 & A2 & I1 & _ & F1 & G1);
    [lia|lia|].
  destruct (Mem.alloc m1a 0 8) as [m1 b3] eqn:A3.
  edestruct (Mem.alloc_left_unmapped_inject _ _ _ _ _ _ _ I1 A3) as (f & I & _ & F3 & G3).
  pose proof (Mem.alloc_result _ _ _ _ _ A1) as B1. pose proof (Mem.alloc_result _ _ _ _ _ A2) as B2.
  pose proof (Mem.alloc_result _ _ _ _ _ A3) as B3. rewrite (Mem.nextblock_alloc _ _ _ _ _ A1) in B3.
  cbn in B1, B2, B3. subst b1 b2 b3.
  exists f, m1, m2. split; [exact I | split; [| split]].
  - rewrite (G3 1%positive) by discriminate. exact F1.
  - intros b N. destruct (peq b 2%positive) as [->|N2]; [exact F3|].
    rewrite (G3 b N2), (G1 b N). apply flat_empty.
  - eapply Mem.valid_new_block; eauto.
Qed.

(** Counterexample 2: a volatile load of [Mptr] at displacement 0 whose event carries a
    pointer to the unmapped public global at block 2. *)
Theorem vload_counter : exists f m1 m2,
  Mem.inject f m1 m2 /\ f 1%positive = Some (1%positive, 0) /\ f 2%positive = None /\
  ~ weak_at (EF_vload Mptr) ge2 ge2 f (Vptr 1%positive Ptrofs.zero :: nil) m1
      (Event_vload Mptr 1%positive Ptrofs.zero (EVptr_global 2%positive Ptrofs.zero) :: nil)
      (Vptr 2%positive Ptrofs.zero) m1 m2
      (Vptr 1%positive (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)) :: nil) /\
  ~ symbols_inject f ge2 ge2.
Proof.
  destruct mem2 as (f & m1 & m2 & I & F1 & F2 & V).
  assert (F2' : f 2%positive = None) by (apply F2; discriminate).
  assert (Fb : forall b1 b2 d, f b1 = Some (b2, d) -> b1 = 1%positive /\ b2 = 1%positive /\ d = 0).
  { intros b1 b2 d E. destruct (peq b1 1%positive) as [->|N];
      [rewrite F1 in E; inv E; auto | rewrite (F2 _ N) in E; discriminate]. }
  assert (Pg : Senv.public_symbol ge2 2%positive = true) by reflexivity.
  assert (Sg : Senv.find_symbol ge2 2%positive = Some 2%positive) by reflexivity.
  assert (Sv : Senv.find_symbol ge2 1%positive = Some 1%positive) by reflexivity.
  assert (Vv : Senv.block_is_volatile ge2 1%positive = true) by reflexivity.
  exists f, m1, m2. split; [exact I | split; [exact F1 | split; [exact F2' | split]]].
  - intros W. edestruct W as (f' & v' & m2' & _ & R & _ & _ & _ & _ & S).
    + intros id b1 b2 d E Sy. destruct (Fb _ _ _ E) as (-> & -> & _). auto.
    + intros b1 b2 d E. destruct (Fb _ _ _ E) as (-> & -> & _). reflexivity.
    + constructor. rewrite <- (load_mptr 2%positive Ptrofs.zero).
      apply volatile_load_vol; [exact Vv | exact Sv |]. rewrite type_of_Mptr. constructor; assumption.
    + exact I.
    + constructor; [econstructor; [exact F1 | reflexivity] | constructor].
    + inv R. match goal with E : f' 2%positive = Some _ |- _ =>
        destruct (S _ _ _ F2' E) as [N _]; exact (N V) end.
  - intros (_ & _ & P & _). destruct (P _ _ Pg Sg) as (b2 & E & _). congruence.
Qed.

(** The weak premise is false. *)
Corollary weak_inject_false : ~ weak_inject.
Proof.
  intros W. destruct annot_counter as (f & m1 & m2 & _ & _ & N & _). apply N, W.
Qed.
