(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Events.v's properties do not give zero offsets

  PermExt.v's [ext_zero_over ES IA] (every external function of the family [ES] and every inline
  assembly of the family [IA] maps injected arguments and memories under a zero-offset injection
  to an injected result under a zero-offset injection) is the premise that PermAsm.v
  needs of CompCert's two Parameter families [external_functions_sem] and
  [inline_assembly_sem], through [extcall_zero_delta_of_over].  This file settles whether it
  follows from Events.v's [extcall_properties] at every member of the families
  ([ext_props_over ES IA], the statement of Events.v's [external_functions_properties] and
  [inline_assembly_properties]): it does NOT.
  - [nb_sem]: allocate an empty block [b] ([Mem.alloc m 0 0]) and return the pointer to [b] at
    offset [Zpos b], so the result's offset is the new block's number;
  - [nb_sem_ok]: [nb_sem] has [extcall_properties] at [malloc]'s signature (its [ec_mem_inject]
    maps the new block of the source memory to the new block of the target memory at the offset
    that turns the one block number into the other, by Memory.v's [alloc_left_mapped_inject]);
  - [nb_sem_not_ext_zero]: [nb_sem] fails [ext_zero]: from the empty memory, injected into a
    memory with one block, the source call returns block 1 at offset 1 and the target call
    block 2 at offset 2, so the result injection maps block 1 to block 2 at a nonzero offset;
  - [ext_zero_over_not_of_properties]: families with [ext_props_over] and not [ext_zero_over]
    ([nb_sem] at [malloc]'s signature at every name, no call elsewhere).
  With PermExt.v's [ext_props_satisfiable] (families with both): [ext_zero_over] is independent
  of [ext_props_over].  The theorem shows that the generic properties do not imply the premise;
  it does not refute [ext_zero_over] at CompCert's own families [external_functions_sem] and
  [inline_assembly_sem] (Parameters of Events.v, of which Events.v states only the two property
  axioms; families with and families without [ext_zero_over] meet those): that premise stays
  OPEN.  Scope: one witness family (an independence result), not a fact about every family.  No
  premise beyond those stated; no axiom of Events.v ([external_functions_properties],
  [inline_assembly_properties]) is used. *)
From Stdlib Require Import String.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Builtins Events.
Require Import Bridge.PermExt.

(** Allocate an empty block [b] and return the pointer to [b] at offset [Zpos b]. *)
Inductive nb_sem (ge : Senv.t) : list val -> mem -> trace -> val -> mem -> Prop :=
  | nb_sem_intro vargs m m' b :
      Mem.alloc m 0 0 = (m', b) ->
      nb_sem ge vargs m E0 (Vptr b (Ptrofs.repr (Zpos b))) m'.

Lemma nb_sem_inv ge vargs m t v m' :
  nb_sem ge vargs m t v m' ->
  exists b, Mem.alloc m 0 0 = (m', b) /\ t = E0 /\ v = Vptr b (Ptrofs.repr (Zpos b)).
Proof.
  intros H. destruct H as [vargs0 m0 m0' b A]. exists b. split; [exact A | split; reflexivity].
Qed.

(** The offset that turns the pointer to [b1] at offset [Zpos b1] into the pointer to [b2] at
    offset [Zpos b2]. *)
Definition nb_delta (b1 b2 : block) : Z :=
  Ptrofs.unsigned (Ptrofs.sub (Ptrofs.repr (Zpos b2)) (Ptrofs.repr (Zpos b1))).

Lemma nb_offset b1 b2 :
  Ptrofs.repr (Zpos b2) = Ptrofs.add (Ptrofs.repr (Zpos b1)) (Ptrofs.repr (nb_delta b1 b2)).
Proof.
  unfold nb_delta.
  rewrite Ptrofs.repr_unsigned, Ptrofs.sub_add_opp, Ptrofs.add_permut, Ptrofs.add_neg_zero,
    Ptrofs.add_zero; reflexivity.
Qed.

Lemma nb_sem_ok : extcall_properties nb_sem (ef_sig EF_malloc).
Proof.
  constructor.
  - (* well typed *)
    intros ge vargs m1 t vres m2 H. apply nb_sem_inv in H. destruct H as (b & _ & _ & ->).
    exact I.
  - (* symbols preserved *)
    intros ge1 ge2 vargs m1 t vres m2 _ H. destruct H as [vargs0 m0 m0' b A].
    exact (nb_sem_intro ge2 vargs0 m0 m0' b A).
  - (* valid block *)
    intros ge vargs m1 t vres m2 b H V. apply nb_sem_inv in H. destruct H as (b0 & A & _ & _).
    eapply Mem.valid_block_alloc; eauto.
  - (* max perm *)
    intros ge vargs m1 t vres m2 b ofs p H V P. apply nb_sem_inv in H.
    destruct H as (b0 & A & _ & _).
    eapply Mem.perm_alloc_4; eauto.
    apply Mem.valid_not_valid_diff with m1; [exact V | eapply Mem.fresh_block_alloc; eauto].
  - (* readonly *)
    intros ge vargs m1 t vres m2 b ofs n bytes H V LB _. apply nb_sem_inv in H.
    destruct H as (b0 & A & _ & _).
    rewrite <- LB. symmetry. eapply Mem.loadbytes_alloc_unchanged; eauto.
  - (* mem extends *)
    intros ge vargs m1 t vres m2 m1' vargs' H EXT _. apply nb_sem_inv in H.
    destruct H as (b & A & -> & ->).
    destruct (Mem.alloc_extends m1 m1' 0 0 b m2 0 0 EXT A (Z.le_refl 0) (Z.le_refl 0))
      as (m2' & A' & EXT').
    exists (Vptr b (Ptrofs.repr (Zpos b))), m2'.
    split; [exact (nb_sem_intro ge vargs' m1' m2' b A')|].
    split; [apply Val.lessdef_refl|].
    split; [exact EXT'|].
    eapply Mem.alloc_unchanged_on; eauto.
  - (* mem inject *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H INJ _. apply nb_sem_inv in H.
    destruct H as (b1 & A1 & -> & ->).
    destruct (Mem.alloc m1' 0 0) as [m2' b2] eqn:A2.
    assert (INJ' : Mem.inject f m1 m2') by (eapply Mem.alloc_right_inject; eauto).
    assert (V2 : Mem.valid_block m2' b2) by (eapply Mem.valid_new_block; eauto).
    assert (R1 : 0 <= nb_delta b1 b2 <= Ptrofs.max_unsigned)
      by (unfold nb_delta; apply Ptrofs.unsigned_range_2).
    assert (R2 : nb_delta b1 b2 = 0 \/ 0 <= 0) by (right; lia).
    assert (R3 : forall ofs k p, Mem.perm m2' b2 ofs k p ->
                 nb_delta b1 b2 = 0 \/ 0 <= ofs < Ptrofs.max_unsigned).
    { intros ofs k p P. pose proof (Mem.perm_alloc_3 _ _ _ _ _ A2 _ _ _ P). lia. }
    assert (R4 : forall ofs k p, 0 <= ofs < 0 -> Mem.perm m2' b2 (ofs + nb_delta b1 b2) k p)
      by (intros; lia).
    assert (AL : Mem.inj_offset_aligned (nb_delta b1 b2) (0 - 0)).
    { unfold Mem.inj_offset_aligned, min_safe_alignment.
      destruct (zlt (0 - 0) 2); [apply Z.divide_1_l | lia]. }
    assert (SEP : forall b delta' ofs k p, f b = Some (b2, delta') -> Mem.perm m1 b ofs k p ->
                  0 + nb_delta b1 b2 <= ofs + delta' < 0 + nb_delta b1 b2 -> False)
      by (intros; lia).
    destruct (Mem.alloc_left_mapped_inject f m1 m2' 0 0 m2 b1 b2 (nb_delta b1 b2) INJ' A1 V2
                R1 R2 R3 R4 AL SEP) as (f' & J & INC & F1 & F2).
    exists f', (Vptr b2 (Ptrofs.repr (Zpos b2))), m2'.
    split; [exact (nb_sem_intro ge2 vargs' m1' m2' b2 A2)|].
    split; [econstructor; [exact F1 | apply nb_offset]|].
    split; [exact J|].
    split; [eapply Mem.alloc_unchanged_on; eauto|].
    split; [eapply Mem.alloc_unchanged_on; eauto|].
    split; [exact INC|].
    intros b b' d FB F'B. destruct (eq_block b b1) as [->|N].
    + rewrite F1 in F'B. injection F'B as <- _.
      split; [eapply Mem.fresh_block_alloc; eauto | eapply Mem.fresh_block_alloc; eauto].
    + rewrite (F2 b N) in F'B. congruence.
  - (* trace length *)
    intros ge vargs m t vres m' H. apply nb_sem_inv in H. destruct H as (b & _ & -> & _).
    simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 H MT. apply nb_sem_inv in H.
    destruct H as (b & A & -> & ->).
    inv MT. exists (Vptr b (Ptrofs.repr (Zpos b))), m1. exact (nb_sem_intro ge vargs m m1 b A).
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2 H1 H2.
    apply nb_sem_inv in H1. destruct H1 as (b & A & -> & ->).
    apply nb_sem_inv in H2. destruct H2 as (b' & A' & -> & ->).
    rewrite A in A'. injection A' as <- <-.
    split; [constructor | intros _; split; reflexivity].
Qed.

(** [nb_sem] fails [ext_zero]: from [Mem.empty], injected (no block mapped) into a memory with
    one block, the source call returns block 1 at offset 1 and the target call block 2 at
    offset 2; a result injection with zero offsets would need offset 2 = offset 1. *)
Lemma nb_sem_not_ext_zero : ~ ext_zero nb_sem.
Proof.
  intros EZ.
  pose (ge := @Genv.to_senv unit unit (@Genv.empty_genv unit unit nil)).
  destruct (Mem.alloc Mem.empty 0 0) as [m1 b1] eqn:A1.
  destruct (Mem.alloc m1 0 0) as [m2 b2] eqn:A2.
  assert (B1 : b1 = 1%positive)
    by (rewrite (Mem.alloc_result _ _ _ _ _ A1); exact Mem.nextblock_empty).
  assert (B2 : b2 = 2%positive).
  { rewrite (Mem.alloc_result _ _ _ _ _ A2), (Mem.nextblock_alloc _ _ _ _ _ A1),
      Mem.nextblock_empty; reflexivity. }
  assert (FN : forall b, Mem.flat_inj 1%positive b = None).
  { intros b. unfold Mem.flat_inj. destruct (plt b 1%positive) as [L|_]; [|reflexivity].
    exfalso. exact (Pos.nlt_1_r b L). }
  assert (INJ : Mem.inject (Mem.flat_inj 1%positive) Mem.empty m1).
  { eapply Mem.alloc_right_inject; [|exact A1].
    pose proof (Mem.neutral_inject Mem.empty (Mem.empty_inject_neutral _)) as N.
    rewrite Mem.nextblock_empty in N. exact N. }
  assert (SI : symbols_inject (Mem.flat_inj 1%positive) ge ge).
  { unfold symbols_inject. split; [intros id; reflexivity|].
    split; [intros id b b' d F; rewrite FN in F; discriminate|].
    split; [|intros b b' d F; rewrite FN in F; discriminate].
    intros id b _ F. assert (E : Senv.find_symbol ge id = None) by reflexivity. congruence. }
  assert (ZD : zero_delta (Mem.flat_inj 1%positive)).
  { intros b b' d F. rewrite FN in F. discriminate. }
  assert (CALL : nb_sem ge nil Mem.empty E0 (Vptr b1 (Ptrofs.repr (Zpos b1))) m1)
    by exact (nb_sem_intro ge nil Mem.empty m1 b1 A1).
  destruct (EZ ge ge nil Mem.empty E0 _ m1 (Mem.flat_inj 1%positive) m1 nil SI CALL INJ
              (Val.inject_list_nil _) ZD) as (f' & vres' & m2' & C' & VI & _ & _ & _ & ZD').
  apply nb_sem_inv in C'. destruct C' as (b2' & A2' & _ & ->).
  rewrite A2 in A2'. injection A2' as _ <-.
  assert (D : exists d, f' b1 = Some (b2, d) /\
                Ptrofs.repr (Zpos b2) = Ptrofs.add (Ptrofs.repr (Zpos b1)) (Ptrofs.repr d)).
  { inversion VI; subst; eauto. }
  destruct D as (d & F' & E).
  rewrite (ZD' _ _ _ F') in E. subst b1 b2.
  apply (f_equal Ptrofs.unsigned) in E. vm_compute in E. congruence.
Qed.

(** [nb_sem] at [malloc]'s signature, no call at every other signature. *)
Definition nb_family (name : string) (sg : signature) : extcall_sem :=
  if signature_eq sg (ef_sig EF_malloc) then nb_sem else no_call.

Lemma nb_family_ok name sg : extcall_properties (nb_family name sg) sg.
Proof.
  unfold nb_family. destruct (signature_eq sg (ef_sig EF_malloc)) as [E|E].
  - subst sg. exact nb_sem_ok.
  - apply no_call_ok.
Qed.

(** [ext_zero_over] does not follow from [ext_props_over]: families with Events.v's
    [extcall_properties] at every name and signature (the statement of CompCert's
    [external_functions_properties] and [inline_assembly_properties]) and not [ext_zero_over].
    It does not refute [ext_zero_over] at CompCert's families. *)
Theorem ext_zero_over_not_of_properties : exists ES IA : string -> signature -> extcall_sem,
  ext_props_over ES IA /\ ~ ext_zero_over ES IA.
Proof.
  exists nb_family, (fun _ _ => no_call).
  split; [split; [exact nb_family_ok | intros txt sg; apply no_call_ok]|].
  intros [EZ _]. apply nb_sem_not_ext_zero.
  specialize (EZ EmptyString (ef_sig EF_malloc)). unfold nb_family in EZ.
  destruct (signature_eq (ef_sig EF_malloc) (ef_sig EF_malloc)) as [_|N]; [exact EZ|].
  exfalso. apply N. reflexivity.
Qed.
