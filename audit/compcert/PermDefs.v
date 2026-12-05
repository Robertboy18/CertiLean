(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Two programs that differ only in the order of their definitions

  [Linking.link_prog] lists the definitions of a link in [PTree.elements]' order of their names,
  so a renamed link is the renamed program only up to the order of its definitions
  (AsmRenameLink.v's [perm_defs]).  The order fixes the numbers of the global blocks
  ([Genv.globalenv]), so the two programs have the same behavior only through a permutation of
  the global blocks.  This file gives that permutation as a memory injection, at every two
  programs [p] and [q] of every language ([AST.program F V]) whose definitions are a
  permutation of each other, with the same public names, and with no name defined twice:
  - [perm_norepet], [perm_defmap]: [q] defines no name twice either, and the two programs have
    the same definition at every name;
  - [perm_symbol]: a name has a block in one global environment iff it has one in the other;
  - [perm_meminj] (the block of a name in [p] to the block of that name in [q], offset 0, as
    CompCert's Unusedglobproof.v's [init_meminj]), [perm_meminj_eq], [perm_meminj_invert],
    [perm_meminj_def]: the injected blocks hold the same definitions;
  - [perm_symbols_inject]: [perm_meminj] relates the two global environments as CompCert's
    external calls need it ([Events.symbols_inject]); [perm_genv_next]: they have the same next
    block;
  - [perm_init_mem]: when [p] has an initial memory [m], [q] has one, [tm], and [perm_meminj]
    injects [m] into [tm] ([Mem.inject]).
  The proofs of [perm_init_mem]'s parts follow Unusedglobproof.v's section INIT_MEM (every
  definition kept) and use its [Mem_getN_forall2].  Not here: the simulation of [Asm.semantics]
  through the injection, the step that gives the linked program of AsmRenameLink.v's
  [ccomp_link_asm] its behavior. *)
From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Memdata Memory Globalenvs Events.
From compcert Require Unusedglobproof.

(** A permutation of a list with no repetition has no repetition. *)
Lemma norepet_perm {A : Type} (l l' : list A) :
  Permutation l l' -> list_norepet l -> list_norepet l'.
Proof.
  intros P N.
  assert (D : NoDup l) by (clear P; induction N; constructor; auto).
  assert (D' : NoDup l') by (eapply Permutation_NoDup; eauto).
  clear - D'. induction D'; constructor; auto.
Qed.

Section PERM.

Context {F V : Type}.
Variables p q : AST.program F V.
Hypothesis DEFS : Permutation (prog_defs p) (prog_defs q).
Hypothesis PUB : prog_public p = prog_public q.
Hypothesis NOREP : list_norepet (prog_defs_names p).

Let ge := Genv.globalenv p.
Let tge := Genv.globalenv q.

(** [q] defines no name twice. *)
Lemma perm_norepet : list_norepet (prog_defs_names q).
Proof.
  unfold prog_defs_names.
  apply (norepet_perm (map fst (prog_defs p))); [apply Permutation_map; exact DEFS|exact NOREP].
Qed.

(** The two programs have the same definition at every name. *)
Lemma perm_defmap id : (prog_defmap p) ! id = (prog_defmap q) ! id.
Proof.
  destruct ((prog_defmap p) ! id) as [d|] eqn:E.
  - symmetry. apply prog_defmap_norepet; [exact perm_norepet|].
    eapply Permutation_in; [exact DEFS|]. apply in_prog_defmap. exact E.
  - destruct ((prog_defmap q) ! id) as [d|] eqn:E'; [|reflexivity].
    assert (I : In (id, d) (prog_defs p)).
    { eapply Permutation_in; [apply Permutation_sym; exact DEFS|]. apply in_prog_defmap. exact E'. }
    assert (E2 : (prog_defmap p) ! id = Some d)
      by (apply prog_defmap_norepet; [exact NOREP|exact I]).
    congruence.
Qed.

(** A name has a block in [ge] iff it has one in [tge]. *)
Lemma perm_symbol id :
  (exists b, Genv.find_symbol ge id = Some b) <-> (exists b, Genv.find_symbol tge id = Some b).
Proof.
  split; intros (b & B).
  - assert (I : In id (prog_defs_names p)) by (eapply Genv.find_symbol_inversion; exact B).
    apply prog_defmap_dom in I. destruct I as (d & D).
    rewrite perm_defmap in D. eapply Genv.find_symbol_exists. apply in_prog_defmap. exact D.
  - assert (I : In id (prog_defs_names q)) by (eapply Genv.find_symbol_inversion; exact B).
    apply prog_defmap_dom in I. destruct I as (d & D).
    rewrite <- perm_defmap in D. eapply Genv.find_symbol_exists. apply in_prog_defmap. exact D.
Qed.

(** The block of a name in [ge] to the block of the same name in [tge], offset 0. *)
Definition perm_meminj : meminj :=
  fun b =>
    match Genv.invert_symbol ge b with
    | Some id =>
        match Genv.find_symbol tge id with
        | Some b' => Some (b', 0)
        | None => None
        end
    | None => None
    end.

Lemma perm_meminj_eq id b b' :
  Genv.find_symbol ge id = Some b -> Genv.find_symbol tge id = Some b' ->
  perm_meminj b = Some (b', 0).
Proof.
  intros B B'. unfold perm_meminj. erewrite Genv.find_invert_symbol by eauto. rewrite B'.
  reflexivity.
Qed.

Lemma perm_meminj_invert b b' delta :
  perm_meminj b = Some (b', delta) ->
  delta = 0 /\ exists id, Genv.find_symbol ge id = Some b /\ Genv.find_symbol tge id = Some b'.
Proof.
  unfold perm_meminj; intros H.
  destruct (Genv.invert_symbol ge b) as [id|] eqn:S; try discriminate.
  destruct (Genv.find_symbol tge id) as [b''|] eqn:T; inv H.
  split; [reflexivity|]. exists id. split; [apply Genv.invert_find_symbol; exact S|exact T].
Qed.

(** Every block of a name in [ge] is injected. *)
Lemma perm_meminj_some id b :
  Genv.find_symbol ge id = Some b ->
  exists b', Genv.find_symbol tge id = Some b' /\ perm_meminj b = Some (b', 0).
Proof.
  intros B. destruct (proj1 (perm_symbol id) (ex_intro _ b B)) as (b' & B').
  exists b'. split; [exact B'|]. eapply perm_meminj_eq; eauto.
Qed.

(** Every block of a name in [tge] is the image of the block of that name in [ge]. *)
Lemma perm_meminj_onto id b' :
  Genv.find_symbol tge id = Some b' ->
  exists b, Genv.find_symbol ge id = Some b /\ perm_meminj b = Some (b', 0).
Proof.
  intros B'. destruct (proj2 (perm_symbol id) (ex_intro _ b' B')) as (b & B).
  exists b. split; [exact B|]. eapply perm_meminj_eq; eauto.
Qed.

(** The injected blocks hold the same definitions. *)
Lemma perm_meminj_def b b' delta :
  perm_meminj b = Some (b', delta) -> Genv.find_def ge b = Genv.find_def tge b'.
Proof.
  intros J. destruct (perm_meminj_invert b b' delta J) as (_ & id & B & B').
  destruct (Genv.find_def ge b) as [d|] eqn:D.
  - assert (M : (prog_defmap q) ! id = Some d).
    { rewrite <- perm_defmap. apply Genv.find_def_symbol. exists b. split; [exact B|exact D]. }
    apply Genv.find_def_symbol in M. destruct M as (b1 & B1 & D1).
    fold tge in B1, D1. assert (b1 = b') by congruence. subst b1. symmetry. exact D1.
  - destruct (Genv.find_def tge b') as [d|] eqn:D'; [|reflexivity].
    assert (M : (prog_defmap p) ! id = Some d).
    { rewrite perm_defmap. apply Genv.find_def_symbol. exists b'. split; [exact B'|exact D']. }
    apply Genv.find_def_symbol in M. destruct M as (b1 & B1 & D1).
    fold ge in B1, D1. assert (b1 = b) by congruence. subst b1. congruence.
Qed.

(** The injected blocks are those of names: their definitions in both environments. *)
Lemma perm_meminj_invert_def b b' delta :
  perm_meminj b = Some (b', delta) ->
  delta = 0 /\ exists id gd,
    Genv.find_symbol ge id = Some b /\ Genv.find_symbol tge id = Some b' /\
    Genv.find_def ge b = Some gd /\ Genv.find_def tge b' = Some gd.
Proof.
  intros J. destruct (perm_meminj_invert b b' delta J) as (A & id & B & B').
  split; [exact A|].
  assert (I : In id (prog_defs_names p)) by (eapply Genv.find_symbol_inversion; exact B).
  apply prog_defmap_dom in I. destruct I as (gd & D).
  apply Genv.find_def_symbol in D. destruct D as (b1 & B1 & D1).
  fold ge in B1, D1. assert (b1 = b) by congruence. subst b1.
  exists id, gd. split; [exact B|]. split; [exact B'|]. split; [exact D1|].
  rewrite <- (perm_meminj_def b b' delta J). exact D1.
Qed.

(** [perm_meminj] relates the two global environments as CompCert's external calls need it. *)
Lemma perm_symbols_inject : symbols_inject perm_meminj ge tge.
Proof.
  assert (E1 : Genv.genv_public ge = prog_public p) by apply Genv.globalenv_public.
  assert (E2 : Genv.genv_public tge = prog_public p).
  { unfold tge. rewrite Genv.globalenv_public. symmetry. exact PUB. }
  split; [|split; [|split]]; intros.
  - change (Genv.public_symbol tge id = Genv.public_symbol ge id).
    unfold Genv.public_symbol. rewrite E1, E2.
    destruct (Genv.find_symbol tge id) as [b'|] eqn:T;
    destruct (Genv.find_symbol ge id) as [b|] eqn:S; auto.
    + destruct (proj2 (perm_symbol id) (ex_intro _ b' T)) as (b & B). congruence.
    + destruct (proj1 (perm_symbol id) (ex_intro _ b S)) as (b' & B'). congruence.
  - change (Genv.find_symbol ge id = Some b1) in H0.
    exploit perm_meminj_invert; eauto. intros (A & id1 & B & C).
    assert (id1 = id) by (eapply (Genv.genv_vars_inj ge); eauto). subst id1.
    split; [exact A|exact C].
  - change (Genv.find_symbol ge id = Some b1) in H0.
    exploit perm_meminj_some; eauto. intros (b' & T & J).
    exists b'. split; [exact J|exact T].
  - change (Genv.block_is_volatile tge b2 = Genv.block_is_volatile ge b1).
    unfold Genv.block_is_volatile, Genv.find_var_info.
    rewrite (perm_meminj_def b1 b2 delta H). reflexivity.
Qed.

(** The two global environments have the same next block. *)
Lemma perm_genv_next : Genv.genv_next ge = Genv.genv_next tge.
Proof.
  assert (L : forall (l l' : list (ident * globdef F V)) x,
            length l = length l' -> Genv.advance_next l x = Genv.advance_next l' x).
  { induction l as [|a l IH]; intros [|a' l'] x E; simpl in E; try discriminate.
    - reflexivity.
    - assert (E' : length l = length l') by congruence.
      exact (IH l' (Pos.succ x) E'). }
  unfold ge, tge, Genv.globalenv. rewrite PUB, !Genv.genv_next_add_globals.
  apply L. apply Permutation_length. exact DEFS.
Qed.

(** ** The initial memories *)

Lemma perm_bytes_inject il :
  list_forall2 (memval_inject perm_meminj)
    (Genv.bytes_of_init_data_list ge il) (Genv.bytes_of_init_data_list tge il).
Proof.
  induction il as [ | i1 il]; simpl.
  - constructor.
  - apply list_forall2_app; [|exact IHil].
    destruct i1; simpl; try (apply inj_bytes_inject).
    + induction (Z.to_nat z); simpl; constructor. constructor. auto.
    + destruct (Genv.find_symbol ge i) as [b|] eqn:S.
      * exploit perm_meminj_some; eauto. intros (b' & T & J). rewrite T.
        apply inj_value_inject. econstructor; eauto. symmetry; apply Ptrofs.add_zero.
      * destruct (Genv.find_symbol tge i) as [b'|] eqn:T.
        -- destruct (proj2 (perm_symbol i) (ex_intro _ b' T)) as (b & B). congruence.
        -- apply repeat_Undef_inject_self.
Qed.

Section INIT_MEM.

Variables m tm : mem.
Hypothesis IM : Genv.init_mem p = Some m.
Hypothesis TIM : Genv.init_mem q = Some tm.

Lemma perm_mem_inj : Mem.mem_inj perm_meminj m tm.
Proof.
  constructor; intros.
  - exploit perm_meminj_invert_def; eauto. intros (A & id & gd & B & C & D & E).
    exploit (Genv.init_mem_characterization_gen p); eauto.
    exploit (Genv.init_mem_characterization_gen q); eauto.
    destruct gd as [f|v].
    + intros (P2 & Q2) (P1 & Q1).
      apply Q1 in H0. destruct H0. subst.
      apply Mem.perm_cur. auto.
    + intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
      apply Q1 in H0. destruct H0. subst.
      apply Mem.perm_cur. eapply Mem.perm_implies; eauto.
      apply P2. lia.
  - exploit perm_meminj_invert; eauto. intros (A & id & B & C).
    subst delta. apply Z.divide_0_r.
  - exploit perm_meminj_invert_def; eauto. intros (A & id & gd & B & C & D & E).
    exploit (Genv.init_mem_characterization_gen p); eauto.
    exploit (Genv.init_mem_characterization_gen q); eauto.
    destruct gd as [f|v].
    + intros (P2 & Q2) (P1 & Q1).
      apply Q1 in H0. destruct H0; discriminate.
    + intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
      apply Q1 in H0. destruct H0.
      assert (NO : gvar_volatile v = false).
      { unfold Genv.perm_globvar in H1. destruct (gvar_volatile v); auto. inv H1. }
Local Transparent Mem.loadbytes.
      generalize (S1 NO). unfold Mem.loadbytes. destruct Mem.range_perm_dec; intros E1; inv E1.
      generalize (S2 NO). unfold Mem.loadbytes. destruct Mem.range_perm_dec; intros E2; inv E2.
      rewrite Z.add_0_r.
      apply Unusedglobproof.Mem_getN_forall2
        with (p := 0) (n := Z.to_nat (init_data_list_size (gvar_init v))).
      rewrite H3, H4. apply perm_bytes_inject.
      lia.
      rewrite Z2Nat.id by (apply Z.ge_le; apply init_data_list_size_pos). lia.
Qed.

Lemma perm_mem_inject : Mem.inject perm_meminj m tm.
Proof.
  constructor; intros.
  - apply perm_mem_inj.
  - destruct (perm_meminj b) as [[b' delta]|] eqn:INJ; auto.
    elim H. exploit perm_meminj_invert; eauto. intros (A & id & B & C).
    eapply Genv.find_symbol_not_fresh; eauto.
  - exploit perm_meminj_invert; eauto. intros (A & id & B & C).
    eapply Genv.find_symbol_not_fresh; eauto.
  - red; intros.
    exploit perm_meminj_invert. eexact H0. intros (A1 & id1 & B1 & C1).
    exploit perm_meminj_invert. eexact H1. intros (A2 & id2 & B2 & C2).
    destruct (ident_eq id1 id2). congruence. left; eapply Genv.global_addresses_distinct; eauto.
  - exploit perm_meminj_invert; eauto. intros (A & id & B & C). subst delta.
    split. lia. generalize (Ptrofs.unsigned_range_2 ofs). lia.
  - exploit perm_meminj_invert_def; eauto. intros (A & id & gd & B & C & D & E).
    exploit (Genv.init_mem_characterization_gen p); eauto.
    exploit (Genv.init_mem_characterization_gen q); eauto.
    destruct gd as [f|v].
    + intros (P2 & Q2) (P1 & Q1).
      apply Q2 in H0. destruct H0. subst. replace ofs with 0 by lia.
      left; apply Mem.perm_cur; auto.
    + intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
      apply Q2 in H0. destruct H0. subst.
      left. apply Mem.perm_cur. eapply Mem.perm_implies; eauto.
      apply P1. lia.
  - apply perm_meminj_invert in H. tauto.
Qed.

End INIT_MEM.

(** EVERY TWO PROGRAMS THAT DIFFER ONLY IN THE ORDER OF THEIR DEFINITIONS: when [p] has the
    initial memory [m], [q] has an initial memory [tm] and [perm_meminj] injects [m] into [tm]. *)
Theorem perm_init_mem m :
  Genv.init_mem p = Some m ->
  exists tm, Genv.init_mem q = Some tm /\ Mem.inject perm_meminj m tm.
Proof.
  intros IM.
  assert (X : exists tm, Genv.init_mem q = Some tm).
  { apply Genv.init_mem_exists. intros id v I.
    assert (I' : In (id, Gvar v) (prog_defs p)).
    { eapply Permutation_in; [apply Permutation_sym; exact DEFS|exact I]. }
    exploit Genv.init_mem_inversion; eauto. intros (AL & FV).
    split; [exact AL|]. intros i o J. exploit FV; eauto. intros (b & B).
    apply (proj1 (perm_symbol i)). exists b. exact B. }
  destruct X as (tm & TIM). exists tm. split; [exact TIM|].
  apply perm_mem_inject; assumption.
Qed.

End PERM.
