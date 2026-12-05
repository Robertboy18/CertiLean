(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The initial injection between a program and its permutation

  PermDefs.v gives [perm_meminj p q]: the block of a name in [p]'s global environment to
  the block of that name in [q]'s, at offset 0, at every two programs [p] and [q] of every language
  ([AST.program F V]) whose definitions are a permutation of each other, with the same public names
  and no name defined twice.  This file adds, at every such [p] and [q]:
  - [perm_glob_inject]: BuiltinInject.v's [glob_inject] holds at [perm_meminj p q] and the two
    programs' global environments (BuiltinInject.v's [glob_inject_init] has it only at one program
    on both sides and the flat injection);
  - [perm_meminj_inj], [perm_meminj_below]: [perm_meminj p q] is injective, and it maps only
    blocks below the next block of [p]'s environment, to blocks below that of [q]'s;
  - [perm_init] (the initial memories): when [p] has the initial memory [m], [q] has an initial
    memory [tm] with the same next block, [perm_meminj p q] injects [m] into [tm]
    ([Mem.inject]), [glob_inject] and Events.v's [symbols_inject] hold at it, and it is a
    bijection between the valid blocks of [m] and those of [tm], each at offset 0.
  For the steps of a simulation through the injection (every two global environments [ge] and
  [tge] and every injection [j0]):
  - [glob_sep j0 j] (an injection [j] that grows [j0] by blocks at or above the next blocks of
    [ge] and [tge] only) holds at [j0] ([glob_sep_refl]) and after every step whose injection
    grows by [inject_incr] and Events.v's [inject_separated] at memories above those next blocks
    ([glob_sep_step]; [glob_sep_alloc] for [Mem.alloc_parallel_inject]);
  - [symbols_inject_sep], [glob_inject_sep]: [symbols_inject] and [glob_inject] at [j0] give them
    at every such [j] (the premise of Events.v's external-call injection theorem,
    [external_call_mem_inject_gen], and of BuiltinInject.v's [eval_builtin_args_inject]);
  - [glob_sep_below]: below the next block of [ge], [j] is [j0];
  - [perm_find_def_sep]: at [j0 = perm_meminj p q], [j] maps every block of a definition of
    [p] at offset 0 to the block of the same definition in [q].
  Every program: no premise beyond those of PermDefs.v (the permutation, the same public names, no
  name defined twice).  Not here: the steps of [Asm.semantics] through the injection. *)
From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events.
Require Import Bridge.BuiltinInject Bridge.PermDefs.

(** ** Every block of a global environment has a name when no name is defined twice *)

(** Adding the definitions [l] (no name twice) to [g], in which every block below the next block
    has a name not in [l], gives an environment in which every block below the next one has a
    name. *)
Lemma add_globals_symb_onto {F V : Type} (l : list (ident * globdef F V)) (g : Genv.t F V) :
  list_norepet (map fst l) ->
  (forall b, Plt b (Genv.genv_next g) ->
     exists id, Genv.find_symbol g id = Some b /\ ~ In id (map fst l)) ->
  forall b, Plt b (Genv.genv_next (Genv.add_globals g l)) ->
  exists id, Genv.find_symbol (Genv.add_globals g l) id = Some b.
Proof.
  revert g. induction l as [|[id gd] l IH]; intros g NR H.
  - intros b LT. destruct (H b LT) as (id & S & _). exists id; exact S.
  - change (Genv.add_globals g ((id, gd) :: l))
      with (Genv.add_globals (Genv.add_global g (id, gd)) l).
    simpl in NR. inv NR. apply IH; [assumption|].
    assert (N : Genv.genv_next (Genv.add_global g (id, gd)) = Pos.succ (Genv.genv_next g))
      by reflexivity.
    assert (S : forall i, Genv.find_symbol (Genv.add_global g (id, gd)) i =
                          PTree.get i (PTree.set id (Genv.genv_next g) (Genv.genv_symb g)))
      by reflexivity.
    intros b LT. rewrite N in LT. apply Plt_succ_inv in LT. destruct LT as [LT|E].
    + destruct (H b LT) as (i & Si & NI). simpl in NI.
      assert (D : i <> id) by (intro; subst; apply NI; left; reflexivity).
      exists i. split.
      * rewrite S, PTree.gso by exact D. exact Si.
      * intro I. apply NI. right. exact I.
    + subst b. exists id. split; [rewrite S, PTree.gss; reflexivity | assumption].
Qed.

(** At every program with no name defined twice, every block below the next block of its global
    environment is the block of a name. *)
Lemma genv_symb_onto {F V : Type} (p : AST.program F V) :
  list_norepet (prog_defs_names p) ->
  forall b, Plt b (Genv.genv_next (Genv.globalenv p)) ->
  exists id, Genv.find_symbol (Genv.globalenv p) id = Some b.
Proof.
  intros NR. unfold Genv.globalenv. apply add_globals_symb_onto; [exact NR|].
  intros b LT. exfalso. change (Plt b 1%positive) in LT. extlia.
Qed.

(** ** Injections that grow above the global blocks *)

(** At or above the next block of a global environment, no block is volatile. *)
Lemma block_is_volatile_above {F V : Type} (g : Genv.t F V) b :
  Ple (Genv.genv_next g) b -> Genv.block_is_volatile g b = false.
Proof.
  intros L. destruct (Genv.block_is_volatile g b) eqn:E; [|reflexivity].
  exfalso. apply Genv.block_is_volatile_below in E. extlia.
Qed.

Section SEP.

Context {F1 V1 F2 V2 : Type}.
Variables (ge : Genv.t F1 V1) (tge : Genv.t F2 V2) (j0 : meminj).

(** [j] grows [j0], and only by blocks at or above the next block of [ge], each mapped to a block
    at or above the next block of [tge]. *)
Definition glob_sep (j : meminj) : Prop :=
  inject_incr j0 j /\
  forall b1 b2 delta, j0 b1 = None -> j b1 = Some (b2, delta) ->
  Ple (Genv.genv_next ge) b1 /\ Ple (Genv.genv_next tge) b2.

(** [glob_sep] holds at [j0] itself. *)
Lemma glob_sep_refl : glob_sep j0.
Proof.
  split; [intros b b' d H; exact H | intros b1 b2 d N S; congruence].
Qed.

(** Below the next block of [ge], every [j] with [glob_sep j] is [j0]. *)
Lemma glob_sep_below j b b' delta :
  glob_sep j -> Plt b (Genv.genv_next ge) -> j b = Some (b', delta) -> j0 b = Some (b', delta).
Proof.
  intros [INC SEP] LT J. destruct (j0 b) as [[b0 d0]|] eqn:J0.
  - rewrite (INC _ _ _ J0) in J. exact J.
  - exfalso. destruct (SEP _ _ _ J0 J) as [L _]. extlia.
Qed.

(** [glob_sep] is kept by every step whose injection grows from [j] to [j'] by [inject_incr] and
    [inject_separated] (the conclusion of Events.v's [external_call_mem_inject_gen]) at memories
    whose next blocks are at or above those of [ge] and [tge]. *)
Lemma glob_sep_step j j' m tm :
  glob_sep j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  inject_incr j j' -> inject_separated j j' m tm -> glob_sep j'.
Proof.
  intros [INC SEP] NM NTM INC' SEP'. split.
  - eapply inject_incr_trans; eauto.
  - intros b1 b2 delta J0 J'. destruct (j b1) as [[b3 d3]|] eqn:J.
    + rewrite (INC' _ _ _ J) in J'. inv J'. eapply SEP; eauto.
    + destruct (SEP' _ _ _ J J') as [V1' V2']. unfold Mem.valid_block in V1', V2'.
      split; extlia.
Qed.

(** [glob_sep] is kept by the injection of Memory.v's [Mem.alloc_parallel_inject]: [j'] grows
    [j] by the new block [b1] of [m], mapped to the new block [b2] of [tm]. *)
Lemma glob_sep_alloc j j' m tm lo hi m1 b1 tlo thi tm1 b2 :
  glob_sep j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  Mem.alloc m lo hi = (m1, b1) -> Mem.alloc tm tlo thi = (tm1, b2) ->
  inject_incr j j' -> j' b1 = Some (b2, 0) -> (forall b, b <> b1 -> j' b = j b) ->
  glob_sep j'.
Proof.
  intros G NM NTM A TA INC J1 JO. apply (glob_sep_step j j' m tm G NM NTM INC).
  intros b b' d N J'. destruct (peq b b1) as [E|E].
  - subst b. rewrite J1 in J'. inv J'. split; eapply Mem.fresh_block_alloc; eauto.
  - rewrite (JO b E) in J'. congruence.
Qed.

(** Events.v's [symbols_inject] at [j0] gives it at every [j] with [glob_sep j]. *)
Lemma symbols_inject_sep j :
  symbols_inject j0 ge tge -> glob_sep j -> symbols_inject j ge tge.
Proof.
  intros (S1 & S2 & S3 & S4) [INC SEP]. split; [|split; [|split]].
  - exact S1.
  - intros id b1 b2 delta J FS. destruct (j0 b1) as [[b3 d3]|] eqn:J0.
    + rewrite (INC _ _ _ J0) in J. inv J. eapply S2; eauto.
    + exfalso. destruct (SEP _ _ _ J0 J) as [L _].
      change (Genv.find_symbol ge id = Some b1) in FS.
      assert (LT : Plt b1 (Genv.genv_next ge)) by (eapply Genv.genv_symb_range; eauto).
      extlia.
  - intros id b1 P FS. destruct (S3 id b1 P FS) as (b2 & J0 & FS').
    exists b2. split; [apply INC; exact J0 | exact FS'].
  - intros b1 b2 delta J. destruct (j0 b1) as [[b3 d3]|] eqn:J0.
    + rewrite (INC _ _ _ J0) in J. inv J. eapply S4; eauto.
    + destruct (SEP _ _ _ J0 J) as [L1 L2].
      change (Genv.block_is_volatile tge b2 = Genv.block_is_volatile ge b1).
      rewrite (block_is_volatile_above tge b2 L2), (block_is_volatile_above ge b1 L1);
      reflexivity.
Qed.

(** BuiltinInject.v's [glob_inject] at [j0] gives it at every [j] with [glob_sep j]. *)
Lemma glob_inject_sep j :
  glob_inject j0 ge tge -> glob_sep j -> glob_inject j ge tge.
Proof.
  intros G [INC _]. exact (glob_inject_incr j0 j ge tge INC G).
Qed.

End SEP.

(** ** Two programs that differ only in the order of their definitions *)

Section PERM_INIT.

Context {F V : Type}.
Variables p q : AST.program F V.
Hypothesis DEFS : Permutation (prog_defs p) (prog_defs q).
Hypothesis PUB : prog_public p = prog_public q.
Hypothesis NOREP : list_norepet (prog_defs_names p).

(** [glob_inject] holds at [perm_meminj p q] and the global environments of [p] and [q]. *)
Lemma perm_glob_inject :
  glob_inject (perm_meminj p q) (Genv.globalenv p) (Genv.globalenv q).
Proof.
  intros id b FS. change (Genv.find_symbol (Genv.globalenv p) id = Some b) in FS.
  destruct (perm_meminj_some p q DEFS NOREP id b FS) as (b' & FS' & J).
  exists b'. split; [exact FS' | exact J].
Qed.

(** [perm_meminj p q] is injective. *)
Lemma perm_meminj_inj b1 b2 b' d1 d2 :
  perm_meminj p q b1 = Some (b', d1) -> perm_meminj p q b2 = Some (b', d2) -> b1 = b2.
Proof.
  intros J1 J2.
  apply perm_meminj_invert in J1. destruct J1 as (_ & id1 & S1 & T1).
  apply perm_meminj_invert in J2. destruct J2 as (_ & id2 & S2 & T2).
  assert (E : id1 = id2) by (clear S1 S2; eapply Genv.genv_vars_inj; eauto).
  subst id2. congruence.
Qed.

(** [perm_meminj p q] maps only blocks below the next block of [p]'s environment, each at
    offset 0 to a block below the next block of [q]'s. *)
Lemma perm_meminj_below b b' delta :
  perm_meminj p q b = Some (b', delta) ->
  delta = 0 /\ Plt b (Genv.genv_next (Genv.globalenv p)) /\
  Plt b' (Genv.genv_next (Genv.globalenv q)).
Proof.
  intros J. apply perm_meminj_invert in J. destruct J as (D & id & S & T).
  split; [exact D|]. split; eapply Genv.genv_symb_range; eauto.
Qed.

(** At every [j] with [glob_sep] over [perm_meminj p q], [j] maps the block of every definition
    [gd] of [p]'s environment at offset 0 to a block of the same definition in [q]'s. *)
Lemma perm_find_def_sep j b b' delta gd :
  glob_sep (Genv.globalenv p) (Genv.globalenv q) (perm_meminj p q) j ->
  Genv.find_def (Genv.globalenv p) b = Some gd -> j b = Some (b', delta) ->
  delta = 0 /\ Genv.find_def (Genv.globalenv q) b' = Some gd.
Proof.
  intros G D J.
  assert (LT : Plt b (Genv.genv_next (Genv.globalenv p))) by (eapply Genv.genv_defs_range; exact D).
  pose proof (glob_sep_below _ _ _ j b b' delta G LT J) as J0. clear J.
  destruct (perm_meminj_below b b' delta J0) as [D0 _]. split; [exact D0|].
  rewrite <- (perm_meminj_def p q DEFS NOREP b b' delta J0). exact D.
Qed.

(** EVERY TWO PROGRAMS THAT DIFFER ONLY IN THE ORDER OF THEIR DEFINITIONS (the same public names,
    no name defined twice): when [p] has the initial memory [m], [q] has an initial memory [tm]
    with the same next block (that of both global environments); [perm_meminj p q] injects [m]
    into [tm]; [glob_inject] and Events.v's [symbols_inject] hold at it; and it is a bijection
    between the valid blocks of [m] and those of [tm], each at offset 0 (every valid block of [m]
    is mapped to a valid block of [tm], every valid block of [tm] is the image of one, and the
    map is injective). *)
Theorem perm_init m :
  Genv.init_mem p = Some m ->
  exists tm, Genv.init_mem q = Some tm /\
    Genv.genv_next (Genv.globalenv p) = Mem.nextblock m /\
    Genv.genv_next (Genv.globalenv q) = Mem.nextblock tm /\
    Mem.nextblock tm = Mem.nextblock m /\
    Mem.inject (perm_meminj p q) m tm /\
    glob_inject (perm_meminj p q) (Genv.globalenv p) (Genv.globalenv q) /\
    symbols_inject (perm_meminj p q) (Genv.globalenv p) (Genv.globalenv q) /\
    (forall b, Mem.valid_block m b ->
       exists b', perm_meminj p q b = Some (b', 0) /\ Mem.valid_block tm b') /\
    (forall b', Mem.valid_block tm b' -> exists b, perm_meminj p q b = Some (b', 0)) /\
    (forall b1 b2 b' d1 d2,
       perm_meminj p q b1 = Some (b', d1) -> perm_meminj p q b2 = Some (b', d2) -> b1 = b2).
Proof.
  intros IM.
  destruct (perm_init_mem p q DEFS NOREP m IM) as (tm & TIM & INJ).
  assert (NP : Genv.genv_next (Genv.globalenv p) = Mem.nextblock m)
    by (eapply Genv.init_mem_genv_next; eauto).
  assert (NQ : Genv.genv_next (Genv.globalenv q) = Mem.nextblock tm)
    by (eapply Genv.init_mem_genv_next; eauto).
  assert (NE : Genv.genv_next (Genv.globalenv p) = Genv.genv_next (Genv.globalenv q))
    by (eapply perm_genv_next; eauto).
  exists tm. split; [exact TIM|]. split; [exact NP|]. split; [exact NQ|].
  split; [congruence|]. split; [exact INJ|]. split; [exact perm_glob_inject|].
  split; [eapply perm_symbols_inject; eauto|].
  split; [|split].
  - intros b VB. unfold Mem.valid_block in VB. rewrite <- NP in VB.
    destruct (genv_symb_onto p NOREP b VB) as (id & S).
    destruct (perm_meminj_some p q DEFS NOREP id b S) as (b' & T & J).
    exists b'. split; [exact J|]. eapply Genv.find_symbol_not_fresh; eauto.
  - intros b' VB. unfold Mem.valid_block in VB. rewrite <- NQ in VB.
    assert (NRQ : list_norepet (prog_defs_names q)) by (eapply (perm_norepet p q); eauto).
    destruct (genv_symb_onto q NRQ b' VB) as (id & T).
    destruct (perm_meminj_onto p q DEFS NOREP id b' T) as (b & S & J). exists b. exact J.
  - exact perm_meminj_inj.
Qed.

End PERM_INIT.
