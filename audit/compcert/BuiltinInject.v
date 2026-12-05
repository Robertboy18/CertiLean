(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Builtin arguments through a memory injection, for every pair of symbol environments
    (for the builtin steps of an assembly simulation)

  [glob_inject j ge tge]: every symbol of [ge] is one of [tge], at a block to which [j] maps the
  block of [ge] at offset 0; [glob_inject_incr]: it holds at every [j'] with [inject_incr j j'];
  - [symbol_address_glob]: under it, [Senv.symbol_address ge id ofs] injects by [j] into
    [Senv.symbol_address tge id ofs] (every [id] and [ofs]);
  - [eval_builtin_arg_inject] (every argument type [A], every [ge], [tge], [j], [e], [e'], [sp],
    [sp'], [m], [m'] and builtin argument [a]): under [glob_inject j ge tge], with [e x] injecting
    by [j] into [e' x] at every [x], [sp] into [sp'] and [Mem.inject j m m'], a value [v] of [a]
    by Events.v's [eval_builtin_arg ge e sp m] injects into some value [v'] of [a] by
    [eval_builtin_arg tge e' sp' m'];
  - [eval_builtin_args_inject]: the same for a list of builtin arguments ([Val.inject_list]);
  - [glob_inject_init] (every program [p] with an initial memory [m]): [glob_inject] holds at the
    flat injection below [Mem.nextblock m] and [ge = tge = p]'s, and so does
    [Mem.inject (Mem.flat_inj (Mem.nextblock m)) m m] (Globalenvs.v's [initmem_inject]): the
    premises [GLOB] and [MEM] of the two lemmas hold together at every such program ([LOC] and
    [SP] at [Vundef]).
  CompCert's [eval_builtin_arg_inject] (backend/Unusedglobproof.v) is the RTL case only (RTL's
  registers, a stack block at offset 0, the kept globals). *)
From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Events.

(** Every symbol of [ge] is one of [tge], at a block to which [j] maps [ge]'s block at offset 0. *)
Definition glob_inject (j : meminj) (ge tge : Senv.t) : Prop :=
  forall id b, Senv.find_symbol ge id = Some b ->
  exists b', Senv.find_symbol tge id = Some b' /\ j b = Some (b', 0).

(** [glob_inject] is kept when the injection grows ([inject_incr], as at
    [Mem.alloc_parallel_inject]): the premise [GLOB] below holds along an evolving injection. *)
Lemma glob_inject_incr j j' ge tge :
  inject_incr j j' -> glob_inject j ge tge -> glob_inject j' ge tge.
Proof.
  intros INC G id b FS. destruct (G id b FS) as (b' & FS' & J).
  exists b'; split; [exact FS' | exact (INC _ _ _ J)].
Qed.

Section INJECT.
Context {A : Type}.
Variables (j : meminj) (ge tge : Senv.t).
Hypothesis GLOB : glob_inject j ge tge.
Variables (e e' : A -> val) (sp sp' : val) (m m' : mem).
Hypothesis LOC : forall x, Val.inject j (e x) (e' x).
Hypothesis SP : Val.inject j sp sp'.
Hypothesis MEM : Mem.inject j m m'.

(** The address of a symbol of [ge] injects into the one of [tge]. *)
Lemma symbol_address_glob id ofs :
  Val.inject j (Senv.symbol_address ge id ofs) (Senv.symbol_address tge id ofs).
Proof.
  unfold Senv.symbol_address. destruct (Senv.find_symbol ge id) as [b|] eqn:FS; auto.
  destruct (GLOB id b FS) as (b' & FS' & J). rewrite FS'.
  econstructor; eauto. now rewrite Ptrofs.add_zero.
Qed.

(** A value of a builtin argument at [ge], [e], [sp] and [m] injects into one at [tge], [e'], [sp']
    and [m']. *)
Lemma eval_builtin_arg_inject a v :
  eval_builtin_arg ge e sp m a v ->
  exists v', eval_builtin_arg tge e' sp' m' a v' /\ Val.inject j v v'.
Proof.
  induction 1 as [x|n|n|n|n|chunk ofs w L|ofs|chunk id ofs w L|id ofs
                 |hi lo vhi vlo _ (vhi' & Hhi & Ihi) _ (vlo' & Hlo & Ilo)
                 |a1 a2 v1 v2 _ (v1' & H1 & I1) _ (v2' & H2 & I2)].
  - exists (e' x); split; [constructor | apply LOC].
  - eexists; split; [constructor | auto].
  - eexists; split; [constructor | auto].
  - eexists; split; [constructor | auto].
  - eexists; split; [constructor | auto].
  - destruct (Mem.loadv_inject _ _ _ _ _ _ _ MEM L (Val.offset_ptr_inject _ _ _ ofs SP))
      as (v' & L' & Iv).
    exists v'; split; [constructor; exact L' | exact Iv].
  - eexists; split; [constructor | apply Val.offset_ptr_inject, SP].
  - destruct (Mem.loadv_inject _ _ _ _ _ _ _ MEM L (symbol_address_glob id ofs)) as (v' & L' & Iv).
    exists v'; split; [constructor; exact L' | exact Iv].
  - eexists; split; [constructor | apply symbol_address_glob].
  - eexists; split; [constructor; eauto | apply Val.longofwords_inject; auto].
  - eexists; split; [constructor; eauto |].
    destruct Archi.ptr64; [apply Val.addl_inject | apply Val.add_inject]; auto.
Qed.

(** The same for a list of builtin arguments. *)
Lemma eval_builtin_args_inject al vl :
  eval_builtin_args ge e sp m al vl ->
  exists vl', eval_builtin_args tge e' sp' m' al vl' /\ Val.inject_list j vl vl'.
Proof.
  unfold eval_builtin_args. induction 1 as [|a1 al1 v1 vl1 E _ (vl' & Es & Is)].
  - exists nil; split; constructor.
  - destruct (eval_builtin_arg_inject a1 v1 E) as (v1' & E' & Iv).
    exists (v1' :: vl'); split; constructor; auto.
Qed.

End INJECT.

(** At every program [p] with an initial memory [m], [glob_inject] holds at the flat injection below
    [Mem.nextblock m] and [p]'s symbols on both sides, and that injection injects [m] into itself:
    the premises [GLOB] and [MEM] of the lemmas above hold together ([LOC] and [SP] hold at [Vundef]
    by the constructor [Val.val_inject_undef]). *)
Lemma glob_inject_init {F V : Type} (p : AST.program F V) m :
  Genv.init_mem p = Some m ->
  glob_inject (Mem.flat_inj (Mem.nextblock m)) (Genv.globalenv p) (Genv.globalenv p) /\
  Mem.inject (Mem.flat_inj (Mem.nextblock m)) m m.
Proof.
  intros IM. split; [| eapply Genv.initmem_inject; eauto].
  intros id b FS. exists b; split; auto. unfold Mem.flat_inj.
  destruct (plt b (Mem.nextblock m)) as [_|N]; [reflexivity | elim N].
  change (Mem.valid_block m b).
  eapply Genv.find_symbol_not_fresh with (id := id); [exact IM | exact FS].
Qed.
