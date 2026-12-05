(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Contracts of the Lean 4.35 runtime functions an exported program calls, and a model of them

  A Clight program exported by LeanCodegen
  calls the Lean runtime through [EF_external] functions, whose behaviour
  in CompCert is the [Parameter] [Events.external_functions_sem].  This
  file states what the runtime is assumed to do, one positive contract per
  function, for every argument and every input memory
  ([LeanRuntimeContracts] for the runtime functions,
  [ModuleInitializerContracts] for the module initializers of the
  imported modules), and proves three things once, for all programs:

  - [lean_runtime_model_contracts], [lean_runtime_model_initializers] and
    [lean_runtime_model_properties]: the model [lean_runtime_model]
    satisfies all the contracts (those of the initializers when no
    initializer has the name of a runtime function) and, for every name
    and signature, CompCert's [extcall_properties].  So the
    contracts can hold together with CompCert's axiom
    [external_functions_properties] ([lean_runtime_contracts_satisfiable]):
    they are not contradictory.
  - [contract_oracle_answered_in]: every answer of the executable oracle
    [contract_oracle] (the oracle of audit/compcert/ClightExec.v that the
    replays use) is a member of [external_call], for any semantics of the
    external functions that satisfies the contracts.  A recorded run
    therefore discharges its per-call premises [Forall (CallSound ge)]
    from [LeanRuntimeContracts external_functions_sem] and
    [ModuleInitializerContracts inits external_functions_sem] alone
    ([recorded_calls_sound]).  Such a run calls no external function but
    the runtime functions and the initializers of [inits]
    ([recorded_calls_contracted]).
  - [wrap_run_main]: [lean_run_main] calls back into the program, which an
    [extcall_sem] cannot express (an external function sees no function
    bodies).  [wrap_run_main p] replaces the external [lean_run_main] of
    [p] by an internal Clight function that calls its first argument on
    the other two and returns the result (audit/compcert/README.md, "The
    internal lean_run_main").  The callback's run is then part
    of the certified Clight run.

  Memory model of the runtime.  Lean objects are CompCert [malloc] blocks:
  an object of [sz] bytes is a fresh block with bounds [-8, sz) whose word
  at [-8] holds [sz], exactly as CompCert's [extcall_malloc_sem] (and as
  lean.h's non-mimalloc [lean_alloc_small_object], which stores the size in
  the word before the object), and freeing is [extcall_free_sem].  The
  header follows lean.h 4.35: [m_rc] (int) at offset 0, and at offset 4 the
  bitfields [m_cs_sz:16] (0 outside mimalloc, [lean_set_st_header]),
  [m_other:8] (number of object fields) and [m_tag:8]; object fields start
  at offset 8.  The runtime's own state (heaps, thread pools, the
  persistent objects of imported modules) is not program memory.

  What is assumed of the real runtime is exactly the fields of
  [LeanRuntimeContracts] (each has the lean.h or runtime source it models
  in its comment) and of [ModuleInitializerContracts] (whose comment
  states its success, silence and isolation assumptions), together with the forwarding behaviour of
  [lean_run_main] (README.md, "The runtime contracts").  Nothing else: no
  [Axiom], [Parameter] or [Admitted] is added. *)

From Coq Require Import String List ZArith Bool Lia.
Require Import Coqlib Errors Maps Integers Floats Values AST Memory.
Require Import Events Globalenvs Smallstep Behaviors Ctypes Cop Clight.
Require Import ClightExec LeanHeaderConstants.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Combinators with [extcall_properties] *)

(** The empty semantics. *)
Definition empty_sem : extcall_sem := fun _ _ _ _ _ _ => False.

Lemma empty_sem_ok: forall sg, extcall_properties empty_sem sg.
Proof. intros; constructor; unfold empty_sem; intros; contradiction. Qed.

(** Functions that read memory and return a value, without changing
  memory and without events. *)
Section READONLY.

Variable f: list val -> mem -> option val.
Variable res: xtype.
Hypothesis f_typed: forall args m v, f args m = Some v -> Val.has_rettype v res.
Hypothesis f_extends: forall args m v m' args',
  f args m = Some v -> Mem.extends m m' -> Val.lessdef_list args args' ->
  exists v', f args' m' = Some v' /\ Val.lessdef v v'.
Hypothesis f_inject: forall j args m v m' args',
  f args m = Some v -> Mem.inject j m m' -> Val.inject_list j args args' ->
  exists v', f args' m' = Some v' /\ Val.inject j v v'.

Inductive readonly_sem (ge: Senv.t): list val -> mem -> trace -> val -> mem -> Prop :=
  | readonly_sem_intro: forall args m v,
      f args m = Some v -> readonly_sem ge args m E0 v m.

Lemma readonly_sem_ok: forall sg, sig_res sg = res -> extcall_properties readonly_sem sg.
Proof.
  intros sg RES; constructor; intros.
  - destruct H. rewrite RES. eauto.
  - inv H0. constructor; auto.
  - inv H; auto.
  - inv H; auto.
  - inv H; auto.
  - inv H. destruct (f_extends _ _ _ _ _ H2 H0 H1) as (v' & A & B).
    exists v', m1'. split. constructor; auto. split; auto. split; auto.
    apply Mem.unchanged_on_refl.
  - inv H0. destruct (f_inject _ _ _ _ _ _ H3 H1 H2) as (v' & A & B).
    exists f0, v', m1'. split. constructor; auto.
    intuition auto using Mem.unchanged_on_refl, inject_incr_refl.
    red; intros; congruence.
  - inv H; simpl; lia.
  - inv H. inv H0. exists vres1, m1. constructor; auto.
  - inv H. inv H0. split. constructor. intros _; split; congruence.
Qed.

End READONLY.

(** Values that inject and extend only to themselves. *)
Definition numeric (v: val) : Prop :=
  match v with Vint _ | Vlong _ | Vfloat _ | Vsingle _ => True | _ => False end.

Lemma numeric_inject: forall j v v', numeric v -> Val.inject j v v' -> v' = v.
Proof. intros j v v' N I. destruct v; simpl in N; try contradiction; inv I; auto. Qed.

Lemma numeric_lessdef: forall v v', numeric v -> Val.lessdef v v' -> v' = v.
Proof. intros v v' N L. inv L; auto. contradiction. Qed.

Lemma numeric_inject_self: forall j v, numeric v -> Val.inject j v v.
Proof. intros j v N. destruct v; simpl in N; try contradiction; constructor. Qed.

Lemma numeric_inject_list: forall j l l', Forall numeric l -> Val.inject_list j l l' -> l' = l.
Proof.
  induction l; intros l' F I; inv I; auto. inv F.
  f_equal; [eapply numeric_inject; eauto | eauto].
Qed.

Lemma numeric_lessdef_list: forall l l', Forall numeric l -> Val.lessdef_list l l' -> l' = l.
Proof.
  induction l; intros l' F I; inv I; auto. inv F.
  f_equal; [eapply numeric_lessdef; eauto | eauto].
Qed.

(** A list of stores into one block. *)
Fixpoint store_list (m: mem) (b: block) (l: list (memory_chunk * Z * val)) : option mem :=
  match l with
  | nil => Some m
  | (chunk, ofs, v) :: l' =>
      match Mem.store chunk m b ofs v with
      | Some m' => store_list m' b l'
      | None => None
      end
  end.

Fixpoint store_list_x (m: mem) (b: block) (l: list (memory_chunk * Z * val)) : option mem :=
  match l with
  | nil => Some m
  | (chunk, ofs, v) :: l' =>
      match store_x chunk m b ofs v with
      | Some m' => store_list_x m' b l'
      | None => None
      end
  end.

Lemma store_list_x_eq: forall l m b, store_list_x m b l = store_list m b l.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros; auto.
  rewrite store_x_eq. destruct (Mem.store c m b o v); auto.
Qed.

Definition stores_numeric (l: list (memory_chunk * Z * val)) : Prop :=
  Forall (fun e => numeric (snd e)) l.

Lemma store_list_unchanged: forall l m b m',
  store_list m b l = Some m' -> Mem.unchanged_on (fun b1 _ => b1 <> b) m m'.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m b m' S.
  - inv S. apply Mem.unchanged_on_refl.
  - destruct (Mem.store c m b o v) as [m1|] eqn:S1; try discriminate.
    apply Mem.unchanged_on_trans with m1.
    + eapply Mem.store_unchanged_on; eauto.
    + eauto.
Qed.

Lemma store_list_nextblock: forall l m b m',
  store_list m b l = Some m' -> Mem.nextblock m' = Mem.nextblock m.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m b m' S.
  - inv S; auto.
  - destruct (Mem.store c m b o v) as [m1|] eqn:S1; try discriminate.
    rewrite (IH _ _ _ S). eapply Mem.nextblock_store; eauto.
Qed.

Lemma store_list_perm: forall l m b m' b' ofs k p,
  store_list m b l = Some m' -> Mem.perm m' b' ofs k p -> Mem.perm m b' ofs k p.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m b m' b' ofs k p S P.
  - inv S; auto.
  - destruct (Mem.store c m b o v) as [m1|] eqn:S1; try discriminate.
    eapply Mem.perm_store_2; eauto.
Qed.

Lemma store_list_extends: forall l m1 m2 b m1',
  Mem.extends m1 m2 -> store_list m1 b l = Some m1' ->
  exists m2', store_list m2 b l = Some m2' /\ Mem.extends m1' m2'.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m1 m2 b m1' E S.
  - inv S. eauto.
  - destruct (Mem.store c m1 b o v) as [n1|] eqn:S1; try discriminate.
    exploit Mem.store_within_extends; eauto. intros (n2 & A & B).
    rewrite A. eauto.
Qed.

Lemma store_list_inject: forall j l m1 m2 b b' m1',
  Mem.inject j m1 m2 -> j b = Some (b', 0) -> stores_numeric l ->
  store_list m1 b l = Some m1' ->
  exists m2', store_list m2 b' l = Some m2' /\ Mem.inject j m1' m2'.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m1 m2 b b' m1' I J N S.
  - inv S. eauto.
  - inv N. destruct (Mem.store c m1 b o v) as [n1|] eqn:S1; try discriminate.
    exploit Mem.store_mapped_inject; eauto. apply numeric_inject_self; eauto.
    rewrite Z.add_0_r. intros (n2 & A & B). rewrite A. eauto.
Qed.

(** Allocation of a fresh [malloc] block (bounds [-8, sz), size word at
  [-8]) followed by stores of numeric values into it, as computed from
  numeric arguments by [spec].  This generalizes CompCert's
  [extcall_malloc_sem] (its case is [spec (Vptrofs sz :: nil) = Some (sz, nil)]). *)
Section ALLOC_INIT.

Variable spec: list val -> option (ptrofs * list (memory_chunk * Z * val)).
Hypothesis spec_args: forall args r, spec args = Some r -> Forall numeric args.
Hypothesis spec_stores: forall args sz l, spec args = Some (sz, l) -> stores_numeric l.

Definition object_stores (sz: ptrofs) (l: list (memory_chunk * Z * val)) :=
  (Mptr, - size_chunk Mptr, Vptrofs sz) :: l.

Inductive alloc_init_sem (ge: Senv.t): list val -> mem -> trace -> val -> mem -> Prop :=
  | alloc_init_sem_intro: forall args sz l m m1 b m2,
      spec args = Some (sz, l) ->
      Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) ->
      store_list m1 b (object_stores sz l) = Some m2 ->
      alloc_init_sem ge args m E0 (Vptr b Ptrofs.zero) m2.

Lemma object_stores_numeric: forall args sz l,
  spec args = Some (sz, l) -> stores_numeric (object_stores sz l).
Proof.
  intros. constructor.
  - simpl. unfold Vptrofs. destruct Archi.ptr64; exact I.
  - eapply spec_stores; eauto.
Qed.

Lemma alloc_store_list_unchanged: forall (P: block -> Z -> Prop) m lo hi m1 b l m2,
  Mem.alloc m lo hi = (m1, b) -> store_list m1 b l = Some m2 -> Mem.unchanged_on P m m2.
Proof.
  intros. apply Mem.unchanged_on_implies with (fun b1 _ => b1 <> b).
  - apply Mem.unchanged_on_trans with m1.
    + eapply Mem.alloc_unchanged_on; eauto.
    + eapply store_list_unchanged; eauto.
  - intros. eapply Mem.valid_not_valid_diff; eauto with mem.
Qed.

Lemma alloc_init_sem_ok: forall sg, sig_res sg = Xptr -> extcall_properties alloc_init_sem sg.
Proof.
  intros sg RES; constructor; intros.
  (* well typed *)
  - inv H. rewrite RES. simpl. auto.
  (* symbols preserved *)
  - inv H0. econstructor; eauto.
  (* valid block *)
  - inv H. unfold Mem.valid_block. rewrite (store_list_nextblock _ _ _ _ H3).
    exploit Mem.valid_block_alloc; eauto.
  (* max perm *)
  - inv H. exploit Mem.perm_alloc_inv. eauto. eapply store_list_perm; eauto.
    rewrite dec_eq_false. auto.
    apply Mem.valid_not_valid_diff with m1; eauto with mem.
  (* readonly *)
  - inv H. eapply unchanged_on_readonly; eauto. eapply alloc_store_list_unchanged; eauto.
  (* mem extends *)
  - inv H. pose proof (spec_args _ _ H2) as NA.
    rewrite (numeric_lessdef_list _ _ NA H1).
    exploit Mem.alloc_extends; eauto. apply Z.le_refl. apply Z.le_refl.
    intros (m3' & A & B).
    exploit store_list_extends; eauto. intros (m2' & C & D).
    exists (Vptr b Ptrofs.zero), m2'. intuition auto.
    econstructor; eauto.
    eapply alloc_store_list_unchanged; eauto.
  (* mem inject *)
  - inv H0. pose proof (spec_args _ _ H3) as NA.
    rewrite (numeric_inject_list _ _ _ NA H2).
    exploit Mem.alloc_parallel_inject; eauto. apply Z.le_refl. apply Z.le_refl.
    intros (f' & m3' & b' & ALLOC & A & B & C & D).
    exploit (store_list_inject f' (object_stores sz l) m0 m3' b b' m2 A C).
    eapply object_stores_numeric; eauto. exact H5.
    intros (m2' & E & G).
    exists f', (Vptr b' Ptrofs.zero), m2'. intuition auto.
    + econstructor; eauto.
    + econstructor. eauto. rewrite Ptrofs.add_zero. auto.
    + eapply alloc_store_list_unchanged; eauto.
    + eapply alloc_store_list_unchanged; eauto.
    + red; intros b1 b2 delta F1 F2. destruct (eq_block b1 b).
      * subst b1. rewrite C in F2. inv F2.
        split; eapply Mem.fresh_block_alloc; eauto.
      * rewrite D in F2 by auto. congruence.
  (* trace length *)
  - inv H; simpl; lia.
  (* receptive *)
  - inv H. inv H0. do 2 eexists. econstructor; eauto.
  (* determ *)
  - inv H. inv H0.
    match goal with
    | S1: spec ?a = Some _, S2: spec ?a = Some _ |- _ => rewrite S1 in S2; inv S2
    end.
    match goal with
    | A1: Mem.alloc ?m ?lo ?hi = _, A2: Mem.alloc ?m ?lo ?hi = _ |- _ => rewrite A1 in A2; inv A2
    end.
    match goal with
    | S1: store_list ?m ?b ?l = _, S2: store_list ?m ?b ?l = _ |- _ => rewrite S1 in S2; inv S2
    end.
    split. constructor. auto.
Qed.

End ALLOC_INIT.

(** A semantics applied to arguments computed from the actual ones. *)
Section MAP_ARGS.

Variable base: extcall_sem.
Variable sg0: signature.
Hypothesis base_ok: extcall_properties base sg0.
Variable g: list val -> option (list val).
Hypothesis g_inject: forall j args a args',
  g args = Some a -> Val.inject_list j args args' ->
  exists a', g args' = Some a' /\ Val.inject_list j a a'.
Hypothesis g_lessdef: forall args a args',
  g args = Some a -> Val.lessdef_list args args' ->
  exists a', g args' = Some a' /\ Val.lessdef_list a a'.

Definition map_args_sem : extcall_sem :=
  fun ge args m t v m' => exists a, g args = Some a /\ base ge a m t v m'.

Lemma map_args_sem_ok: forall sg, sig_res sg = sig_res sg0 -> extcall_properties map_args_sem sg.
Proof.
  intros sg RES; constructor; unfold map_args_sem; intros.
  - destruct H as (a & G & B). rewrite RES. eapply (ec_well_typed base_ok); eauto.
  - destruct H0 as (a & G & B). exists a; split; auto.
    eapply (ec_symbols_preserved base_ok); eauto.
  - destruct H as (a & G & B). eapply (ec_valid_block base_ok); eauto.
  - destruct H as (a & G & B). eapply (ec_max_perm base_ok); eauto.
  - destruct H as (a & G & B). eapply (ec_readonly base_ok); eauto.
  - destruct H as (a & G & B). destruct (g_lessdef _ _ _ G H1) as (a' & G' & L).
    exploit (ec_mem_extends base_ok); eauto. intros (v' & m2' & B' & R).
    exists v', m2'. split; [exists a'; auto | exact R].
  - destruct H0 as (a & G & B). destruct (g_inject _ _ _ _ G H2) as (a' & G' & L).
    exploit (ec_mem_inject base_ok); eauto. intros (f' & v' & m2' & B' & R).
    exists f', v', m2'. split; [exists a'; auto | exact R].
  - destruct H as (a & G & B). eapply (ec_trace_length base_ok); eauto.
  - destruct H as (a & G & B). exploit (ec_receptive base_ok); eauto.
    intros (v2 & m2 & B2). exists v2, m2, a; auto.
  - destruct H as (a & G & B), H0 as (a' & G' & B'). rewrite G in G'. inv G'.
    eapply (ec_determ base_ok); eauto.
Qed.

End MAP_ARGS.

(** A semantics restricted to arguments and memories satisfying a guard
  that is preserved by extensions and injections. *)
Section GUARD.

Variable base: extcall_sem.
Variable sg0: signature.
Hypothesis base_ok: extcall_properties base sg0.
Variable G: list val -> mem -> Prop.
Hypothesis G_inject: forall j args m m' args',
  G args m -> Mem.inject j m m' -> Val.inject_list j args args' -> G args' m'.
Hypothesis G_extends: forall args m m' args',
  G args m -> Mem.extends m m' -> Val.lessdef_list args args' -> G args' m'.

Definition guard_sem : extcall_sem :=
  fun ge args m t v m' => G args m /\ base ge args m t v m'.

Lemma guard_sem_ok: forall sg, sig_res sg = sig_res sg0 -> extcall_properties guard_sem sg.
Proof.
  intros sg RES; constructor; unfold guard_sem; intros.
  - destruct H as (A & B). rewrite RES. eapply (ec_well_typed base_ok); eauto.
  - destruct H0 as (A & B). split; auto. eapply (ec_symbols_preserved base_ok); eauto.
  - destruct H as (A & B). eapply (ec_valid_block base_ok); eauto.
  - destruct H as (A & B). eapply (ec_max_perm base_ok); eauto.
  - destruct H as (A & B). eapply (ec_readonly base_ok); eauto.
  - destruct H as (A & B).
    exploit (ec_mem_extends base_ok); eauto. intros (v' & m2' & B' & R).
    exists v', m2'. split; [split; [eapply G_extends; eauto | exact B'] | exact R].
  - destruct H0 as (A & B).
    exploit (ec_mem_inject base_ok); eauto. intros (f' & v' & m2' & B' & R).
    exists f', v', m2'. split; [split; [eapply G_inject; eauto | exact B'] | exact R].
  - destruct H as (A & B). eapply (ec_trace_length base_ok); eauto.
  - destruct H as (A & B). exploit (ec_receptive base_ok); eauto.
    intros (v2 & m2 & B2). exists v2, m2; auto.
  - destruct H as (A & B), H0 as (A' & B'). eapply (ec_determ base_ok); eauto.
Qed.

End GUARD.

(** Agreement of the numeric values loaded at offsets of two pointers.
  Injections and extensions give it, and every check of an object header
  below only needs it. *)
Definition loads_agree (m: mem) (p: val) (m': mem) (p': val) : Prop :=
  forall chunk k v,
  Mem.loadv chunk m (Val.offset_ptr p k) = Some v -> numeric v ->
  Mem.loadv chunk m' (Val.offset_ptr p' k) = Some v.

Lemma loads_agree_inject: forall j m m' p p',
  Mem.inject j m m' -> Val.inject j p p' -> loads_agree m p m' p'.
Proof.
  intros j m m' p p' I P chunk k v L N.
  exploit Mem.loadv_inject; eauto. apply Val.offset_ptr_inject; eauto.
  intros (v' & L' & V). rewrite (numeric_inject _ _ _ N V) in L'. exact L'.
Qed.

Lemma loads_agree_extends: forall m m' p p',
  Mem.extends m m' -> Val.lessdef p p' -> loads_agree m p m' p'.
Proof.
  intros m m' p p' E P chunk k v L N.
  exploit (Mem.loadv_extends chunk m m' (Val.offset_ptr p k) (Val.offset_ptr p' k)); eauto.
  inv P; simpl; auto.
  intros (v' & L' & V). rewrite (numeric_lessdef _ _ N V) in L'. exact L'.
Qed.

(** ** Lean 4.35 objects

  x86-64 layout of lean.h 4.35 with the release configuration
  ([LEAN_MIMALLOC] is defined in the toolchain's lean/config.h): an object
  of [sz] bytes occupies [lean_align sz LEAN_OBJECT_SIZE_DELTA] bytes
  ([lean_alloc_small_object]), its header is [m_rc = 1] at offset 0 and at
  offset 4 the 32-bit word with [m_cs_sz] (the aligned size, bits 0-15),
  [m_other] (bits 16-23) and [m_tag] (bits 24-31); [lean_alloc_ctor_memory]
  zeroes the last word when the size was rounded up.  Every constant of
  lean.h used here ([lean_max_ctor_tag] and the other limits, the tags,
  the offsets and bit positions of the header fields, [sizeof] of
  [lean_ctor_object]) is a definition of LeanHeaderConstants.v, which
  audit/fixtures/header_constants.py generates from the pinned lean.h. *)

(** [lean_align sz LEAN_OBJECT_SIZE_DELTA]. *)
Definition object_size (sz: Z) : Z := align sz lean_object_size_delta.

(** The header word at offset [lean_header_word_offset]. *)
Definition header_word (cs_sz other tag: Z) : int :=
  Int.repr (cs_sz * two_p lean_object_m_cs_sz_bit + other * two_p lean_object_m_other_bit
            + tag * two_p lean_object_m_tag_bit).

(** [lean_set_st_header o tag other] on an object of aligned size [sz]. *)
Definition header_stores (sz other tag: Z) : list (memory_chunk * Z * val) :=
  (Mint32, lean_object_m_rc_offset, Vint Int.one)
  :: (Mint32, lean_header_word_offset, Vint (header_word sz other tag)) :: nil.

(** The zeroed last word of [lean_alloc_ctor_memory]. *)
Definition padding_stores (sz: Z) : list (memory_chunk * Z * val) :=
  if Z.ltb sz (object_size sz) then (Mint64, object_size sz - 8, Vlong Int64.zero) :: nil else nil.

(** [lean_alloc_ctor(tag, num_objs, scalar_sz)] within the bounds lean.h
  asserts: the aligned size and the stores into the fresh object. *)
Definition ctor_spec (args: list val) : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vint tag :: Vint no :: Vint ss :: nil =>
      if Z.leb (Int.unsigned tag) lean_max_ctor_tag
         && Z.ltb (Int.unsigned no) lean_max_ctor_fields
         && Z.ltb (Int.unsigned ss) lean_max_ctor_scalars_size
      then
        let sz := lean_ctor_object_size + 8 * Int.unsigned no + Int.unsigned ss in
        Some (Ptrofs.repr (object_size sz),
              padding_stores sz ++ header_stores (object_size sz) (Int.unsigned no) (Int.unsigned tag))
      else None
  | _ => None
  end.

(** The size of a constructor object with one field: 16 bytes. *)
Definition io_ok_unit_size : Z := lean_ctor_object_size + 8.

(** [lean_io_result_mk_ok(lean_box(0))]: a constructor with tag 0 and one
  field holding the scalar [lean_box(0)] (the value 1), 16 bytes. *)
Definition io_ok_unit_stores : list (memory_chunk * Z * val) :=
  header_stores io_ok_unit_size 1 0 ++ (Mptr, lean_ctor_object_m_objs_offset, Vlong Int64.one) :: nil.

(** A module initializer [initialize_M(uint8_t builtin)] that succeeds. *)
Definition initializer_spec (args: list val) : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vint _ :: nil => Some (Ptrofs.repr io_ok_unit_size, io_ok_unit_stores)
  | _ => None
  end.

Lemma ctor_spec_args: forall args r, ctor_spec args = Some r -> Forall numeric args.
Proof.
  unfold ctor_spec; intros args r S.
  destruct args as [|[] [|[] [|[] []]]]; try discriminate.
  repeat constructor.
Qed.

Lemma ctor_spec_stores: forall args sz l, ctor_spec args = Some (sz, l) -> stores_numeric l.
Proof.
  unfold ctor_spec; intros args sz l S.
  destruct args as [|[] [|[] [|[] []]]]; try discriminate.
  destruct (_ && _ && _); inv S.
  unfold padding_stores; destruct (Z.ltb _ _); repeat constructor.
Qed.

Lemma initializer_spec_args: forall args r, initializer_spec args = Some r -> Forall numeric args.
Proof.
  unfold initializer_spec; intros args r S.
  destruct args as [|[] []]; try discriminate. repeat constructor.
Qed.

Lemma initializer_spec_stores: forall args sz l,
  initializer_spec args = Some (sz, l) -> stores_numeric l.
Proof.
  unfold initializer_spec; intros args sz l S.
  destruct args as [|[] []]; inv S. repeat constructor.
Qed.

(** The [i]-th to [i + n - 1]-th fields of the object at [p] hold scalars
  (boxed values, [lean_is_scalar]: the low bit is set).  [loadv] is
  [Mem.loadv], or its executable copy [loadv_x] in the oracle. *)
Fixpoint scalar_fields (loadv: memory_chunk -> mem -> val -> option val)
    (m: mem) (p: val) (i: Z) (n: nat) : bool :=
  match n with
  | O => true
  | S n' =>
      match loadv Mptr m (Val.offset_ptr p (Ptrofs.repr (lean_ctor_object_m_objs_offset + 8 * i))) with
      | Some (Vlong x) => Int64.testbit x 0 && scalar_fields loadv m p (i + 1) n'
      | _ => false
      end
  end.

(** The object at [p] has reference count 1, is a constructor
  ([m_tag <= LeanMaxCtorTag]) and its [m_other] fields are scalars: then
  [lean_dec_ref] frees it and nothing else. *)
Definition unshared_scalar_ctor (loadv: memory_chunk -> mem -> val -> option val)
    (m: mem) (p: val) : bool :=
  match loadv Mint32 m (Val.offset_ptr p Ptrofs.zero),
        loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_other_offset)),
        loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset)) with
  | Some (Vint rc), Some (Vint other), Some (Vint tag) =>
      Int.eq rc Int.one && Z.leb (Int.unsigned tag) lean_max_ctor_tag
      && scalar_fields loadv m p 0 (Z.to_nat (Int.unsigned other))
  | _, _, _ => false
  end.

Lemma scalar_fields_agree: forall n i m p m' p',
  loads_agree m p m' p' ->
  scalar_fields Mem.loadv m p i n = true -> scalar_fields Mem.loadv m' p' i n = true.
Proof.
  induction n as [|n IH]; simpl; intros i m p m' p' A S; auto.
  destruct (Mem.loadv Mptr m _) as [v|] eqn:L; try discriminate.
  destruct v; try discriminate.
  rewrite (A _ _ _ L I). apply andb_true_iff in S as [S1 S2].
  rewrite S1. simpl. eauto.
Qed.

Lemma unshared_scalar_ctor_agree: forall m p m' p',
  loads_agree m p m' p' ->
  unshared_scalar_ctor Mem.loadv m p = true -> unshared_scalar_ctor Mem.loadv m' p' = true.
Proof.
  unfold unshared_scalar_ctor; intros m p m' p' A S.
  destruct (Mem.loadv Mint32 m _) as [[]|] eqn:L1; try discriminate.
  destruct (Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_other_offset))) as [[]|] eqn:L2;
    try discriminate.
  destruct (Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset))) as [[]|] eqn:L3;
    try discriminate.
  rewrite (A _ _ _ L1 I), (A _ _ _ L2 I), (A _ _ _ L3 I).
  apply andb_true_iff in S as [S1 S2]. rewrite S1. simpl.
  eapply scalar_fields_agree; eauto.
Qed.

(** *** The constructor tag bound at its boundary

  lean.h 4.35 defines [LeanMaxCtorTag] as 243 and [LeanPromise] as 244
  (LeanHeaderConstants.v), and [lean_alloc_ctor] asserts
  [tag <= LeanMaxCtorTag].  The allocation contract accepts tag 243 and
  rejects every larger tag, in particular the promise tag; the release
  predicate accepts an unshared object with tag 243 and no fields and
  rejects every object whose tag byte is larger than 243. *)

Lemma lean_max_ctor_tag_promise: lean_max_ctor_tag = 243 /\ lean_promise_tag = 244
  /\ lean_promise_tag = lean_max_ctor_tag + 1.
Proof. vm_compute. auto. Qed.

Lemma ctor_spec_max_ctor_tag: forall no ss,
  Int.unsigned no < lean_max_ctor_fields -> Int.unsigned ss < lean_max_ctor_scalars_size ->
  ctor_spec (Vint (Int.repr lean_max_ctor_tag) :: Vint no :: Vint ss :: nil) <> None.
Proof.
  intros no ss N S. unfold ctor_spec.
  rewrite Int.unsigned_repr by (vm_compute; split; congruence).
  rewrite Z.leb_refl. apply Z.ltb_lt in N. apply Z.ltb_lt in S. rewrite N, S. simpl. congruence.
Qed.

Lemma ctor_spec_above_max_ctor_tag: forall tag no ss,
  lean_max_ctor_tag < Int.unsigned tag ->
  ctor_spec (Vint tag :: Vint no :: Vint ss :: nil) = None.
Proof.
  intros tag no ss T. unfold ctor_spec.
  replace (Z.leb (Int.unsigned tag) lean_max_ctor_tag) with false
    by (symmetry; apply Z.leb_gt; exact T).
  reflexivity.
Qed.

Lemma ctor_spec_promise_tag: forall no ss,
  ctor_spec (Vint (Int.repr lean_promise_tag) :: Vint no :: Vint ss :: nil) = None.
Proof. intros. apply ctor_spec_above_max_ctor_tag. vm_compute. reflexivity. Qed.

Lemma unshared_scalar_ctor_max_ctor_tag: forall loadv m p,
  loadv Mint32 m (Val.offset_ptr p Ptrofs.zero) = Some (Vint Int.one) ->
  loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_other_offset))
    = Some (Vint Int.zero) ->
  loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset))
    = Some (Vint (Int.repr lean_max_ctor_tag)) ->
  unshared_scalar_ctor loadv m p = true.
Proof.
  intros loadv m p R O T. unfold unshared_scalar_ctor. rewrite R, O, T. vm_compute. reflexivity.
Qed.

Lemma unshared_scalar_ctor_above_max_ctor_tag: forall loadv m p tag,
  loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset))
    = Some (Vint tag) ->
  lean_max_ctor_tag < Int.unsigned tag ->
  unshared_scalar_ctor loadv m p = false.
Proof.
  intros loadv m p tag T B. unfold unshared_scalar_ctor. rewrite T.
  destruct (loadv Mint32 m _) as [[]|]; auto.
  destruct (loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_other_offset)))
    as [[]|]; auto.
  replace (Z.leb (Int.unsigned tag) lean_max_ctor_tag) with false
    by (symmetry; apply Z.leb_gt; exact B).
  rewrite andb_false_r. reflexivity.
Qed.

Lemma unshared_scalar_ctor_promise_tag: forall loadv m p,
  loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset))
    = Some (Vint (Int.repr lean_promise_tag)) ->
  unshared_scalar_ctor loadv m p = false.
Proof.
  intros loadv m p T. eapply unshared_scalar_ctor_above_max_ctor_tag; eauto.
  vm_compute. reflexivity.
Qed.

(** ** The functions without effect on program memory *)

(** [lean_initialize], [lean_initialize_runtime_module],
  [lean_io_mark_end_initialization], [lean_init_task_manager],
  [lean_finalize_task_manager]: they change only the runtime's own state. *)
Definition no_args_result (args: list val) (m: mem) : option val :=
  match args with nil => Some Vundef | _ => None end.

(** [lean_setup_args(argc, argv)] returns [uv_setup_args(argc, argv)], which
  returns [argv] when [argc <= 0]. *)
Definition setup_args_result (args: list val) (m: mem) : option val :=
  match args with
  | Vint argc :: argv :: nil =>
      if Z.leb (Int.signed argc) 0 then
        match argv with Vlong _ | Vptr _ _ => Some argv | _ => None end
      else None
  | _ => None
  end.

(** [lean_box_uint32(n) = lean_box(n) = (n << 1) | 1] on 64-bit. *)
Definition box_uint32_result (args: list val) (m: mem) : option val :=
  match args with
  | Vint n :: nil => Some (Vlong (Int64.repr (2 * Int.unsigned n + 1)))
  | _ => None
  end.

(** The widths of the [UInt8] and [UInt16] functions of lean.h. *)
Inductive small_width : Type := width8 | width16.

(** The number of bits of a width. *)
Definition width_bits (w: small_width) : Z :=
  match w with width8 => 8 | width16 => 16 end.

(** The CompCert type of an argument or result of a width: [uint8_t] or
  [uint16_t]. *)
Definition width_xtype (w: small_width) : xtype :=
  match w with width8 => Xint8unsigned | width16 => Xint16unsigned end.

(** The value of [x] as an unsigned integer of width [w]: its low
  [width_bits w] bits. *)
Definition width_zext (w: small_width) (x: int) : int := Int.zero_ext (width_bits w) x.

(** The shapes of the [UInt32], [UInt64], [USize], [UInt8] and [UInt16]
  functions of lean.h with a contract, with the operation on [int] or
  [int64] that the body computes; on x86-64 a [USize] function has the
  shape of the [UInt64] function of the same name. *)
Inductive uint_function : Type :=
  (** [uint32_t f(uint32_t a, uint32_t b)] returning [op a b]. *)
  | uint32_binary (op: int -> int -> int)
  (** [uint32_t f(uint32_t a)] returning [op a]. *)
  | uint32_unary (op: int -> int)
  (** [uint8_t f(uint32_t a, uint32_t b)] returning 1 if [op a b] and 0
      otherwise. *)
  | uint32_compare (op: int -> int -> bool)
  (** [uint64_t f(uint64_t a, uint64_t b)] returning [op a b]. *)
  | uint64_binary (op: int64 -> int64 -> int64)
  (** [uint64_t f(uint64_t a)] returning [op a]. *)
  | uint64_unary (op: int64 -> int64)
  (** [uint8_t f(uint64_t a, uint64_t b)] returning 1 if [op a b] and 0
      otherwise. *)
  | uint64_compare (op: int64 -> int64 -> bool)
  (** [uint32_t f(uint64_t a)] returning [op a]. *)
  | uint64_narrow (op: int64 -> int)
  (** [t f(t a, t b)], for [t] the type of width [w], returning the low
      bits of [op] applied to the low bits of [a] and [b]. *)
  | small_binary (w: small_width) (op: int -> int -> int)
  (** [t f(t a)] returning the low bits of [op] applied to the low bits of
      [a]. *)
  | small_unary (w: small_width) (op: int -> int)
  (** [uint8_t f(t a, t b)] returning 1 if [op] holds of the low bits of
      [a] and [b], and 0 otherwise. *)
  | small_compare (w: small_width) (op: int -> int -> bool)
  (** [uint32_t f(t a)] returning the low bits of [a]. *)
  | small_widen (w: small_width).

(** A [UInt32] binary operation of lean.h: [op a b] on two [int]
  arguments. *)
Definition uint32_binary_result (op: int -> int -> int) (args: list val) (m: mem)
    : option val :=
  match args with
  | Vint a :: Vint b :: nil => Some (Vint (op a b))
  | _ => None
  end.

(** A [UInt32] unary operation of lean.h: [op a]. *)
Definition uint32_unary_result (op: int -> int) (args: list val) (m: mem) : option val :=
  match args with
  | Vint a :: nil => Some (Vint (op a))
  | _ => None
  end.

(** A [UInt32] comparison of lean.h: 1 if [op a b], else 0. *)
Definition uint32_compare_result (op: int -> int -> bool) (args: list val) (m: mem)
    : option val :=
  match args with
  | Vint a :: Vint b :: nil => Some (Vint (if op a b then Int.one else Int.zero))
  | _ => None
  end.

(** A [UInt64] binary operation of lean.h: [op a b] on two [int64]
  arguments. *)
Definition uint64_binary_result (op: int64 -> int64 -> int64) (args: list val) (m: mem)
    : option val :=
  match args with
  | Vlong a :: Vlong b :: nil => Some (Vlong (op a b))
  | _ => None
  end.

(** A [UInt64] unary operation of lean.h: [op a]. *)
Definition uint64_unary_result (op: int64 -> int64) (args: list val) (m: mem) : option val :=
  match args with
  | Vlong a :: nil => Some (Vlong (op a))
  | _ => None
  end.

(** A [UInt64] comparison of lean.h: 1 if [op a b], else 0. *)
Definition uint64_compare_result (op: int64 -> int64 -> bool) (args: list val) (m: mem)
    : option val :=
  match args with
  | Vlong a :: Vlong b :: nil => Some (Vint (if op a b then Int.one else Int.zero))
  | _ => None
  end.

(** A [UInt64] function of lean.h with a [uint32_t] result: [op a]. *)
Definition uint64_narrow_result (op: int64 -> int) (args: list val) (m: mem) : option val :=
  match args with
  | Vlong a :: nil => Some (Vint (op a))
  | _ => None
  end.

(** A [UInt8] or [UInt16] binary operation of lean.h: C promotes the
  arguments to [int], so the body computes [op] on their low bits; the
  [return] converts to the result type, which keeps the low bits. *)
Definition small_binary_result (w: small_width) (op: int -> int -> int) (args: list val)
    (m: mem) : option val :=
  match args with
  | Vint a :: Vint b :: nil => Some (Vint (width_zext w (op (width_zext w a) (width_zext w b))))
  | _ => None
  end.

(** A [UInt8] or [UInt16] unary operation of lean.h, in the same way. *)
Definition small_unary_result (w: small_width) (op: int -> int) (args: list val) (m: mem)
    : option val :=
  match args with
  | Vint a :: nil => Some (Vint (width_zext w (op (width_zext w a))))
  | _ => None
  end.

(** A [UInt8] or [UInt16] comparison of lean.h: 1 if [op] holds of the low
  bits of the arguments, else 0. *)
Definition small_compare_result (w: small_width) (op: int -> int -> bool) (args: list val)
    (m: mem) : option val :=
  match args with
  | Vint a :: Vint b :: nil =>
      Some (Vint (if op (width_zext w a) (width_zext w b) then Int.one else Int.zero))
  | _ => None
  end.

(** The cast [(uint32_t)a] of a [UInt8] or [UInt16] argument: its low bits. *)
Definition small_widen_result (w: small_width) (args: list val) (m: mem) : option val :=
  match args with
  | Vint a :: nil => Some (Vint (width_zext w a))
  | _ => None
  end.

Definition uint_function_result (f: uint_function) : list val -> mem -> option val :=
  match f with
  | uint32_binary op => uint32_binary_result op
  | uint32_unary op => uint32_unary_result op
  | uint32_compare op => uint32_compare_result op
  | uint64_binary op => uint64_binary_result op
  | uint64_unary op => uint64_unary_result op
  | uint64_compare op => uint64_compare_result op
  | uint64_narrow op => uint64_narrow_result op
  | small_binary w op => small_binary_result w op
  | small_unary w op => small_unary_result w op
  | small_compare w op => small_compare_result w op
  | small_widen w => small_widen_result w
  end.

(** [lean_mark_persistent(o)] on a scalar does nothing. *)
Definition mark_persistent_result (args: list val) (m: mem) : option val :=
  match args with
  | Vlong n :: nil => if Int64.testbit n 0 then Some Vundef else None
  | _ => None
  end.

(** [lean_io_result_is_error(r) = (lean_ptr_tag(r) == 1)], where
  [lean_ptr_tag] reads [m_tag], the byte at offset 7. *)
Definition is_error_result (loadv: memory_chunk -> mem -> val -> option val)
    (args: list val) (m: mem) : option val :=
  match args with
  | p :: nil =>
      match loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset)) with
      | Some (Vint t) => Some (Vint (if Int.eq t Int.one then Int.one else Int.zero))
      | _ => None
      end
  | _ => None
  end.

Ltac args_inv :=
  repeat match goal with
  | H: Val.lessdef_list (_ :: _) _ |- _ => inv H
  | H: Val.lessdef_list nil _ |- _ => inv H
  | H: Val.inject_list _ (_ :: _) _ |- _ => inv H
  | H: Val.inject_list _ nil _ |- _ => inv H
  | H: Val.lessdef (Vint _) _ |- _ => inv H
  | H: Val.lessdef (Vlong _) _ |- _ => inv H
  | H: Val.lessdef (Vptr _ _) _ |- _ => inv H
  | H: Val.inject _ (Vint _) _ |- _ => inv H
  | H: Val.inject _ (Vlong _) _ |- _ => inv H
  end.

Lemma no_args_result_ok: forall sg, sig_res sg = Xvoid ->
  extcall_properties (readonly_sem no_args_result) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xvoid); auto; unfold no_args_result.
  - intros args m v F. destruct args; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args; inv F. args_inv. eauto.
Qed.

Lemma setup_args_result_ok: forall sg, sig_res sg = Xptr ->
  extcall_properties (readonly_sem setup_args_result) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xptr); auto; unfold setup_args_result.
  - intros args m v F. destruct args as [|[] [|w []]]; try discriminate.
    destruct (Z.leb _ _); try discriminate. destruct w; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] [|w []]]; try discriminate.
    args_inv. destruct (Z.leb _ _); try discriminate.
    destruct w; try discriminate; inv F; args_inv; eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|w []]]; try discriminate.
    args_inv. destruct (Z.leb _ _); try discriminate.
    destruct w; try discriminate; inv F; args_inv; eauto.
    match goal with H: Val.inject _ (Vptr _ _) ?w |- _ => inv H end.
    eexists; split; [reflexivity | econstructor; eauto].
Qed.

Lemma box_uint32_result_ok: forall sg, sig_res sg = Xptr ->
  extcall_properties (readonly_sem box_uint32_result) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xptr); auto; unfold box_uint32_result.
  - intros args m v F. destruct args as [|[] []]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma uint32_binary_result_ok: forall op sg, sig_res sg = Xint ->
  extcall_properties (readonly_sem (uint32_binary_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint); auto; unfold uint32_binary_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma uint32_unary_result_ok: forall op sg, sig_res sg = Xint ->
  extcall_properties (readonly_sem (uint32_unary_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint); auto; unfold uint32_unary_result.
  - intros args m v F. destruct args as [|[] []]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma uint32_compare_result_ok: forall op sg, sig_res sg = Xint8unsigned ->
  extcall_properties (readonly_sem (uint32_compare_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint8unsigned); auto; unfold uint32_compare_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F; simpl.
    destruct (op _ _); reflexivity.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma uint64_binary_result_ok: forall op sg, sig_res sg = Xlong ->
  extcall_properties (readonly_sem (uint64_binary_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xlong); auto; unfold uint64_binary_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma uint64_unary_result_ok: forall op sg, sig_res sg = Xlong ->
  extcall_properties (readonly_sem (uint64_unary_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xlong); auto; unfold uint64_unary_result.
  - intros args m v F. destruct args as [|[] []]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma uint64_compare_result_ok: forall op sg, sig_res sg = Xint8unsigned ->
  extcall_properties (readonly_sem (uint64_compare_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint8unsigned); auto; unfold uint64_compare_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F; simpl.
    destruct (op _ _); reflexivity.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma uint64_narrow_result_ok: forall op sg, sig_res sg = Xint ->
  extcall_properties (readonly_sem (uint64_narrow_result op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint); auto; unfold uint64_narrow_result.
  - intros args m v F. destruct args as [|[] []]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma width_zext_typed: forall w x, Val.has_rettype (Vint (width_zext w x)) (width_xtype w).
Proof.
  intros [] x; simpl; unfold width_zext; simpl; symmetry; apply Int.zero_ext_idem; lia.
Qed.

Lemma small_binary_result_ok: forall w op sg, sig_res sg = width_xtype w ->
  extcall_properties (readonly_sem (small_binary_result w op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ (width_xtype w)); auto; unfold small_binary_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F. apply width_zext_typed.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma small_unary_result_ok: forall w op sg, sig_res sg = width_xtype w ->
  extcall_properties (readonly_sem (small_unary_result w op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ (width_xtype w)); auto; unfold small_unary_result.
  - intros args m v F. destruct args as [|[] []]; inv F. apply width_zext_typed.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma small_compare_result_ok: forall w op sg, sig_res sg = Xint8unsigned ->
  extcall_properties (readonly_sem (small_compare_result w op)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint8unsigned); auto; unfold small_compare_result.
  - intros args m v F. destruct args as [|[] [|[] []]]; inv F; simpl.
    destruct (op _ _); reflexivity.
  - intros args m v m' args' F E L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] [|[] []]]; inv F. args_inv. eauto.
Qed.

Lemma small_widen_result_ok: forall w sg, sig_res sg = Xint ->
  extcall_properties (readonly_sem (small_widen_result w)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xint); auto; unfold small_widen_result.
  - intros args m v F. destruct args as [|[] []]; inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; inv F. args_inv. eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; inv F. args_inv. eauto.
Qed.

Lemma mark_persistent_result_ok: forall sg, sig_res sg = Xvoid ->
  extcall_properties (readonly_sem mark_persistent_result) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xvoid); auto; unfold mark_persistent_result.
  - intros args m v F. destruct args as [|[] []]; try discriminate.
    destruct (Int64.testbit _ _); inv F; simpl; auto.
  - intros args m v m' args' F E L. destruct args as [|[] []]; try discriminate.
    args_inv. destruct (Int64.testbit _ _); inv F; eauto.
  - intros j args m v m' args' F I L. destruct args as [|[] []]; try discriminate.
    args_inv. destruct (Int64.testbit _ _); inv F; eauto.
Qed.

Lemma is_error_result_ok: forall sg, sig_res sg = Xbool ->
  extcall_properties (readonly_sem (is_error_result Mem.loadv)) sg.
Proof.
  intros; apply (readonly_sem_ok _ Xbool); auto; unfold is_error_result.
  - intros args m v F. destruct args as [|p []]; try discriminate.
    destruct (Mem.loadv _ _ _) as [[]|]; inv F. simpl.
    destruct (Int.eq _ _); auto.
  - intros args m v m' args' F E L. destruct args as [|p []]; try discriminate.
    inv L. match goal with H: Val.lessdef_list nil _ |- _ => inv H end.
    destruct (Mem.loadv Mint8unsigned m _) as [[]|] eqn:LD; try discriminate.
    match goal with H: Val.lessdef p _ |- _ =>
      rewrite (loads_agree_extends _ _ _ _ E H _ _ _ LD I) end.
    inv F. eauto.
  - intros j args m v m' args' F I L. destruct args as [|p []]; try discriminate.
    inv L. match goal with H: Val.inject_list _ nil _ |- _ => inv H end.
    destruct (Mem.loadv Mint8unsigned m _) as [[]|] eqn:LD; try discriminate.
    match goal with H: Val.inject _ p _ |- _ =>
      rewrite (loads_agree_inject _ _ _ _ _ I H _ _ _ LD Logic.I) end.
    inv F. eauto.
Qed.

(** ** The functions that change program memory *)

Lemma ctor_alloc_ok: forall sg, sig_res sg = Xptr -> extcall_properties (alloc_init_sem ctor_spec) sg.
Proof. intros sg R; exact (alloc_init_sem_ok ctor_spec ctor_spec_args ctor_spec_stores sg R). Qed.

Lemma initializer_alloc_ok: forall sg, sig_res sg = Xptr ->
  extcall_properties (alloc_init_sem initializer_spec) sg.
Proof.
  intros sg R.
  exact (alloc_init_sem_ok initializer_spec initializer_spec_args initializer_spec_stores sg R).
Qed.

Local Open Scope asttyp_scope.

(** The address of field [i] of an object: [lean_ctor_obj_cptr(o) + i]. *)
Definition field_offset (i: int) : ptrofs :=
  Ptrofs.repr (lean_ctor_object_m_objs_offset + 8 * Int.unsigned i).

(** [lean_ctor_set(o, i, v)] is the store of [v] at field [i] of [o]. *)
Definition ctor_set_args (args: list val) : option (list val) :=
  match args with
  | Vptr b o :: Vint i :: x :: nil => Some (Vptr b (Ptrofs.add o (field_offset i)) :: x :: nil)
  | _ => None
  end.

Definition ctor_set_sem : extcall_sem := map_args_sem (volatile_store_sem Mptr) ctor_set_args.

Lemma ctor_set_sem_ok: forall sg, sig_res sg = Xvoid -> extcall_properties ctor_set_sem sg.
Proof.
  intros sg RES.
  apply (map_args_sem_ok (volatile_store_sem Mptr) [Xptr; xtype_of_chunk Mptr ---> Xvoid]
           (volatile_store_ok Mptr)); auto; unfold ctor_set_args.
  - intros j args a args' G L.
    destruct args as [|[] [|[] [|x []]]]; try discriminate. inv G.
    inv L. match goal with H: Val.inject _ (Vptr _ _) _ |- _ => inv H end. args_inv.
    eexists; split; [reflexivity|]. constructor; auto. econstructor; eauto.
    rewrite !Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut.
  - intros args a args' G L.
    destruct args as [|[] [|[] [|x []]]]; try discriminate. inv G.
    args_inv. eexists; split; [reflexivity|]. repeat constructor; auto.
Qed.

(** [lean_dec_ref(o)] on an unshared constructor whose fields are scalars
  frees [o] (the [rc == 1] branch of [lean_dec_ref_cold], whose recursive
  decrements skip scalars). *)
Definition dec_ref_guard (args: list val) (m: mem) : Prop :=
  match args with
  | p :: nil => unshared_scalar_ctor Mem.loadv m p = true
  | _ => False
  end.

Definition dec_ref_sem : extcall_sem := guard_sem extcall_free_sem dec_ref_guard.

Lemma dec_ref_sem_ok: forall sg, sig_res sg = Xvoid -> extcall_properties dec_ref_sem sg.
Proof.
  intros sg RES.
  apply (guard_sem_ok extcall_free_sem [Xptr ---> Xvoid] extcall_free_ok); auto;
    unfold dec_ref_guard.
  - intros j args m m' args' G I L. destruct args as [|p []]; try contradiction.
    inv L. match goal with H: Val.inject_list _ nil _ |- _ => inv H end.
    eapply unshared_scalar_ctor_agree; eauto. eapply loads_agree_inject; eauto.
  - intros args m m' args' G E L. destruct args as [|p []]; try contradiction.
    inv L. match goal with H: Val.lessdef_list nil _ |- _ => inv H end.
    eapply unshared_scalar_ctor_agree; eauto. eapply loads_agree_extends; eauto.
Qed.

(** ** Signatures, as in the declarations LeanCodegen exports *)


Definition sig_unproto_void : signature :=
  {| sig_args := nil; sig_res := Xvoid;
     sig_cc := {| cc_vararg := None; cc_unproto := true; cc_structret := false |} |}.
Definition sig_void : signature := mksignature nil Xvoid cc_default.
Definition sig_setup_args : signature := [Xint; Xptr ---> Xptr].
Definition sig_module_initializer : signature := [Xint8unsigned ---> Xptr].
Definition sig_ptr_bool : signature := [Xptr ---> Xbool].
Definition sig_ptr_void : signature := [Xptr ---> Xvoid].
Definition sig_box_uint32 : signature := [Xint ---> Xptr].
Definition sig_uint32_binary : signature := [Xint; Xint ---> Xint].
Definition sig_alloc_ctor : signature := [Xint; Xint; Xint ---> Xptr].
Definition sig_ctor_set : signature := [Xptr; Xint; Xptr ---> Xvoid].

Definition sig_uint32_unary : signature := [Xint ---> Xint].
Definition sig_uint32_compare : signature := [Xint; Xint ---> Xint8unsigned].
Definition sig_uint64_binary : signature := [Xlong; Xlong ---> Xlong].
Definition sig_uint64_unary : signature := [Xlong ---> Xlong].
Definition sig_uint64_compare : signature := [Xlong; Xlong ---> Xint8unsigned].
Definition sig_uint64_narrow : signature := [Xlong ---> Xint].
Definition sig_small_binary (w: small_width) : signature :=
  [width_xtype w; width_xtype w ---> width_xtype w].
Definition sig_small_unary (w: small_width) : signature := [width_xtype w ---> width_xtype w].
Definition sig_small_compare (w: small_width) : signature :=
  [width_xtype w; width_xtype w ---> Xint8unsigned].
Definition sig_small_widen (w: small_width) : signature := [width_xtype w ---> Xint].

Definition uint_function_sig (f: uint_function) : signature :=
  match f with
  | uint32_binary _ => sig_uint32_binary
  | uint32_unary _ => sig_uint32_unary
  | uint32_compare _ => sig_uint32_compare
  | uint64_binary _ => sig_uint64_binary
  | uint64_unary _ => sig_uint64_unary
  | uint64_compare _ => sig_uint64_compare
  | uint64_narrow _ => sig_uint64_narrow
  | small_binary w _ => sig_small_binary w
  | small_unary w _ => sig_small_unary w
  | small_compare w _ => sig_small_compare w
  | small_widen w => sig_small_widen w
  end.

Lemma uint_function_ok: forall f,
  extcall_properties (readonly_sem (uint_function_result f)) (uint_function_sig f).
Proof.
  destruct f; simpl;
    [apply uint32_binary_result_ok | apply uint32_unary_result_ok | apply uint32_compare_result_ok
    | apply uint64_binary_result_ok | apply uint64_unary_result_ok | apply uint64_compare_result_ok
    | apply uint64_narrow_result_ok | apply small_binary_result_ok | apply small_unary_result_ok
    | apply small_compare_result_ok | apply small_widen_result_ok];
    reflexivity.
Qed.

(** The [UInt32] functions of the Lean 4.35.0 lean.h with a contract, with
  their shapes and the operations on [int] that their bodies compute.
  [Int.divu a 0 = 0] and [Int.modu a 0 = a] are the zero-divisor cases
  [a2 == 0 ? 0 : a1/a2] and [a2 == 0 ? a1 : a1%a2] of lean.h; the shifts
  take the distance modulo 32, as [a << (b % 32)] and [a >> (b % 32)] do;
  [lean_uint32_dec_le] is [a1 <= a2], the negation of [a2 < a1]. *)
Definition uint32_functions : list (string * uint_function) :=
  ("lean_uint32_add", uint32_binary Int.add) :: ("lean_uint32_sub", uint32_binary Int.sub)
  :: ("lean_uint32_mul", uint32_binary Int.mul) :: ("lean_uint32_div", uint32_binary Int.divu)
  :: ("lean_uint32_mod", uint32_binary Int.modu) :: ("lean_uint32_land", uint32_binary Int.and)
  :: ("lean_uint32_lor", uint32_binary Int.or) :: ("lean_uint32_xor", uint32_binary Int.xor)
  :: ("lean_uint32_shift_left",
      uint32_binary (fun a b => Int.shl a (Int.modu b (Int.repr 32))))
  :: ("lean_uint32_shift_right",
      uint32_binary (fun a b => Int.shru a (Int.modu b (Int.repr 32))))
  :: ("lean_uint32_complement", uint32_unary Int.not)
  :: ("lean_uint32_neg", uint32_unary Int.neg)
  :: ("lean_uint32_dec_eq", uint32_compare Int.eq)
  :: ("lean_uint32_dec_lt", uint32_compare Int.ltu)
  :: ("lean_uint32_dec_le", uint32_compare (fun a b => negb (Int.ltu b a)))
  :: nil.

(** The [UInt64] functions of the Lean 4.35.0 lean.h with a contract, in
  the same way on [int64], the shifts taking the distance modulo 64;
  [lean_uint64_to_uint32] is the cast [(uint32_t)a], the low 32 bits
  [Int64.loword a]. *)
Definition uint64_functions : list (string * uint_function) :=
  ("lean_uint64_add", uint64_binary Int64.add) :: ("lean_uint64_sub", uint64_binary Int64.sub)
  :: ("lean_uint64_mul", uint64_binary Int64.mul)
  :: ("lean_uint64_div", uint64_binary Int64.divu)
  :: ("lean_uint64_mod", uint64_binary Int64.modu)
  :: ("lean_uint64_land", uint64_binary Int64.and)
  :: ("lean_uint64_lor", uint64_binary Int64.or) :: ("lean_uint64_xor", uint64_binary Int64.xor)
  :: ("lean_uint64_shift_left",
      uint64_binary (fun a b => Int64.shl a (Int64.modu b (Int64.repr 64))))
  :: ("lean_uint64_shift_right",
      uint64_binary (fun a b => Int64.shru a (Int64.modu b (Int64.repr 64))))
  :: ("lean_uint64_complement", uint64_unary Int64.not)
  :: ("lean_uint64_neg", uint64_unary Int64.neg)
  :: ("lean_uint64_dec_eq", uint64_compare Int64.eq)
  :: ("lean_uint64_dec_lt", uint64_compare Int64.ltu)
  :: ("lean_uint64_dec_le", uint64_compare (fun a b => negb (Int64.ltu b a)))
  :: ("lean_uint64_to_uint32", uint64_narrow Int64.loword)
  :: nil.

(** The [USize] functions of the Lean 4.35.0 lean.h with a contract. On
  x86-64 (LP64) [size_t] is [uint64_t], [sizeof(size_t) * 8] is 64 and the
  Clight type of [size_t] is [Tlong Unsigned], so each [lean_usize_]
  function computes the [lean_uint64_] function of the same name and has
  its signature; [lean_usize_to_uint32] is the cast [(uint32_t)a]. *)
Definition usize_functions : list (string * uint_function) :=
  ("lean_usize_add", uint64_binary Int64.add) :: ("lean_usize_sub", uint64_binary Int64.sub)
  :: ("lean_usize_mul", uint64_binary Int64.mul)
  :: ("lean_usize_div", uint64_binary Int64.divu)
  :: ("lean_usize_mod", uint64_binary Int64.modu)
  :: ("lean_usize_land", uint64_binary Int64.and)
  :: ("lean_usize_lor", uint64_binary Int64.or) :: ("lean_usize_xor", uint64_binary Int64.xor)
  :: ("lean_usize_shift_left",
      uint64_binary (fun a b => Int64.shl a (Int64.modu b (Int64.repr 64))))
  :: ("lean_usize_shift_right",
      uint64_binary (fun a b => Int64.shru a (Int64.modu b (Int64.repr 64))))
  :: ("lean_usize_complement", uint64_unary Int64.not)
  :: ("lean_usize_neg", uint64_unary Int64.neg)
  :: ("lean_usize_dec_eq", uint64_compare Int64.eq)
  :: ("lean_usize_dec_lt", uint64_compare Int64.ltu)
  :: ("lean_usize_dec_le", uint64_compare (fun a b => negb (Int64.ltu b a)))
  :: ("lean_usize_to_uint32", uint64_narrow Int64.loword)
  :: nil.

(** The [UInt8] functions of the Lean 4.35.0 lean.h with a contract. The
  operations are those of [uint32_functions] on the arguments promoted to
  [int], the shifts taking the distance modulo 8 ([a << (b % 8)]);
  [1U*a1*a2] is [Int.mul]; the results are converted to [uint8_t];
  [lean_uint8_to_uint32] is the cast [(uint32_t)a]. *)
Definition uint8_functions : list (string * uint_function) :=
  ("lean_uint8_add", small_binary width8 Int.add)
  :: ("lean_uint8_sub", small_binary width8 Int.sub)
  :: ("lean_uint8_mul", small_binary width8 Int.mul)
  :: ("lean_uint8_div", small_binary width8 Int.divu)
  :: ("lean_uint8_mod", small_binary width8 Int.modu)
  :: ("lean_uint8_land", small_binary width8 Int.and)
  :: ("lean_uint8_lor", small_binary width8 Int.or)
  :: ("lean_uint8_xor", small_binary width8 Int.xor)
  :: ("lean_uint8_shift_left",
      small_binary width8 (fun a b => Int.shl a (Int.modu b (Int.repr 8))))
  :: ("lean_uint8_shift_right",
      small_binary width8 (fun a b => Int.shru a (Int.modu b (Int.repr 8))))
  :: ("lean_uint8_complement", small_unary width8 Int.not)
  :: ("lean_uint8_neg", small_unary width8 Int.neg)
  :: ("lean_uint8_dec_eq", small_compare width8 Int.eq)
  :: ("lean_uint8_dec_lt", small_compare width8 Int.ltu)
  :: ("lean_uint8_dec_le", small_compare width8 (fun a b => negb (Int.ltu b a)))
  :: ("lean_uint8_to_uint32", small_widen width8)
  :: nil.

(** The [UInt16] functions of the Lean 4.35.0 lean.h with a contract, in
  the same way with 16 bits. *)
Definition uint16_functions : list (string * uint_function) :=
  ("lean_uint16_add", small_binary width16 Int.add)
  :: ("lean_uint16_sub", small_binary width16 Int.sub)
  :: ("lean_uint16_mul", small_binary width16 Int.mul)
  :: ("lean_uint16_div", small_binary width16 Int.divu)
  :: ("lean_uint16_mod", small_binary width16 Int.modu)
  :: ("lean_uint16_land", small_binary width16 Int.and)
  :: ("lean_uint16_lor", small_binary width16 Int.or)
  :: ("lean_uint16_xor", small_binary width16 Int.xor)
  :: ("lean_uint16_shift_left",
      small_binary width16 (fun a b => Int.shl a (Int.modu b (Int.repr 16))))
  :: ("lean_uint16_shift_right",
      small_binary width16 (fun a b => Int.shru a (Int.modu b (Int.repr 16))))
  :: ("lean_uint16_complement", small_unary width16 Int.not)
  :: ("lean_uint16_neg", small_unary width16 Int.neg)
  :: ("lean_uint16_dec_eq", small_compare width16 Int.eq)
  :: ("lean_uint16_dec_lt", small_compare width16 Int.ltu)
  :: ("lean_uint16_dec_le", small_compare width16 (fun a b => negb (Int.ltu b a)))
  :: ("lean_uint16_to_uint32", small_widen width16)
  :: nil.

(** The fixed-width functions with a contract. *)
Definition uint_functions : list (string * uint_function) :=
  uint32_functions ++ uint64_functions ++ usize_functions ++ uint8_functions
  ++ uint16_functions.

(** The function [name] of [uint_functions], if [name] is one. *)
Definition uint_function_of (name: string) : option uint_function :=
  option_map snd (find (fun e => String.eqb name (fst e)) uint_functions).

Lemma find_name_none: forall (A: Type) name (l: list (string * A)),
  existsb (String.eqb name) (map fst l) = false ->
  find (fun e => String.eqb name (fst e)) l = None.
Proof.
  intros A name l. induction l as [|[n x] l IH]; simpl; auto.
  intros E. apply orb_false_iff in E as [E1 E2]. rewrite E1. auto.
Qed.

Lemma uint_function_of_none: forall name,
  existsb (String.eqb name) (map fst uint_functions) = false ->
  uint_function_of name = None.
Proof. intros. unfold uint_function_of. rewrite find_name_none; auto. Qed.

(** ** The contracts *)

(** What each runtime function an exported program calls is assumed to
  do, for every argument and input memory satisfying its premises: the
  behaviour is a member of [sem name sg] (CompCert's
  [external_functions_sem] in [LeanRuntimeContracts
  external_functions_sem]).  Each field is a positive membership fact
  about one function; no field mentions a program.  The module
  initializers of the imported modules have their own contract,
  [ModuleInitializerContracts]. *)
Record LeanRuntimeContracts (sem: string -> signature -> extcall_sem) : Prop := {
  (** [lean_initialize()]: runtime state only.  D0: external, not in lean.h: the emitted C declares it (Lean/Compiler/LCNF/EmitC.lean:1032 of the 4.35 sources): a CompCert external call under ccomp, a premise. *)
  contract_initialize: forall ge m,
    sem "lean_initialize" sig_unproto_void ge nil m E0 Vundef m;
  (** [lean_initialize_runtime_module()]: runtime state only.  D0: external, not in lean.h: the emitted C declares it (Lean/Compiler/LCNF/EmitC.lean:1032): a CompCert external call under ccomp, a premise. *)
  contract_initialize_runtime_module: forall ge m,
    sem "lean_initialize_runtime_module" sig_unproto_void ge nil m E0 Vundef m;
  (** [lean_io_mark_end_initialization()]: runtime state only.  D0: external (lean.h:3189, LEAN_EXPORT): a CompCert external call under ccomp, a premise. *)
  contract_io_mark_end_initialization: forall ge m,
    sem "lean_io_mark_end_initialization" sig_void ge nil m E0 Vundef m;
  (** [lean_init_task_manager()]: runtime state only.  D0: external (lean.h:1547, LEAN_EXPORT): a CompCert external call under ccomp, a premise. *)
  contract_init_task_manager: forall ge m,
    sem "lean_init_task_manager" sig_void ge nil m E0 Vundef m;
  (** [lean_finalize_task_manager()]: runtime state only.  D0: external (lean.h:1549, LEAN_EXPORT): a CompCert external call under ccomp, a premise. *)
  contract_finalize_task_manager: forall ge m,
    sem "lean_finalize_task_manager" sig_void ge nil m E0 Vundef m;
  (** [lean_setup_args(argc, argv)] returns [argv] when [argc <= 0].  D0: external, not in lean.h: the emitted C declares it (Lean/Compiler/LCNF/EmitC.lean:1098): a CompCert external call under ccomp, a premise. *)
  contract_setup_args: forall ge argc argv m,
    Int.signed argc <= 0 ->
    match argv with Vlong _ | Vptr _ _ => True | _ => False end ->
    sem "lean_setup_args" sig_setup_args ge (Vint argc :: argv :: nil) m E0 argv m;
  (** [lean_box_uint32(n) = (n << 1) | 1].  D0: lean.h static inline (lean.h:3095): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_box_uint32: forall ge n m,
    sem "lean_box_uint32" sig_box_uint32 ge (Vint n :: nil) m E0
      (Vlong (Int64.repr (2 * Int.unsigned n + 1))) m;
  (** A binary operation [name] of [uint32_functions] ([lean_uint32_add],
      ..., [lean_uint32_shift_right]) returns [op a b].  D0: lean.h static inline (lean.h:2233-2242): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint32_binary: forall name op ge a b m,
    uint_function_of name = Some (uint32_binary op) ->
    sem name sig_uint32_binary ge (Vint a :: Vint b :: nil) m E0 (Vint (op a b)) m;
  (** A unary operation [name] of [uint32_functions]
      ([lean_uint32_complement], [lean_uint32_neg]) returns [op a].  D0: lean.h static inline (lean.h:2243-2244): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint32_unary: forall name op ge a m,
    uint_function_of name = Some (uint32_unary op) ->
    sem name sig_uint32_unary ge (Vint a :: nil) m E0 (Vint (op a)) m;
  (** A comparison [name] of [uint32_functions] ([lean_uint32_dec_eq],
      [lean_uint32_dec_lt], [lean_uint32_dec_le]) returns 1 if [op a b] and
      0 otherwise.  D0: lean.h static inline (lean.h:2253-2255): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint32_compare: forall name op ge a b m,
    uint_function_of name = Some (uint32_compare op) ->
    sem name sig_uint32_compare ge (Vint a :: Vint b :: nil) m E0
      (Vint (if op a b then Int.one else Int.zero)) m;
  (** A binary operation [name] of [uint64_functions] or [usize_functions]
      ([lean_uint64_add], ..., [lean_usize_shift_right]) returns [op a b].  D0: lean.h static inline (lean.h:2270-2279, 2316-2325): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint64_binary: forall name op ge a b m,
    uint_function_of name = Some (uint64_binary op) ->
    sem name sig_uint64_binary ge (Vlong a :: Vlong b :: nil) m E0 (Vlong (op a b)) m;
  (** A unary operation [name] of [uint64_functions] or [usize_functions]
      ([lean_uint64_complement], ..., [lean_usize_neg]) returns [op a].  D0: lean.h static inline (lean.h:2280-2281, 2326-2327): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint64_unary: forall name op ge a m,
    uint_function_of name = Some (uint64_unary op) ->
    sem name sig_uint64_unary ge (Vlong a :: nil) m E0 (Vlong (op a)) m;
  (** A comparison [name] of [uint64_functions] or [usize_functions]
      ([lean_uint64_dec_eq], ..., [lean_usize_dec_le]) returns 1 if [op a b]
      and 0 otherwise.  D0: lean.h static inline (lean.h:2290-2292, 2336-2338): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint64_compare: forall name op ge a b m,
    uint_function_of name = Some (uint64_compare op) ->
    sem name sig_uint64_compare ge (Vlong a :: Vlong b :: nil) m E0
      (Vint (if op a b then Int.one else Int.zero)) m;
  (** A function [name] of [uint64_functions] or [usize_functions] with a
      [uint32_t] result ([lean_uint64_to_uint32], [lean_usize_to_uint32])
      returns [op a].  D0: lean.h static inline (lean.h:2307, 2345): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_uint64_narrow: forall name op ge a m,
    uint_function_of name = Some (uint64_narrow op) ->
    sem name sig_uint64_narrow ge (Vlong a :: nil) m E0 (Vint (op a)) m;
  (** A binary operation [name] of [uint8_functions] or [uint16_functions]
      ([lean_uint8_add], ..., [lean_uint16_shift_right]) of width [w]
      returns the low bits of [op] applied to the low bits of its
      arguments.  D0: lean.h static inline (lean.h:2158-2167, 2196-2205): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_small_binary: forall name w op ge a b m,
    uint_function_of name = Some (small_binary w op) ->
    sem name (sig_small_binary w) ge (Vint a :: Vint b :: nil) m E0
      (Vint (width_zext w (op (width_zext w a) (width_zext w b)))) m;
  (** A unary operation [name] of [uint8_functions] or [uint16_functions]
      ([lean_uint8_complement], ..., [lean_uint16_neg]) of width [w]
      returns the low bits of [op] applied to the low bits of its
      argument.  D0: lean.h static inline (lean.h:2168-2169, 2206-2207): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_small_unary: forall name w op ge a m,
    uint_function_of name = Some (small_unary w op) ->
    sem name (sig_small_unary w) ge (Vint a :: nil) m E0
      (Vint (width_zext w (op (width_zext w a)))) m;
  (** A comparison [name] of [uint8_functions] or [uint16_functions]
      ([lean_uint8_dec_eq], ..., [lean_uint16_dec_le]) of width [w] returns
      1 if [op] holds of the low bits of its arguments and 0 otherwise.  D0: lean.h static inline (lean.h:2178-2180, 2216-2218): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_small_compare: forall name w op ge a b m,
    uint_function_of name = Some (small_compare w op) ->
    sem name (sig_small_compare w) ge (Vint a :: Vint b :: nil) m E0
      (Vint (if op (width_zext w a) (width_zext w b) then Int.one else Int.zero)) m;
  (** [lean_uint8_to_uint32] and [lean_uint16_to_uint32], of width [w],
      return the low bits of their argument.  D0: lean.h static inline (lean.h:2185, 2222): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_small_widen: forall name w ge a m,
    uint_function_of name = Some (small_widen w) ->
    sem name (sig_small_widen w) ge (Vint a :: nil) m E0 (Vint (width_zext w a)) m;
  (** [lean_mark_persistent(o)] on a scalar does nothing.  D0: external (lean.h:790, LEAN_EXPORT): a CompCert external call under ccomp, a premise. *)
  contract_mark_persistent: forall ge n m,
    Int64.testbit n 0 = true ->
    sem "lean_mark_persistent" sig_ptr_void ge (Vlong n :: nil) m E0 Vundef m;
  (** [lean_io_result_is_error(r)] is [m_tag(r) == 1].  D0: lean.h static inline (lean.h:3176): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_io_result_is_error: forall ge p t m,
    Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset)) = Some (Vint t) ->
    sem "lean_io_result_is_error" sig_ptr_bool ge (p :: nil) m E0
      (Vint (if Int.eq t Int.one then Int.one else Int.zero)) m;
  (** [lean_alloc_ctor(tag, num_objs, scalar_sz)] returns a fresh object
      with its header set ([ctor_spec]).  D0: lean.h static inline (lean.h:836, through lean_alloc_ctor_memory :532 and lean_alloc_small_object :509): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_alloc_ctor: forall ge args sz l m m1 b m2,
    ctor_spec args = Some (sz, l) ->
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) ->
    store_list m1 b (object_stores sz l) = Some m2 ->
    sem "lean_alloc_ctor" sig_alloc_ctor ge args m E0 (Vptr b Ptrofs.zero) m2;
  (** [lean_ctor_set(o, i, v)] stores [v] in field [i] of [o].  D0: lean.h static inline (lean.h:860): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_ctor_set: forall ge b o i x m m',
    Senv.block_is_volatile ge b = false ->
    Mem.storev Mptr m (Vptr b (Ptrofs.add o (field_offset i))) x = Some m' ->
    sem "lean_ctor_set" sig_ctor_set ge (Vptr b o :: Vint i :: x :: nil) m E0 Vundef m';
  (** [lean_dec_ref(o)] frees an unshared constructor whose fields are scalars.  D0: lean.h static inline (lean.h:721, which calls the external lean_dec_ref_cold :718 at count 1): compiled code under ccomp, a D1 proof obligation (a premise here). *)
  contract_dec_ref: forall ge b sz m m',
    unshared_scalar_ctor Mem.loadv m (Vptr b Ptrofs.zero) = true ->
    Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) ->
    Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' ->
    sem "lean_dec_ref" sig_ptr_void ge (Vptr b Ptrofs.zero :: nil) m E0 Vundef m'
}.

(** ** The contract of the module initializers

  The footprint of one call of a module initializer [initialize_M(builtin)]
  on the program's memory [m]: [m'] is [m] with one new block [b],
  allocated by [Mem.alloc] and holding, after the size word of
  [object_stores], the 16-byte object [lean_io_result_mk_ok(lean_box(0))]
  ([io_ok_unit_stores]).  The call reads no location of [m]: [m'] depends
  on [m] only through [Mem.alloc]. *)
Definition initializer_footprint (m: mem) (b: block) (m': mem) : Prop :=
  exists m1, Mem.alloc m (- size_chunk Mptr) io_ok_unit_size = (m1, b) /\
    store_list m1 b (object_stores (Ptrofs.repr io_ok_unit_size) io_ok_unit_stores) = Some m'.

(** What the footprint changes: the new block is [Mem.nextblock m], no
  other block is allocated, and every location of [m] keeps its contents
  and its permissions. *)
Lemma initializer_footprint_frame: forall m b m',
  initializer_footprint m b m' ->
  b = Mem.nextblock m /\ Mem.nextblock m' = Pos.succ (Mem.nextblock m) /\
  Mem.unchanged_on (fun _ _ => True) m m'.
Proof.
  intros m b m' (m1 & A & S). split; [|split].
  - eapply Mem.alloc_result; eauto.
  - rewrite (store_list_nextblock _ _ _ _ S). eapply Mem.nextblock_alloc; eauto.
  - eapply alloc_store_list_unchanged; eauto.
Qed.

(** What each module initializer named in [inits] (the initializers of
  the imported modules) is assumed to do, at every call, the first one
  and the later ones, and for every [builtin] argument: the behaviour
  with the footprint [initializer_footprint m b m'], the empty trace and
  the result [b] is a member of [sem name sig_module_initializer].  The
  field states three assumptions, none of them checked:

  - success: the result is [lean_io_result_mk_ok(lean_box(0))], never
    an error result (tag 1, which the program would return to [main],
    which prints it and returns 1);
  - silence: the call has no observable event ([E0]; it prints nothing);
  - isolation: the call changes no location of the program's memory and
    allocates no block but its result ([initializer_footprint_frame]),
    and all its other effects are on state that no later step of the
    program reads or writes.

  The exact assumption.  The field is a membership fact; with
  [ec_determ] of the [extcall_properties] that CompCert's
  [external_functions_properties] gives every external function, it fixes
  the behaviour completely: [module_initializer_behaviour] (below) proves
  that every behaviour [(t, v, m'')] of [sem name sig_module_initializer
  ge (Vint builtin :: nil) m] has [t = E0], [v = Vptr b Ptrofs.zero] and
  [m'' = m'] for the [b] and [m'] of [initializer_footprint m b m'].  So
  each [ModuleInitializerContracts inits external_functions_sem] premise
  asserts of the real initializer of each module named in [inits], at
  every call (the first and every later one), from every memory [m] and
  for every [builtin]:

  - it returns, with no event;
  - its result is the pointer at offset 0 into the block
    [Mem.nextblock m] (one [Mem.alloc] of bounds [[-8, 16)]);
  - the memory after the call is exactly [m] with that block added,
    holding the size word 16 at offset -8 and the object
    [lean_io_result_mk_ok(lean_box(0))] (tag 0, one field, [lean_box(0)])
    at offset 0 ([io_ok_unit_stores]), with the permissions that
    [Mem.alloc] gives.

  Every other effect of the real call (its [_G_initialized] flag, the
  globals of its module's constants, the runtime's own state) is memory
  on the machine but is assumed to be outside the CompCert memory of the
  program; that is the isolation assumption above.

  What a real initializer does besides (an initializer as Lean 4.35's C
  backend prints it, [emitInitFn], src/lean/Lean/Compiler/LCNF/EmitC.lean
  :1007 of the toolchain, reproduced by LeanCodegen/EmitC/Init.lean): at
  its first call it sets its [_G_initialized] flag (:1033-1039), calls
  [lean_initialize] or [lean_initialize_runtime_module] (:1041-1042),
  calls the initializers of its imports, passing [builtin] on, and returns
  when one gives an error (:1043-1046), and initializes the declarations
  of its module ([emitDeclInit], :986-1005, called at :1047-1049): it runs
  their [[init]] functions, returning on an error, stores the constants of
  its module in their globals and marks them persistent.  A later call
  returns [lean_io_result_mk_ok(lean_box(0))] at once (:1038).  Which
  builtin initializers ([[builtin_init]]) run is fixed when the C file is
  printed, by the phase of the initializer, not by [builtin]:
  [emitDeclInit]'s [isBuiltin] is [phases != .comptime] (:1049, tested at
  :988 and :993), so the initializers of the runtime phase and of all
  phases call them with no test of [builtin], and the initializer of the
  compile-time phase does not.  [builtin] itself is only passed on to the
  import initializers (:1045).

  The isolation assumption is what lets the contract leave these effects
  out, as [contract_alloc_ctor] leaves out the allocator's own state.  It
  is not established.  What is proved or checked about a run file's
  program: a run under [contract_oracle] calls no external function but
  the runtime functions of [lean_runtime_names] and the initializers of
  [inits] ([recorded_calls_contracted]), and the contracts of the runtime
  functions return scalars, [Vundef], their argument [argv] or fresh
  blocks, so no external call hands the program a pointer that the
  contracts do not account for; and the run file checks that the program
  declares no global variable of another compilation unit
  ([variables_defined], by [vm_compute]).  Neither shows that a real
  initializer writes nothing the program reads: [variables_defined] is a
  syntactic check, not a reachability argument, and the C code of the
  other compilation units is not modelled. *)
Record ModuleInitializerContracts (inits: list string)
    (sem: string -> signature -> extcall_sem) : Prop := {
  contract_module_initializer: forall name ge builtin m b m',
    In name inits ->
    initializer_footprint m b m' ->
    sem name sig_module_initializer ge (Vint builtin :: nil) m E0 (Vptr b Ptrofs.zero) m'
}.

(** The contract leaves the real initializer no other behaviour: under
  [extcall_properties] ([ec_determ]), every behaviour of a call of an
  initializer of [inits] is the one of the footprint. *)
Lemma module_initializer_behaviour: forall inits sem name ge builtin m b m' t v m'',
  ModuleInitializerContracts inits sem ->
  extcall_properties (sem name sig_module_initializer) sig_module_initializer ->
  In name inits ->
  initializer_footprint m b m' ->
  sem name sig_module_initializer ge (Vint builtin :: nil) m t v m'' ->
  t = E0 /\ v = Vptr b Ptrofs.zero /\ m'' = m'.
Proof.
  intros inits sem name ge builtin m b m' t v m'' MI P IN F S.
  pose proof (contract_module_initializer _ _ MI name ge builtin m b m' IN F) as S0.
  destruct (ec_determ P _ _ _ _ _ _ _ _ _ S0 S) as [M E].
  inversion M; subst. destruct (E eq_refl) as [-> ->]. auto.
Qed.

(** The same for CompCert's [external_functions_sem], the semantics of
  every theorem about a run. *)
Lemma module_initializer_external_behaviour: forall inits name ge builtin m b m' t v m'',
  ModuleInitializerContracts inits external_functions_sem ->
  In name inits ->
  initializer_footprint m b m' ->
  external_functions_sem name sig_module_initializer ge (Vint builtin :: nil) m t v m'' ->
  t = E0 /\ v = Vptr b Ptrofs.zero /\ m'' = m'.
Proof.
  intros. eapply module_initializer_behaviour; eauto using external_functions_properties.
Qed.

(** ** The model: the contracts are satisfiable *)

Definition runtime_entry (name n: string) (sg s: signature) (sem rest: extcall_sem) : extcall_sem :=
  if String.eqb name n then (if signature_eq sg s then sem else empty_sem) else rest.

Lemma runtime_entry_ok: forall name n sg s sem rest,
  extcall_properties sem s -> extcall_properties rest sg ->
  extcall_properties (runtime_entry name n sg s sem rest) sg.
Proof.
  unfold runtime_entry; intros.
  destruct (String.eqb name n); auto.
  destruct (signature_eq sg s); [subst; auto | apply empty_sem_ok].
Qed.

Lemma runtime_entry_hit: forall n s sem rest, runtime_entry n n s s sem rest = sem.
Proof.
  unfold runtime_entry; intros. rewrite String.eqb_refl.
  destruct (signature_eq s s); congruence.
Qed.

Lemma runtime_entry_miss: forall name n sg s sem rest,
  String.eqb name n = false -> runtime_entry name n sg s sem rest = rest.
Proof. unfold runtime_entry; intros. rewrite H. auto. Qed.

(** The model's entry for the functions of [uint_functions]. *)
Definition uint_entry (name: string) (sg: signature) (rest: extcall_sem) : extcall_sem :=
  match uint_function_of name with
  | Some f =>
      if signature_eq sg (uint_function_sig f) then readonly_sem (uint_function_result f)
      else empty_sem
  | None => rest
  end.

Lemma uint_entry_ok: forall name sg rest,
  extcall_properties rest sg -> extcall_properties (uint_entry name sg rest) sg.
Proof.
  unfold uint_entry; intros.
  destruct (uint_function_of name) as [f|]; auto.
  destruct (signature_eq sg (uint_function_sig f));
    [subst; apply uint_function_ok | apply empty_sem_ok].
Qed.

Lemma uint_entry_hit: forall name f sg rest,
  uint_function_of name = Some f -> uint_function_sig f = sg ->
  uint_entry name sg rest = readonly_sem (uint_function_result f).
Proof.
  unfold uint_entry; intros. rewrite H. subst sg.
  destruct (signature_eq (uint_function_sig f) (uint_function_sig f)); congruence.
Qed.

Lemma uint_entry_miss: forall name sg rest,
  uint_function_of name = None -> uint_entry name sg rest = rest.
Proof. unfold uint_entry; intros. rewrite H. auto. Qed.

(** The runtime functions with a contract, in the order of the model. *)
Definition lean_runtime_names : list string :=
  map fst uint_functions ++
  "lean_initialize" :: "lean_initialize_runtime_module" :: "lean_io_mark_end_initialization"
  :: "lean_init_task_manager" :: "lean_finalize_task_manager" :: "lean_setup_args"
  :: "lean_box_uint32"
  :: "lean_mark_persistent" :: "lean_io_result_is_error" :: "lean_alloc_ctor"
  :: "lean_ctor_set" :: "lean_dec_ref" :: nil.

(** No module initializer has the name of a runtime function. *)
Definition initializers_disjoint (inits: list string) : bool :=
  forallb (fun n => negb (existsb (String.eqb n) lean_runtime_names)) inits.

(** Every global variable of [p] is defined in [p]: none is an [extern]
  declaration (whose [gvar_init] is [nil]).  This is a syntactic check of
  the declarations: [p] names no global of another compilation unit, in
  particular none that a module initializer writes.  It is not a
  reachability argument for the isolation of the initializers
  ([ModuleInitializerContracts]). *)
Definition variables_defined (p: Clight.program) : bool :=
  forallb (fun d => match snd d with
                    | Gvar v => match gvar_init v with nil => false | _ :: _ => true end
                    | Gfun _ => true
                    end) (prog_defs p).

(** An interpretation of the external functions: each runtime function of
  [lean_runtime_names] at its signature, each initializer of [inits], and
  the empty relation for every other name or signature. *)
Definition lean_runtime_model (inits: list string) (name: string) (sg: signature)
    : extcall_sem :=
  uint_entry name sg (
  runtime_entry name "lean_initialize" sg sig_unproto_void (readonly_sem no_args_result) (
  runtime_entry name "lean_initialize_runtime_module" sg sig_unproto_void
    (readonly_sem no_args_result) (
  runtime_entry name "lean_io_mark_end_initialization" sg sig_void (readonly_sem no_args_result) (
  runtime_entry name "lean_init_task_manager" sg sig_void (readonly_sem no_args_result) (
  runtime_entry name "lean_finalize_task_manager" sg sig_void (readonly_sem no_args_result) (
  runtime_entry name "lean_setup_args" sg sig_setup_args (readonly_sem setup_args_result) (
  runtime_entry name "lean_box_uint32" sg sig_box_uint32 (readonly_sem box_uint32_result) (
  runtime_entry name "lean_mark_persistent" sg sig_ptr_void (readonly_sem mark_persistent_result) (
  runtime_entry name "lean_io_result_is_error" sg sig_ptr_bool
    (readonly_sem (is_error_result Mem.loadv)) (
  runtime_entry name "lean_alloc_ctor" sg sig_alloc_ctor (alloc_init_sem ctor_spec) (
  runtime_entry name "lean_ctor_set" sg sig_ctor_set ctor_set_sem (
  runtime_entry name "lean_dec_ref" sg sig_ptr_void dec_ref_sem (
  if in_dec string_dec name inits then
    (if signature_eq sg sig_module_initializer then alloc_init_sem initializer_spec else empty_sem)
  else empty_sem))))))))))))).

(** The model satisfies CompCert's [extcall_properties] at every name and
  signature. *)
Theorem lean_runtime_model_properties: forall inits name sg,
  extcall_properties (lean_runtime_model inits name sg) sg.
Proof.
  intros. unfold lean_runtime_model.
  apply uint_entry_ok.
  apply runtime_entry_ok. apply no_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply no_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply no_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply no_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply no_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply setup_args_result_ok; reflexivity.
  apply runtime_entry_ok. apply box_uint32_result_ok; reflexivity.
  apply runtime_entry_ok. apply mark_persistent_result_ok; reflexivity.
  apply runtime_entry_ok. apply is_error_result_ok; reflexivity.
  apply runtime_entry_ok. apply ctor_alloc_ok; reflexivity.
  apply runtime_entry_ok. apply ctor_set_sem_ok; reflexivity.
  apply runtime_entry_ok. apply dec_ref_sem_ok; reflexivity.
  destruct (in_dec string_dec name inits); [|apply empty_sem_ok].
  destruct (signature_eq sg sig_module_initializer); [subst; apply initializer_alloc_ok; reflexivity|].
  apply empty_sem_ok.
Qed.

Ltac runtime_dispatch :=
  unfold lean_runtime_model; rewrite uint_entry_miss by reflexivity;
  repeat (rewrite runtime_entry_hit || (rewrite runtime_entry_miss by reflexivity)).

(** The model satisfies the contracts of the runtime functions. *)
Theorem lean_runtime_model_contracts: forall inits,
  LeanRuntimeContracts (lean_runtime_model inits).
Proof.
  intros inits. constructor; intros.
  - runtime_dispatch. constructor. reflexivity.
  - runtime_dispatch. constructor. reflexivity.
  - runtime_dispatch. constructor. reflexivity.
  - runtime_dispatch. constructor. reflexivity.
  - runtime_dispatch. constructor. reflexivity.
  - runtime_dispatch. constructor. unfold setup_args_result.
    destruct (Z.leb_spec (Int.signed argc) 0); [|lia].
    destruct argv; try contradiction; reflexivity.
  - runtime_dispatch. constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint32_binary _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint32_unary _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint32_compare _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint64_binary _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint64_unary _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint64_compare _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ sig_uint64_narrow _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ (sig_small_binary w) _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ (sig_small_unary w) _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ (sig_small_compare w) _ H eq_refl).
    constructor. reflexivity.
  - unfold lean_runtime_model. rewrite (uint_entry_hit _ _ (sig_small_widen w) _ H eq_refl).
    constructor. reflexivity.
  - runtime_dispatch. constructor. unfold mark_persistent_result. rewrite H. reflexivity.
  - runtime_dispatch. constructor. unfold is_error_result. rewrite H. reflexivity.
  - runtime_dispatch. econstructor; eauto.
  - runtime_dispatch. exists (Vptr b (Ptrofs.add o (field_offset i)) :: x :: nil).
    split; [reflexivity|]. constructor. constructor; auto.
  - runtime_dispatch. split; [exact H|]. econstructor; eauto.
Qed.

(** The model satisfies the contract of the module initializers when no
  initializer has the name of a runtime function. *)
Theorem lean_runtime_model_initializers: forall inits,
  initializers_disjoint inits = true ->
  ModuleInitializerContracts inits (lean_runtime_model inits).
Proof.
  intros inits D. constructor; intros name ge builtin m b m' H (m1 & H0 & H1).
  unfold initializers_disjoint in D. rewrite forallb_forall in D.
  specialize (D _ H). apply negb_true_iff in D.
  unfold lean_runtime_names in D. rewrite existsb_app in D.
  apply orb_false_iff in D as [U D]. simpl in D.
  unfold lean_runtime_model.
  rewrite uint_entry_miss by (apply uint_function_of_none; exact U).
  repeat (apply orb_false_iff in D; destruct D as [?E D]).
  repeat (rewrite runtime_entry_miss by assumption).
  destruct (in_dec string_dec name inits); [|contradiction].
  destruct (signature_eq sig_module_initializer sig_module_initializer); [|congruence].
  econstructor; [reflexivity | exact H0 | exact H1].
Qed.

(** The contracts are consistent with CompCert's axiom
  [external_functions_properties]: some interpretation of the external
  functions satisfies both. *)
Theorem lean_runtime_contracts_satisfiable: forall inits,
  initializers_disjoint inits = true ->
  exists sem: string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\ LeanRuntimeContracts sem /\
    ModuleInitializerContracts inits sem.
Proof.
  intros inits D. exists (lean_runtime_model inits). split; [|split].
  - apply lean_runtime_model_properties.
  - apply lean_runtime_model_contracts.
  - apply lean_runtime_model_initializers; auto.
Qed.

(** ** The oracle answering by the contracts *)

(** An answer of the oracle for one name and signature. *)
Definition answer : Type := list val -> mem -> option (trace * val * mem).

Definition no_answer : answer := fun _ _ => None.

Definition answer_readonly (f: list val -> mem -> option val) : answer := fun args m =>
  match f args m with Some v => Some (E0, v, m) | None => None end.

Definition answer_alloc_init
    (spec: list val -> option (ptrofs * list (memory_chunk * Z * val))) : answer :=
  fun args m =>
  match spec args with
  | Some (sz, l) =>
      let (m1, b) := Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) in
      match store_list_x m1 b (object_stores sz l) with
      | Some m2 => Some (E0, Vptr b Ptrofs.zero, m2)
      | None => None
      end
  | None => None
  end.

Definition answer_ctor_set (ge: Senv.t) : answer := fun args m =>
  match args with
  | Vptr b o :: Vint i :: x :: nil =>
      if Senv.block_is_volatile ge b then None else
      match storev_x Mptr m (Vptr b (Ptrofs.add o (field_offset i))) x with
      | Some m' => Some (E0, Vundef, m')
      | None => None
      end
  | _ => None
  end.

Definition answer_dec_ref : answer := fun args m =>
  match args with
  | Vptr b o :: nil =>
      if Ptrofs.eq_dec o Ptrofs.zero then
        if unshared_scalar_ctor loadv_x m (Vptr b o) then
          match load_x Mptr m b (- size_chunk Mptr) with
          | Some (Vlong n) =>
              if Val.eq (Vlong n) (Vptrofs (Ptrofs.of_int64 n)) then
                match free_x m b (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) with
                | Some m' => Some (E0, Vundef, m')
                | None => None
                end
              else None
          | _ => None
          end
        else None
      else None
  | _ => None
  end.

Definition oracle_entry (name n: string) (sg s: signature) (a rest: answer) : answer :=
  if String.eqb name n then (if signature_eq sg s then a else no_answer) else rest.

(** The oracle's entry for the functions of [uint_functions]. *)
Definition uint_answer (name: string) (sg: signature) (rest: answer) : answer :=
  match uint_function_of name with
  | Some f =>
      if signature_eq sg (uint_function_sig f) then answer_readonly (uint_function_result f)
      else no_answer
  | None => rest
  end.

(** The answers in the order of [lean_runtime_model].  Each answer is a
  closure, so the virtual machine evaluates only the one that is called. *)
Definition contract_answer (ge: Senv.t) (inits: list string) (name: string) (sg: signature)
    : answer :=
  uint_answer name sg (
  oracle_entry name "lean_initialize" sg sig_unproto_void (answer_readonly no_args_result) (
  oracle_entry name "lean_initialize_runtime_module" sg sig_unproto_void
    (answer_readonly no_args_result) (
  oracle_entry name "lean_io_mark_end_initialization" sg sig_void (answer_readonly no_args_result) (
  oracle_entry name "lean_init_task_manager" sg sig_void (answer_readonly no_args_result) (
  oracle_entry name "lean_finalize_task_manager" sg sig_void (answer_readonly no_args_result) (
  oracle_entry name "lean_setup_args" sg sig_setup_args (answer_readonly setup_args_result) (
  oracle_entry name "lean_box_uint32" sg sig_box_uint32 (answer_readonly box_uint32_result) (
  oracle_entry name "lean_mark_persistent" sg sig_ptr_void (answer_readonly mark_persistent_result) (
  oracle_entry name "lean_io_result_is_error" sg sig_ptr_bool
    (answer_readonly (is_error_result loadv_x)) (
  oracle_entry name "lean_alloc_ctor" sg sig_alloc_ctor (answer_alloc_init ctor_spec) (
  oracle_entry name "lean_ctor_set" sg sig_ctor_set (answer_ctor_set ge) (
  oracle_entry name "lean_dec_ref" sg sig_ptr_void answer_dec_ref (
  if in_dec string_dec name inits then
    (if signature_eq sg sig_module_initializer then answer_alloc_init initializer_spec
     else no_answer)
  else no_answer))))))))))))).

(** The oracle of audit/compcert/ClightExec.v that answers each runtime
  call by its contract. *)
Definition contract_oracle (ge: Senv.t) (inits: list string) : oracle := fun ef args m =>
  match ef with
  | EF_external name sg => contract_answer ge inits name sg args m
  | _ => None
  end.

(** *** Soundness of the oracle *)

Definition AnswerSound (a: answer) (S: extcall_sem) (ge: Senv.t) : Prop :=
  forall args m t v m', a args m = Some (t, v, m') -> S ge args m t v m'.

Lemma no_answer_sound: forall S ge, AnswerSound no_answer S ge.
Proof. unfold AnswerSound, no_answer; intros; discriminate. Qed.

Lemma oracle_entry_sound: forall (sem: string -> signature -> extcall_sem) ge name n sg s a rest,
  AnswerSound a (sem n s) ge -> AnswerSound rest (sem name sg) ge ->
  AnswerSound (oracle_entry name n sg s a rest) (sem name sg) ge.
Proof.
  unfold oracle_entry; intros.
  destruct (String.eqb name n) eqn:E; auto.
  apply String.eqb_eq in E; subst name.
  destruct (signature_eq sg s); [subst; auto | apply no_answer_sound].
Qed.

Lemma answer_readonly_inv: forall f args m t v m',
  answer_readonly f args m = Some (t, v, m') -> f args m = Some v /\ t = E0 /\ m' = m.
Proof.
  unfold answer_readonly; intros. destruct (f args m); inv H; auto.
Qed.

Lemma answer_alloc_init_inv: forall spec args m t v m',
  answer_alloc_init spec args m = Some (t, v, m') ->
  exists sz l m1 b, spec args = Some (sz, l) /\
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) /\
    store_list m1 b (object_stores sz l) = Some m' /\ t = E0 /\ v = Vptr b Ptrofs.zero.
Proof.
  unfold answer_alloc_init; intros.
  destruct (spec args) as [[sz l]|]; try discriminate.
  destruct (Mem.alloc m _ _) as [m1 b] eqn:A.
  rewrite store_list_x_eq in H.
  destruct (store_list m1 b _) eqn:S; inv H.
  exists sz, l, m1, b; auto.
Qed.

Lemma scalar_fields_x: forall n m p i,
  scalar_fields loadv_x m p i n = scalar_fields Mem.loadv m p i n.
Proof.
  induction n as [|n IH]; simpl; intros; auto.
  rewrite loadv_x_eq. destruct (Mem.loadv _ _ _) as [[]|]; auto. rewrite IH; auto.
Qed.

Lemma unshared_scalar_ctor_x: forall m p,
  unshared_scalar_ctor loadv_x m p = unshared_scalar_ctor Mem.loadv m p.
Proof.
  intros; unfold unshared_scalar_ctor. rewrite !loadv_x_eq.
  destruct (Mem.loadv Mint32 m _) as [[]|]; auto.
  destruct (Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_other_offset))) as [[]|]; auto.
  destruct (Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset))) as [[]|]; auto.
  rewrite scalar_fields_x; auto.
Qed.

Section ORACLE_SOUND.

Variable inits: list string.
Variable sem: string -> signature -> extcall_sem.
Hypothesis C: LeanRuntimeContracts sem.
Hypothesis MI: ModuleInitializerContracts inits sem.
Variable ge: Senv.t.

Lemma no_args_answer_sound: forall n s,
  (forall m, sem n s ge nil m E0 Vundef m) ->
  AnswerSound (answer_readonly no_args_result) (sem n s) ge.
Proof.
  unfold AnswerSound; intros n s H args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->).
  destruct args; inv R. apply H.
Qed.

Lemma setup_args_answer_sound:
  AnswerSound (answer_readonly setup_args_result) (sem "lean_setup_args" sig_setup_args) ge.
Proof.
  unfold AnswerSound; intros args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->). unfold setup_args_result in R.
  destruct args as [|[] [|argv []]]; try discriminate.
  destruct (Z.leb_spec (Int.signed i) 0); try discriminate.
  destruct argv; inv R; apply (contract_setup_args _ C); auto; exact I.
Qed.

Lemma box_uint_answer_sound:
  AnswerSound (answer_readonly box_uint32_result) (sem "lean_box_uint32" sig_box_uint32) ge.
Proof.
  unfold AnswerSound; intros args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->). unfold box_uint32_result in R.
  destruct args as [|[] []]; inv R. apply (contract_box_uint32 _ C).
Qed.

Lemma uint_answer_sound: forall name sg rest,
  AnswerSound rest (sem name sg) ge ->
  AnswerSound (uint_answer name sg rest) (sem name sg) ge.
Proof.
  unfold uint_answer; intros name sg rest R0.
  destruct (uint_function_of name) as [f|] eqn:O; auto.
  destruct (signature_eq sg (uint_function_sig f)); [subst | apply no_answer_sound].
  unfold AnswerSound; intros args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->).
  destruct f as [op|op|op|op|op|op|op|w op|w op|w op|w]; simpl in R |- *.
  - unfold uint32_binary_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_uint32_binary _ C name op); exact O.
  - unfold uint32_unary_result in R. destruct args as [|[] []]; inv R.
    apply (contract_uint32_unary _ C name op); exact O.
  - unfold uint32_compare_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_uint32_compare _ C name op); exact O.
  - unfold uint64_binary_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_uint64_binary _ C name op); exact O.
  - unfold uint64_unary_result in R. destruct args as [|[] []]; inv R.
    apply (contract_uint64_unary _ C name op); exact O.
  - unfold uint64_compare_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_uint64_compare _ C name op); exact O.
  - unfold uint64_narrow_result in R. destruct args as [|[] []]; inv R.
    apply (contract_uint64_narrow _ C name op); exact O.
  - unfold small_binary_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_small_binary _ C name w op); exact O.
  - unfold small_unary_result in R. destruct args as [|[] []]; inv R.
    apply (contract_small_unary _ C name w op); exact O.
  - unfold small_compare_result in R. destruct args as [|[] [|[] []]]; inv R.
    apply (contract_small_compare _ C name w op); exact O.
  - unfold small_widen_result in R. destruct args as [|[] []]; inv R.
    apply (contract_small_widen _ C name w); exact O.
Qed.

Lemma mark_persistent_answer_sound:
  AnswerSound (answer_readonly mark_persistent_result) (sem "lean_mark_persistent" sig_ptr_void) ge.
Proof.
  unfold AnswerSound; intros args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->). unfold mark_persistent_result in R.
  destruct args as [|[] []]; try discriminate.
  destruct (Int64.testbit i 0) eqn:T; inv R. apply (contract_mark_persistent _ C); auto.
Qed.

Lemma is_error_answer_sound:
  AnswerSound (answer_readonly (is_error_result loadv_x))
    (sem "lean_io_result_is_error" sig_ptr_bool) ge.
Proof.
  unfold AnswerSound; intros args m t v m' A.
  apply answer_readonly_inv in A as (R & -> & ->). unfold is_error_result in R.
  destruct args as [|p []]; try discriminate. rewrite loadv_x_eq in R.
  destruct (Mem.loadv _ _ _) as [[]|] eqn:L; inv R.
  apply (contract_io_result_is_error _ C); auto.
Qed.

Lemma alloc_ctor_answer_sound:
  AnswerSound (answer_alloc_init ctor_spec) (sem "lean_alloc_ctor" sig_alloc_ctor) ge.
Proof.
  unfold AnswerSound; intros args m t v m' A.
  apply answer_alloc_init_inv in A as (sz & l & m1 & b & S & AL & ST & -> & ->).
  eapply (contract_alloc_ctor _ C); eauto.
Qed.

Lemma ctor_set_answer_sound:
  AnswerSound (answer_ctor_set ge) (sem "lean_ctor_set" sig_ctor_set) ge.
Proof.
  unfold AnswerSound, answer_ctor_set; intros args m t v m' A.
  destruct args as [|[] [|[] [|x []]]]; try discriminate.
  destruct (Senv.block_is_volatile ge b) eqn:V; try discriminate.
  rewrite storev_x_eq in A. destruct (Mem.storev _ _ _ _) eqn:S; inv A.
  apply (contract_ctor_set _ C); auto.
Qed.

Lemma dec_ref_answer_sound:
  AnswerSound answer_dec_ref (sem "lean_dec_ref" sig_ptr_void) ge.
Proof.
  unfold AnswerSound, answer_dec_ref; intros args m t v m' A.
  destruct args as [|[] []]; try discriminate.
  destruct (Ptrofs.eq_dec i Ptrofs.zero); try discriminate. subst i.
  rewrite unshared_scalar_ctor_x in A.
  destruct (unshared_scalar_ctor Mem.loadv m _) eqn:U; try discriminate.
  rewrite load_x_eq in A.
  destruct (Mem.load _ _ _ _) as [[]|] eqn:L; try discriminate.
  destruct (Val.eq _ _) as [E|]; try discriminate.
  rewrite free_x_eq in A. destruct (Mem.free _ _ _ _) eqn:F; inv A.
  rewrite E in L. eapply (contract_dec_ref _ C); eauto.
Qed.

Lemma initializer_answer_sound: forall name,
  In name inits ->
  AnswerSound (answer_alloc_init initializer_spec) (sem name sig_module_initializer) ge.
Proof.
  unfold AnswerSound; intros name IN args m t v m' A.
  apply answer_alloc_init_inv in A as (sz & l & m1 & b & S & AL & ST & -> & ->).
  unfold initializer_spec in S. destruct args as [|[] []]; inv S.
  eapply (contract_module_initializer _ _ MI); [exact IN|]. exists m1; split; eauto.
Qed.

Lemma contract_answer_sound: forall name sg,
  AnswerSound (contract_answer ge inits name sg) (sem name sg) ge.
Proof.
  intros. unfold contract_answer.
  apply uint_answer_sound.
  apply oracle_entry_sound.
    apply no_args_answer_sound; apply (contract_initialize _ C).
  apply oracle_entry_sound.
    apply no_args_answer_sound; apply (contract_initialize_runtime_module _ C).
  apply oracle_entry_sound.
    apply no_args_answer_sound; apply (contract_io_mark_end_initialization _ C).
  apply oracle_entry_sound.
    apply no_args_answer_sound; apply (contract_init_task_manager _ C).
  apply oracle_entry_sound.
    apply no_args_answer_sound; apply (contract_finalize_task_manager _ C).
  apply oracle_entry_sound. apply setup_args_answer_sound.
  apply oracle_entry_sound. apply box_uint_answer_sound.
  apply oracle_entry_sound. apply mark_persistent_answer_sound.
  apply oracle_entry_sound. apply is_error_answer_sound.
  apply oracle_entry_sound. apply alloc_ctor_answer_sound.
  apply oracle_entry_sound. apply ctor_set_answer_sound.
  apply oracle_entry_sound. apply dec_ref_answer_sound.
  destruct (in_dec string_dec name inits); [|apply no_answer_sound].
  destruct (signature_eq sg sig_module_initializer); [subst; apply initializer_answer_sound; auto|].
  apply no_answer_sound.
Qed.

End ORACLE_SOUND.

(** The call [c] is an external function call whose behaviour is a member
  of [sem]. *)
Definition CallIn (sem: string -> signature -> extcall_sem) (ge: Senv.t) (c: call) : Prop :=
  match c.(c_ef) with
  | EF_external name sg => sem name sg ge c.(c_args) c.(c_m) c.(c_t) c.(c_v) c.(c_m')
  | _ => False
  end.

(** Every call the contract oracle answers is a member of every
  interpretation satisfying the contracts. *)
Theorem contract_oracle_answered_in: forall inits sem ge c,
  LeanRuntimeContracts sem -> ModuleInitializerContracts inits sem ->
  answered (contract_oracle ge inits) c -> CallIn sem ge c.
Proof.
  unfold answered, CallIn, contract_oracle; intros inits sem ge c C MI A.
  destruct (c_ef c); try discriminate.
  eapply contract_answer_sound; eauto.
Qed.

(** The calls recorded by a run with the contract oracle are positive
  membership facts of every interpretation satisfying the contracts. *)
Theorem recorded_calls_in: forall p inits sem fuel t r calls,
  LeanRuntimeContracts sem -> ModuleInitializerContracts inits sem ->
  run_program_rec p (contract_oracle (globalenv p) inits) fuel = Some (t, r, calls) ->
  Forall (CallIn sem (globalenv p)) calls.
Proof.
  intros p inits sem fuel t r calls C MI R. apply run_program_rec_answered in R.
  eapply Forall_impl; [|exact R]. intros c A. eapply contract_oracle_answered_in; eauto.
Qed.

Lemma call_in_sound: forall ge c, CallIn external_functions_sem ge c -> CallSound ge c.
Proof. unfold CallIn, CallSound; intros. destruct (c_ef c); try contradiction. exact H. Qed.

(** The recorded calls are members of CompCert's [external_call] when
  [external_functions_sem] satisfies the contracts. *)
Theorem recorded_calls_sound: forall p inits fuel t r calls,
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  run_program_rec p (contract_oracle (globalenv p) inits) fuel = Some (t, r, calls) ->
  Forall (CallSound (globalenv p)) calls.
Proof.
  intros. eapply Forall_impl; [|eapply recorded_calls_in; eauto]. apply call_in_sound.
Qed.

(** The recorded calls are members of the model [lean_runtime_model]: the
  interpretation of [lean_runtime_contracts_satisfiable] contains them. *)
Theorem recorded_calls_in_model: forall p inits fuel t r calls,
  initializers_disjoint inits = true ->
  run_program_rec p (contract_oracle (globalenv p) inits) fuel = Some (t, r, calls) ->
  Forall (CallIn (lean_runtime_model inits) (globalenv p)) calls.
Proof.
  intros p inits fuel t r calls D R. eapply recorded_calls_in;
    [apply lean_runtime_model_contracts | apply lean_runtime_model_initializers; exact D | exact R].
Qed.

(** The call [c] is a call of an external function that is a runtime
  function of [lean_runtime_names] or a module initializer of [inits]. *)
Definition CallContracted (inits: list string) (c: call) : Prop :=
  exists name sg, c.(c_ef) = EF_external name sg /\
    (In name lean_runtime_names \/ In name inits).

Lemma oracle_entry_some: forall name n sg s a rest args m r,
  oracle_entry name n sg s a rest args m = Some r -> name = n \/ rest args m = Some r.
Proof.
  unfold oracle_entry; intros name n sg s a rest args m r H.
  destruct (String.eqb name n) eqn:E.
  - left. apply String.eqb_eq; exact E.
  - right; exact H.
Qed.

Lemma contract_answer_some: forall ge inits name sg args m r,
  contract_answer ge inits name sg args m = Some r ->
  In name lean_runtime_names \/ In name inits.
Proof.
  unfold contract_answer, uint_answer; intros ge inits name sg args m r H.
  destruct (uint_function_of name) as [f|] eqn:U.
  - left. unfold lean_runtime_names. apply in_or_app. left.
    unfold uint_function_of in U.
    destruct (find (fun e => String.eqb name (fst e)) uint_functions) as [[n g]|] eqn:F;
      [|discriminate].
    apply find_some in F as [F E]. simpl in E. apply String.eqb_eq in E. subst n.
    apply (in_map fst) in F. exact F.
  - repeat (apply oracle_entry_some in H as [-> | H];
      [left; unfold lean_runtime_names; apply in_or_app; right;
       repeat (solve [left; reflexivity] || right)|]).
    destruct (in_dec string_dec name inits) as [IN|NIN]; [right; exact IN|].
    unfold no_answer in H. discriminate.
Qed.

(** Every call the contract oracle answers is a call of a runtime function
  of [lean_runtime_names] or of a module initializer of [inits]. *)
Theorem contract_oracle_answered_contracted: forall ge inits c,
  answered (contract_oracle ge inits) c -> CallContracted inits c.
Proof.
  intros ge inits c A. unfold answered, contract_oracle in A. unfold CallContracted.
  destruct (c_ef c) eqn:E; try discriminate.
  exists name, sg; split; [reflexivity|]. eapply contract_answer_some; eauto.
Qed.

(** A run with the contract oracle calls no external function but the
  runtime functions of [lean_runtime_names] and the module initializers of
  [inits]. *)
Theorem recorded_calls_contracted: forall p inits fuel t r calls,
  run_program_rec p (contract_oracle (globalenv p) inits) fuel = Some (t, r, calls) ->
  Forall (CallContracted inits) calls.
Proof.
  intros p inits fuel t r calls R. apply run_program_rec_answered in R.
  eapply Forall_impl; [|exact R]. intros c A. eapply contract_oracle_answered_contracted; eauto.
Qed.

(** A run of the interpreter with the contract oracle that ends with
  trace [t] and result [r] is a terminating behaviour of CompCert's Clight
  semantics, if [external_functions_sem] satisfies the contracts.  The run
  appears only inside the [match], so that only [vm_compute] (in the
  caller's proof of the second premise) evaluates it. *)
Theorem run_contracts_terminates: forall p inits fuel t r,
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  match run_program_rec p (contract_oracle (globalenv p) inits) fuel with
  | Some (t', r', _) => t' = t /\ r' = r
  | None => False
  end ->
  program_behaves (semantics1 p) (Terminates t r).
Proof.
  intros p inits fuel t r C MI SH.
  destruct (run_program_rec p (contract_oracle (globalenv p) inits) fuel)
    as [[[t' r'] cs]|] eqn:R; [|contradiction].
  destruct SH; subst t' r'.
  eapply run_program_rec_terminates; [exact R|]. eapply recorded_calls_sound; eauto.
Qed.

(** ** The internal [lean_run_main]

  An external [lean_run_main] cannot run its callback in CompCert's
  semantics: [extcall_properties] has no callbacks.  [wrap_run_main p]
  replaces the declaration of the external [lean_run_main] by an internal
  Clight function of the same type that calls its first argument on the
  other two and returns the result.  The callback then runs in
  [Clight.semantics1] as part of the program; no contract is assumed for
  [lean_run_main].  The binary must be compiled from [wrap_run_main p]
  (audit/compcert/README.md, "The run_main wrapper"). *)

Definition run_main_fn : ident := 1%positive.
Definition run_main_argc : ident := 2%positive.
Definition run_main_argv : ident := 3%positive.
Definition run_main_result : ident := 4%positive.

(** The forwarder for parameter types [fty; targc; targv]. *)
Definition run_main_forwarder (targs: list type) (tres: type) (cc: calling_convention)
    : option function :=
  match targs with
  | fty :: targc :: targv :: nil =>
      Some {| fn_return := tres; fn_callconv := cc;
              fn_params := (run_main_fn, fty) :: (run_main_argc, targc)
                           :: (run_main_argv, targv) :: nil;
              fn_vars := nil;
              fn_temps := (run_main_result, tres) :: nil;
              fn_body :=
                Ssequence
                  (Scall (Some run_main_result) (Evar run_main_fn fty)
                     (Evar run_main_argc targc :: Evar run_main_argv targv :: nil))
                  (Sreturn (Some (Etempvar run_main_result tres))) |}
  | _ => None
  end.

Definition wrap_run_main_def (d: ident * globdef Clight.fundef type)
    : ident * globdef Clight.fundef type :=
  match d with
  | (id, Gfun (External (EF_external name sg) targs tres cc)) =>
      if String.eqb name "lean_run_main" then
        match run_main_forwarder targs tres cc with
        | Some f => (id, Gfun (Internal f))
        | None => d
        end
      else d
  | _ => d
  end.

Definition wrap_run_main (p: program) : program :=
  {| prog_defs := map wrap_run_main_def (prog_defs p);
     prog_public := prog_public p;
     prog_main := prog_main p;
     prog_types := prog_types p;
     prog_comp_env := prog_comp_env p;
     prog_comp_env_eq := prog_comp_env_eq p |}.

(** The forwarder has the type of the external it replaces. *)
Lemma run_main_forwarder_type: forall targs tres cc f,
  run_main_forwarder targs tres cc = Some f ->
  type_of_function f = Tfunction targs tres cc.
Proof.
  unfold run_main_forwarder; intros.
  destruct targs as [|fty [|targc [|targv []]]]; inv H. reflexivity.
Qed.

(** The wrapper changes no identifier and no type of a global
  definition. *)
Lemma wrap_run_main_def_ident: forall d, fst (wrap_run_main_def d) = fst d.
Proof.
  intros [id g]. unfold wrap_run_main_def.
  destruct g as [[|[]]|]; auto.
  destruct (String.eqb _ _); auto. destruct (run_main_forwarder _ _ _); auto.
Qed.

(** *** Lean module initializers are disjoint from the runtime functions *)

(** A list of names that all start with [p] is disjoint from a list of
  names none of which starts with [p]. *)
Lemma disjoint_of_prefix: forall (p: string) (names inits: list string),
  forallb (fun n => negb (String.prefix p n)) names = true ->
  Forall (fun n => String.prefix p n = true) inits ->
  forallb (fun n => negb (existsb (String.eqb n) names)) inits = true.
Proof.
  intros p names inits N I. apply forallb_forall. intros n IN.
  apply negb_true_iff. apply not_true_iff_false. intros E.
  apply existsb_exists in E as [h [H EQ]]. apply String.eqb_eq in EQ. subst h.
  rewrite forallb_forall in N. specialize (N n H). apply negb_true_iff in N.
  rewrite Forall_forall in I. rewrite (I n IN) in N. discriminate.
Qed.

(** Lean names the initializer of module [M] [initialize_M]; no runtime
  function name starts with [initialize_], so [initializers_disjoint]
  holds at every list of such names. *)
Theorem initializers_disjoint_initializers: forall inits,
  Forall (fun n => String.prefix "initialize_" n = true) inits ->
  initializers_disjoint inits = true.
Proof. intros inits I. apply disjoint_of_prefix with "initialize_"; [vm_compute; reflexivity | exact I]. Qed.
