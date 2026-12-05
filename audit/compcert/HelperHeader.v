(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1: the header invariant at the call sites and the allocation contracts as malloc steps

  Continues audit/compcert/HelperAlloc.v (same section variables).

  - The header invariant at the call sites: [new_obj] (an allocation
    returns a fresh object with an initialized header word and keeps every other one) holds
    of [core_out], both branches of [lean_alloc_small_object], [header_alloc_out] and
    [contract_alloc_ctor] ([ctor_alloc_new]); [ctor_memory_fresh] and [alloc_ctor_new] carry it through
    [lean_alloc_ctor_memory] and [lean_alloc_ctor] (whose [lean_set_st_header] initializes the
    word, whatever the allocator left there), [mk_ok_new] through [lean_ctor_set]
    ([ctor_set_keeps]), and [mk_ok_alloc_new] is the composite; [is_result_keeps],
    [get_value_keeps], [get_rc_keeps], [set_rc_keeps], [sub_rc_keeps], [set_scalar_keeps]
    ([keeps_hdr]), [free_keeps_other] and [dec_ref_keeps_other] ([keeps_other_hdr]) keep it;
    [is_error_new] closes the premise [obj_arg] of [is_error_direct] at the object an
    allocation returned.
  - The allocation contracts and CompCert's [malloc] and [free]: [core_malloc_sem],
    [alloc_big_malloc_sem], [header_alloc_malloc_sem] and [ctor_alloc_malloc_sem]
    start each allocation outcome with an [extcall_malloc_sem] step, and [free_out_free_sem]
    is [extcall_free_sem]; audit/compcert/HelperAccess.v composes them with Bridge.Access's
    [malloc_sem_match] and [free_sem_match].  Values: [val_out] (the result is a
    [ptr_val]) of [box_out], [box_uint32_out], every [new_obj] relation ([new_obj_val_out]),
    [ctor_get_out] and [get_value_out]; [ctor_set_load] (the field reads back as stored).
  Premises: none beyond each statement's hypotheses.  Scope: every argument and memory the
  statements quantify over, at the outcome relations of HelperBodies.v and HelperAlloc.v. *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Import Bridge.HelperBodies Bridge.HelperAlloc.

Section BODIES.

Variable ge: genv.
Variable dbg: list (ident * type) -> statement -> statement.
Hypothesis DBG: debug_ok ge dbg.

(** The names of HelperBodies.v at this section's [ge], [dbg] and [DBG]. *)
Local Abbreviation is_result_meets := (HelperBodies.is_result_meets ge dbg DBG).
Local Abbreviation is_error_direct := (HelperBodies.is_error_direct ge dbg DBG).

(** The names of HelperAlloc.v at this section's [ge], [dbg] and [DBG]. *)

Local Open Scope string_scope.

(** * The header invariant at the call sites

    [is_result_out] reads the 32-bit header word, which [contract_io_result_is_error]'s byte
    load does not give ([is_error_direct] needs [obj_arg]).  The statements below carry the
    invariant from the allocation helpers through their clients at the outcome relations the
    bodies above meet: an allocation returns a fresh object whose header word is initialized
    ([new_obj]) and keeps that of every other object; [lean_ctor_set], the result helpers,
    the reference-count helpers and [lean_dec_ref] keep it ([keeps_hdr], [keeps_other_hdr]:
    [lean_dec_ref] may free its own object).  [is_error_new] is the call site: the object an
    allocation returns, after any steps that keep header words, satisfies [obj_arg], so
    [contract_io_result_is_error]'s outcomes there are those of [is_result_out 1]. *)

(** An allocation helper: it returns offset 0 of a block that is not valid before the call,
    and every object whose header word was initialized keeps it. *)
Definition fresh_obj (K: contract) : Prop :=
  forall vargs m t v m', K vargs m t v m' ->
  exists b, v = Vptr b Ptrofs.zero /\ ~ Mem.valid_block m b /\ hdr_kept m m'.

(** In addition, the header word of the returned object is initialized. *)
Definition new_obj (K: contract) : Prop :=
  forall vargs m t v m', K vargs m t v m' ->
  exists b, v = Vptr b Ptrofs.zero /\ ~ Mem.valid_block m b /\ hdr_kept m m' /\ hdr_init m' b.

(** A helper called at an object pointer that keeps the header word of every object. *)
Definition keeps_hdr (K: contract) : Prop :=
  forall b rest m t v m', K (Vptr b Ptrofs.zero :: rest) m t v m' -> hdr_kept m m'.

(** A helper called at an object pointer that keeps the header word of every other object. *)
Definition keeps_other_hdr (K: contract) : Prop :=
  forall b rest m t v m', K (Vptr b Ptrofs.zero :: rest) m t v m' ->
  forall b0, b0 <> b -> hdr_init m b0 -> hdr_init m' b0.

Lemma hdr_kept_refl: forall m, hdr_kept m m.
Proof. intros m b H. exact H. Qed.

Lemma hdr_kept_trans: forall m1 m2 m3, hdr_kept m1 m2 -> hdr_kept m2 m3 -> hdr_kept m1 m3.
Proof. intros m1 m2 m3 P Q b H. apply Q, P, H. Qed.

Lemma new_obj_fresh: forall K, new_obj K -> fresh_obj K.
Proof.
  intros K N vargs m t v m' H. destruct (N _ _ _ _ _ H) as (b & E & F & P & _).
  exists b. auto.
Qed.

Lemma keeps_hdr_other: forall K, keeps_hdr K -> keeps_other_hdr K.
Proof. intros K P b rest m t v m' H b0 _ H0. exact (P _ _ _ _ _ _ H b0 H0). Qed.

(** The allocation helpers: [contract_alloc_small_object_core] ([core_out]), both branches
    of [lean_alloc_small_object], [contract_alloc_object] and [contract_mi_malloc]
    ([header_alloc_out]), and [contract_alloc_ctor]. *)
Lemma core_new: new_obj core_out.
Proof.
  intros vargs m t v m' (n & m1 & b & m2 & m3 & _ & _ & -> & _ & A & S2 & S3 & S4).
  destruct (hdr_init_small_object_core _ _ _ _ _ _ _ A S2 S3 S4) as (I & P).
  exists b. split; [reflexivity|]. split; [exact (Mem.fresh_block_alloc _ _ _ _ _ A)|]. auto.
Qed.

Lemma alloc_small_new: new_obj alloc_small_out.
Proof. intros vargs m t v m' (n & _ & K). exact (core_new _ _ _ _ _ K). Qed.

Lemma alloc_big_new: forall mi, new_obj (alloc_big_out mi).
Proof.
  intros mi vargs m t v m' (n & b & m1 & m2 & w & m3 & _ & _ & -> & _ & A & S2 & S3 & _ & S4).
  destruct (hdr_init_alloc_object _ _ _ _ _ _ _ _ _ A S2 S3) as (_ & P).
  exists b. split; [reflexivity|]. split; [exact (Mem.fresh_block_alloc _ _ _ _ _ A)|].
  split; [| eapply hdr_init_store_word; exact S4].
  intros b0 H0. assert (D: b0 <> b).
  { intros ->. apply (Mem.fresh_block_alloc _ _ _ _ _ A). exact (hdr_init_valid _ _ H0). }
  eapply hdr_init_store_other; [exact S4 | left; exact D | apply P; exact H0].
Qed.

Lemma alloc_small_object_new: forall mi,
  new_obj (fun vargs m t v m' => alloc_small_out vargs m t v m' \/ alloc_big_out mi vargs m t v m').
Proof.
  intros mi vargs m t v m' [K|K]; [exact (alloc_small_new _ _ _ _ _ K) | exact (alloc_big_new mi _ _ _ _ _ K)].
Qed.

Lemma header_alloc_new: forall hw, new_obj (header_alloc_out hw).
Proof.
  intros hw vargs m t v m' (n & m1 & b & m2 & h & _ & _ & -> & _ & A & S2 & S3).
  destruct (hdr_init_alloc_object _ _ _ _ _ _ _ _ _ A S2 S3) as (I & P).
  exists b. split; [reflexivity|]. split; [exact (Mem.fresh_block_alloc _ _ _ _ _ A)|]. auto.
Qed.

Lemma ctor_alloc_new: forall se,
  new_obj (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se).
Proof.
  intros se vargs m t v m' H. destruct H as [args sz l m0 m1 b m2 S A L].
  destruct (hdr_init_ctor_alloc _ _ _ _ _ _ _ S A L) as (I & P).
  exists b. split; [reflexivity|]. split; [exact (Mem.fresh_block_alloc _ _ _ _ _ A)|]. auto.
Qed.

(** [lean_alloc_ctor_memory] keeps a fresh object fresh (its padding store is into it), and
    [lean_alloc_ctor] initializes its header word ([lean_set_st_header], [st_header_hdr])
    whatever the allocator left there. *)
Lemma ctor_memory_fresh: forall K, fresh_obj K -> fresh_obj (ctor_memory_out K).
Proof.
  intros K F vargs m t v m' (n & b & m1 & _ & _ & -> & H & S).
  destruct (F _ _ _ _ _ H) as (b' & E & N & P). injection E as E. subst b'.
  exists b. split; [reflexivity|]. split; [exact N|].
  intros b0 H0. assert (D: b0 <> b) by (intros ->; exact (N (hdr_init_valid _ _ H0))).
  destruct (Int.ltu n (align8 n)).
  - eapply hdr_init_store_other; [exact S | left; exact D | apply P; exact H0].
  - subst m'. apply P; exact H0.
Qed.

Lemma alloc_ctor_new: forall KM, fresh_obj KM -> new_obj (alloc_ctor_out KM).
Proof.
  intros KM F vargs m t v m' (tg & no & ss & b & ofs & m1 & _ & _ & -> & H & S).
  destruct (F _ _ _ _ _ H) as (b' & E & N & P). injection E as E1 E2. subst b' ofs.
  destruct (st_header_hdr _ _ _ _ _ _ _ S) as (P' & I).
  exists b. split; [reflexivity|]. split; [exact N|]. split; [|exact I].
  exact (hdr_kept_trans _ _ _ P P').
Qed.

(** [lean_ctor_set] keeps every header word ([ctor_set_hdr]), so [lean_io_result_mk_ok]
    returns a fresh object with an initialized header word. *)
Lemma ctor_set_keeps: keeps_hdr ctor_set_out.
Proof.
  intros b rest m t v m' H. pose proof H as (b' & ofs & i & x & E & _). inv E.
  exact (ctor_set_hdr _ _ _ _ _ _ _ H).
Qed.

Lemma mk_ok_new: forall KA KS, new_obj KA -> keeps_hdr KS -> new_obj (mk_ok_out KA KS).
Proof.
  intros KA KS NA KK vargs m t v m' (x & b & ofs & m1 & _ & _ & _ & -> & H & S).
  destruct (NA _ _ _ _ _ H) as (b' & E & N & P & I). injection E as E1 E2. subst b' ofs.
  pose proof (KK _ _ _ _ _ _ S) as P'.
  exists b. split; [reflexivity|]. split; [exact N|].
  split; [exact (hdr_kept_trans _ _ _ P P') | exact (P' _ I)].
Qed.

(** The outcome relations of the bodies above, composed as the exports call them:
    [lean_io_result_mk_ok] over [lean_alloc_ctor] over [lean_alloc_ctor_memory] over both
    branches of [lean_alloc_small_object] (at every [mi_malloc] outcome relation [mi]), with
    [lean_ctor_set]. *)
Theorem mk_ok_alloc_new: forall mi,
  new_obj (mk_ok_out (alloc_ctor_out (ctor_memory_out
    (fun vargs m t v m' => alloc_small_out vargs m t v m' \/ alloc_big_out mi vargs m t v m')))
    ctor_set_out).
Proof.
  intros mi. apply mk_ok_new; [| exact ctor_set_keeps].
  apply alloc_ctor_new, ctor_memory_fresh, new_obj_fresh, alloc_small_object_new.
Qed.

(** The clients: the result helpers and [lean_ctor_get] read only; the reference-count
    stores and the field and scalar stores keep every header word; [lean_dec_ref] keeps that
    of every other object, given that [lean_dec_ref_cold] does, as [free_out] does. *)
Lemma is_result_keeps: forall c, keeps_hdr (is_result_out c).
Proof.
  intros c b rest m t v m' (b' & ofs & w & tg & _ & _ & _ & _ & _ & _ & ->). apply hdr_kept_refl.
Qed.

Lemma get_value_keeps: keeps_hdr get_value_out.
Proof. intros b rest m t v m' (b' & ofs & _ & _ & _ & _ & ->). apply hdr_kept_refl. Qed.

Lemma get_rc_keeps: keeps_hdr get_rc_out.
Proof. intros b rest m t v m' (b' & ofs & n & _ & _ & _ & _ & ->). apply hdr_kept_refl. Qed.

Lemma set_rc_keeps: keeps_hdr set_rc_out.
Proof.
  intros b rest m t v m' H. pose proof H as (b' & ofs & n & E & _). inv E.
  exact (set_rc_hdr _ _ _ _ _ _ H).
Qed.

Lemma sub_rc_keeps: keeps_hdr sub_rc_out.
Proof.
  intros b rest m t v m' H. pose proof H as (b' & ofs & n & s & E & _). inv E.
  exact (sub_rc_hdr _ _ _ _ _ _ H).
Qed.

Lemma set_scalar_keeps: forall ty chunk, keeps_hdr (set_scalar_out ty chunk).
Proof.
  intros ty chunk b rest m t v m' H. pose proof H as (b' & ofs & n & y & y' & E & _). inv E.
  exact (set_scalar_hdr _ _ _ _ _ _ _ _ _ H).
Qed.

Lemma free_keeps_other: keeps_other_hdr free_out.
Proof.
  intros b rest m t v m' H b0 D H0. pose proof H as (b' & sz & E & _). inv E.
  exact (free_hdr _ _ _ _ _ H b0 D H0).
Qed.

Lemma dec_ref_keeps_other: forall C, keeps_other_hdr C -> keeps_other_hdr (dec_ref_out C).
Proof.
  intros C KC b rest m t v m' (b' & ofs & n & E & _ & _ & O) b0 D H0. inv E.
  destruct (Int.lt Int.one n).
  - destruct O as [_ S]. unfold Mem.storev in S. rewrite Ptrofs.unsigned_zero in S.
    refine (hdr_kept_store _ _ _ _ _ _ S _ b0 H0).
    right. unfold lean_header_word_offset. simpl. lia.
  - destruct (Int.eq n Int.zero).
    + destruct O as [_ ->]. exact H0.
    + exact (KC _ _ _ _ _ _ O b0 D H0).
Qed.

(** The call site of [lean_io_result_is_error]: at the object an allocation helper
    returned, after steps that keep header words (for example [keeps_hdr] helpers at any
    object and [keeps_other_hdr] helpers at the other objects), every outcome of
    [contract_io_result_is_error] is one of [is_result_out 1], the relation
    [is_result_meets] proves of the body. *)
Theorem is_error_new: forall K vargs m t r m1 m2 t' v' m3,
  new_obj K -> K vargs m t r m1 -> hdr_kept m1 m2 ->
  is_error_field (r :: nil) m2 t' v' m3 -> is_result_out 1 (r :: nil) m2 t' v' m3.
Proof.
  intros K vargs m t r m1 m2 t' v' m3 N H P E.
  destruct (N _ _ _ _ _ H) as (b & -> & _ & _ & I).
  apply is_error_field_out. split; [| exact E]. exists b, nil. split; [reflexivity | exact (P _ I)].
Qed.

(** * The allocation contracts and CompCert's [malloc] and [free]; values

    Every allocation outcome relation above starts with the two steps of CompCert's
    [extcall_malloc_sem] (a fresh block from [- size_chunk Mptr], the size word there) at its
    size, and [free_out], the outcome of [contract_dec_ref] and [contract_dec_ref_cold], is an
    outcome of [extcall_free_sem].  Bridge.Access relates those two to the Lean side's
    [State.malloc] and [State.mallocFree] ([malloc_sem_match], [free_sem_match]);
    audit/compcert/HelperAccess.v composes them.  What stays a premise: the contracts
    themselves (an allocation always succeeds; the size word at [-8], which mimalloc does not
    keep), and [mem_match] of the states before the call. *)
Lemma free_out_free_sem: forall se vargs m t v m',
  free_out vargs m t v m' -> extcall_free_sem se vargs m t v m'.
Proof.
  intros se vargs m t v m' (b & sz & -> & -> & -> & _ & L & F).
  eapply extcall_free_sem_ptr; eassumption.
Qed.

Lemma core_malloc_sem: forall se vargs m t v m',
  core_out vargs m t v m' -> exists n b m2 m3,
  vargs = Vint n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  extcall_malloc_sem se (Vptrofs (Ptrofs.of_intu n) :: nil) m E0 (Vptr b Ptrofs.zero) m2 /\
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 /\
  Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint n) = Some m'.
Proof.
  intros se vargs m t v m' (n & m1 & b & m2 & m3 & -> & -> & -> & _ & A & S2 & S3 & S4).
  exists n, b, m2, m3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eapply extcall_malloc_sem_intro; eassumption |]. auto.
Qed.

Lemma alloc_big_malloc_sem: forall se mi vargs m t v m',
  alloc_big_out mi vargs m t v m' -> exists n b m2 w m3,
  vargs = Vint n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  extcall_malloc_sem se (Vptrofs (Ptrofs.of_int64 (Int64.repr (Int.unsigned (align8 n)))) :: nil)
    m E0 (Vptr b Ptrofs.zero) m2 /\
  Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 /\
  Mem.store Mint32 m3 b lean_header_word_offset
    (Vint (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w (align8 n)))
    = Some m'.
Proof.
  intros se mi vargs m t v m' (n & b & m1 & m2 & w & m3 & -> & -> & -> & _ & A & S2 & S3 & _ & S4).
  exists n, b, m2, w, m3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eapply extcall_malloc_sem_intro; eassumption |]. auto.
Qed.

Lemma header_alloc_malloc_sem: forall se hw vargs m t v m',
  header_alloc_out hw vargs m t v m' -> exists n b m2 h,
  vargs = Vlong n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  extcall_malloc_sem se (Vptrofs (Ptrofs.of_int64 n) :: nil) m E0 (Vptr b Ptrofs.zero) m2 /\
  Mem.store Mint32 m2 b lean_header_word_offset (Vint (hw h)) = Some m'.
Proof.
  intros se hw vargs m t v m' (n & m1 & b & m2 & h & -> & -> & -> & _ & A & S2 & S3).
  exists n, b, m2, h. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eapply extcall_malloc_sem_intro; eassumption | exact S3].
Qed.

Lemma ctor_alloc_malloc_sem: forall se vargs m t v m',
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m' ->
  exists sz l b m2,
  LeanRuntimeContracts.ctor_spec vargs = Some (sz, l) /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  extcall_malloc_sem se (Vptrofs sz :: nil) m E0 (Vptr b Ptrofs.zero) m2 /\
  LeanRuntimeContracts.store_list m2 b l = Some m'.
Proof.
  intros se vargs m t v m' H. destruct H as [args sz l m0 m1 b m3 S A L].
  unfold LeanRuntimeContracts.object_stores in L. simpl in L.
  destruct (Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs sz)) as [m2|] eqn:S2; [|discriminate L].
  exists sz, l, b, m2. split; [exact S|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eapply extcall_malloc_sem_intro; eassumption | exact L].
Qed.

(** [ptr_val]: the values the helpers return as a [lean_object *] are pointers or boxed
    scalars, and a field that [lean_ctor_set] stored loads back as the stored value, so the
    premise [ptr_val] of [ctor_set_out] and [mk_ok_out] holds at every value that comes from
    [lean_box], [lean_box_uint32], an allocation, [lean_ctor_get] or
    [lean_io_result_get_value]; what stays a premise is [ptr_val] of the values the compiled
    Lean code itself passes (the value representation of the Lean side), and [ptr_val] of the
    field contents that [ctor_get_out] and [get_value_out] state. *)
Definition val_out (K: contract) : Prop :=
  forall vargs m t v m', K vargs m t v m' -> ptr_val v.

Lemma box_val_out: val_out box_out.
Proof. intros vargs m t v m' (n & _ & _ & -> & _). exact I. Qed.

Lemma box_uint32_val_out: val_out box_uint32_out.
Proof. intros vargs m t v m' (n & _ & _ & -> & _). exact I. Qed.

Lemma new_obj_val_out: forall K, new_obj K -> val_out K.
Proof. intros K N vargs m t v m' H. destruct (N _ _ _ _ _ H) as (b & -> & _). exact I. Qed.

Lemma ctor_get_val_out: val_out ctor_get_out.
Proof. intros vargs m t v m' (b & ofs & i & _ & _ & P & _). exact P. Qed.

Lemma get_value_val_out: val_out get_value_out.
Proof. intros vargs m t v m' (b & ofs & _ & _ & P & _). exact P. Qed.

Lemma ctor_set_load: forall b ofs i x m t v m',
  ctor_set_out (Vptr b ofs :: Vint i :: x :: nil) m t v m' ->
  Mem.loadv Mptr m' (Vptr b (Ptrofs.add ofs (LeanRuntimeContracts.field_offset i))) = Some x.
Proof.
  intros b ofs i x m t v m' (b' & ofs' & i' & x' & E & P & S & _). inv E.
  unfold Mem.storev in S. unfold Mem.loadv. revert S.
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c; [|discriminate] end.
  intros S. rewrite (Mem.load_store_same _ _ _ _ _ _ S).
  destruct x'; try contradiction; reflexivity.
Qed.

Local Close Scope string_scope.

End BODIES.
