(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1: [lean_alloc_ctor]'s body has the field's outcome

  Continues audit/compcert/HelperAlloc.v.  The field [contract_alloc_ctor]
  (LeanRuntimeContracts.v) grants [lean_alloc_ctor] the outcome [alloc_init_sem ctor_spec]:
  at an argument [ctor_spec] accepts and a memory, one [Mem.alloc] and one [store_list], so
  one trace, result and final memory ([alloc_init_det]).  HelperAlloc.v's
  [alloc_ctor_out_exact] takes every outcome of the body to that outcome; the statements
  here give the other direction, with the same final memory (no relation up to which two
  memories count as one, and nothing about CompCert's [ec_determ] changes):
  - [alloc_ctor_small_exists], [alloc_ctor_big_exists], [alloc_ctor_exists]: at every
    argument [ctor_spec] accepts and every memory, the body's outcome relation
    ([alloc_ctor_out] over [ctor_memory_out] over both branches of
    [lean_alloc_small_object], [mi_malloc] at the semantics [sem] of the helper record) has
    an outcome: the small branch from [Mem.alloc] alone, the large one from
    [contract_mi_malloc]'s outcome ([ctor_memory_out_exists]); [st_header_out_exists] gives
    [lean_set_st_header]'s stores and loads.
  - [alloc_ctor_field_out]: every outcome of the field is an outcome of the body's relation
    (the body's outcome there is the field's by [alloc_ctor_out_exact] and [alloc_init_det]);
    [alloc_ctor_field_iff]: at the arguments [ctor_spec] accepts the two relations are equal.
  - [alloc_ctor_field_meets]: a body that meets the body's relation (as [alloc_ctor_meets]
    gives [lean_alloc_ctor]'s, at its callees' bodies) meets the field: [body_meets] at the
    field's own memory, as [Internalize.int_body] needs.
  - [mk_ok_exists]: [lean_io_result_mk_ok]'s outcome relation over the field and
    [ctor_set_out] has an outcome at every pointer or boxed scalar.
  - [alloc_ctor_chain]: [lean_alloc_ctor]'s body meets the field in every
    global environment where its callees are found at their names with HelperBodies.v's
    bodies (and the three externals at the helper record's names and signatures): the body
    theorems of the callees composed under [alloc_ctor_field_meets].  [found_transf],
    [found_simpl], [found_simpl_ext] and [cenv_simpl] carry [found] and the composites over
    CompCert's SimplLocals, and [found_src] computes [found] at a closed program; with them
    audit/compcert/helper_exports.sh --ctor proves [Ctor<X>.alloc_ctor_export], the field at
    the [lean_alloc_ctor] of ccomp's export of each C4 module after SimplLocals.
  - [alloc_ctor_chain_on] (K48): the chain under
    [alloc_ctor_externals_on], K38 with its [mi_malloc] field only at the sizes lean.h:517
    passes ([mi_malloc_size_ok]); [alloc_ctor_chain_ext], the chain under K38, is its corollary
    by [alloc_ctor_externals_on_of].
  Premises: the helper record [LeanRuntimeHelperContracts] (only for [mi_malloc] on the
  large branch, and in [alloc_ctor_chain] at [external_functions_sem] for the three
  externals).  Scope: every argument and memory the statements quantify over. *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
From compcert Require SimplLocals SimplLocalsproof.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers Bridge.InternalizeOn.
Require Import Bridge.HelperBodies Bridge.HelperAlloc.

Local Open Scope string_scope.

(** The outcome relation of [lean_alloc_ctor]'s body at the [mi_malloc] relation [mi]. *)
Definition ctor_body_out (mi: contract) : contract :=
  alloc_ctor_out (ctor_memory_out (fun vargs m t v m' =>
    alloc_small_out vargs m t v m' \/ alloc_big_out mi vargs m t v m')).

(** The field's relation has one outcome per argument and memory. *)
Lemma alloc_init_det: forall spec se vargs m t1 v1 m1 t2 v2 m2,
  LeanRuntimeContracts.alloc_init_sem spec se vargs m t1 v1 m1 ->
  LeanRuntimeContracts.alloc_init_sem spec se vargs m t2 v2 m2 ->
  t1 = t2 /\ v1 = v2 /\ m1 = m2.
Proof.
  intros spec se vargs m t1 v1 m1 t2 v2 m2 H1 H2.
  inversion H1 as [args sz l m0 ma b mf S A L E0 E1 E2 E3 E4]; subst.
  inversion H2 as [args' sz' l' m0' ma' b' mf' S' A' L' F0 F1 F2 F3 F4]; subst.
  rewrite S in S'. injection S' as <- <-. rewrite A in A'. injection A' as <- <-.
  rewrite L in L'. injection L' as <-. auto.
Qed.

Lemma ctor_spec_shape: forall vargs, LeanRuntimeContracts.ctor_spec vargs <> None ->
  exists tg no ss, vargs = Vint tg :: Vint no :: Vint ss :: nil.
Proof.
  intros vargs CS. unfold LeanRuntimeContracts.ctor_spec in CS.
  destruct vargs as [|[] [|[] [|[] [|]]]]; cbn in CS; try congruence; eauto.
Qed.

(** The sizes at the arguments [ctor_spec] accepts: [ctor_size] is at least 8 and at most
    its aligned size, which is below [2^16]. *)
Lemma ctor_sizes: forall tg no ss,
  LeanRuntimeContracts.ctor_spec (Vint tg :: Vint no :: Vint ss :: nil) <> None ->
  8 <= Int.unsigned (ctor_size no ss) <= Int.unsigned (align8 (ctor_size no ss)) /\
  Int.unsigned (align8 (ctor_size no ss)) < 65536.
Proof.
  intros tg no ss CS. unfold LeanRuntimeContracts.ctor_spec in CS.
  match type of CS with context [if ?c then _ else _] => destruct c eqn:BD end; [|congruence].
  apply andb_prop in BD as [BD BS]. apply andb_prop in BD as [BT BN].
  apply Z.leb_le in BT. apply Z.ltb_lt in BN. apply Z.ltb_lt in BS.
  pose proof (Int.unsigned_range no) as RN. pose proof (Int.unsigned_range ss) as RS.
  unfold ctor_size.
  rewrite Int.unsigned_repr by (clear - BN BS RN RS;
    unfold lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *;
    change Int.max_unsigned with 4294967295; lia).
  rewrite align8_object_size by (clear - BN BS RN RS;
    unfold lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *; lia).
  clear - BN BS RN RS.
  unfold LeanRuntimeContracts.object_size, align, lean_object_size_delta, lean_ctor_object_size,
    lean_max_ctor_fields, lean_max_ctor_scalars_size in *.
  Z.div_mod_to_equations. lia.
Qed.

(** [valid_access] through the stores of the context, down to a common memory. *)
Local Ltac va := repeat match goal with
  | H: Mem.store _ ?m1 _ _ _ = Some ?m2 |- Mem.valid_access ?m2 _ _ _ _ =>
      eapply (Mem.store_valid_access_1 _ _ _ _ _ _ H) end.

(** [lean_set_st_header] has an outcome wherever its two words are writable and the header
    word reads back as an integer after the first store. *)
Lemma st_header_out_exists: forall b m1 tg no,
  Mem.valid_access m1 Mint32 b 0 Writable ->
  Mem.valid_access m1 Mint32 b lean_header_word_offset Writable ->
  (forall h1, Mem.store Mint32 m1 b 0 (Vint Int.one) = Some h1 ->
     exists c, Mem.load Mint32 h1 b lean_header_word_offset = Some (Vint c)) ->
  exists m', st_header_out (Vptr b Ptrofs.zero :: Vint tg :: Vint no :: nil) m1 E0 Vundef m'.
Proof.
  intros b m1 tg no V0 V4 L.
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V0) as [h1 T1].
  destruct (L h1 T1) as [c1 L1].
  assert (W1: Mem.valid_access h1 Mint32 b lean_header_word_offset Writable) by (va; exact V4).
  destruct (Mem.valid_access_store _ _ _ _
    (Vint (Int.bitfield_insert lean_object_m_tag_bit 8 c1 tg)) W1) as [h2 T2].
  assert (W2: Mem.valid_access h2 Mint32 b lean_header_word_offset Writable) by (va; exact V4).
  pose proof (Mem.load_store_same _ _ _ _ _ _ T2) as L2. cbn [Val.load_result] in L2.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.bitfield_insert lean_object_m_other_bit 8
    (Int.bitfield_insert lean_object_m_tag_bit 8 c1 tg) no)) W2) as [m' T3].
  exists m', b, Ptrofs.zero, tg, no, h1, c1, h2, (Int.bitfield_insert lean_object_m_tag_bit 8 c1 tg).
  unfold Mem.storev, Mem.loadv. cbv beta iota. rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_zero.
  change (Ptrofs.unsigned (Ptrofs.repr lean_header_word_offset)) with lean_header_word_offset.
  rewrite !zle_true by (unfold lean_header_word_offset; cbn [size_chunk];
    change Ptrofs.modulus with 18446744073709551616; lia).
  repeat split; assumption.
Qed.

(** The small branch: at an argument [ctor_spec] accepts whose aligned size is at most 1024,
    [lean_alloc_small_object_core]'s outcome from [Mem.alloc] extends to an outcome of the
    body's relation, at every [mi]. *)
Lemma alloc_ctor_small_exists: forall mi tg no ss m,
  LeanRuntimeContracts.ctor_spec (Vint tg :: Vint no :: Vint ss :: nil) <> None ->
  Int.unsigned (align8 (ctor_size no ss)) <= 128 * 8 ->
  exists v m', ctor_body_out mi (Vint tg :: Vint no :: Vint ss :: nil) m E0 v m'.
Proof.
  intros mi tg no ss m CS SMALL. unfold ctor_body_out.
  destruct (ctor_sizes tg no ss CS) as (B & A16).
  pose proof (align8_div (ctor_size no ss)) as D8.
  set (n := ctor_size no ss) in *. set (a := align8 n) in *.
  assert (OK: LeanRuntimeHelpers.small_object_size_ok a = true).
  { unfold LeanRuntimeHelpers.small_object_size_ok, LeanRuntimeHelpers.mi_small_size_max,
      lean_object_size_delta.
    apply andb_true_intro; split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. lia.
    - apply Z.eqb_eq. destruct D8 as [k Hk]. rewrite Hk. apply Z_mod_mult.
    - apply Z.leb_le. lia. }
  assert (UP: Ptrofs.unsigned (Ptrofs.of_intu a) = Int.unsigned a).
  { unfold Ptrofs.of_intu, Ptrofs.of_int. apply Ptrofs.unsigned_repr.
    pose proof (Int.unsigned_range_2 a) as R. change Int.max_unsigned with 4294967295 in R.
    unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
    change Archi.ptr64 with true. simpl. lia. }
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu a))) as [ma b] eqn:A.
  assert (V: forall ofs chunk, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= Int.unsigned a ->
            (align_chunk chunk | ofs) -> Mem.valid_access ma chunk b ofs Writable).
  { intros ofs chunk L H D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact L | rewrite UP; exact H | exact D]. }
  destruct (Mem.valid_access_store ma Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu a)))
    as [m2 S1].
  { apply V; [lia | change (size_chunk Mptr) with 8; lia | change (align_chunk Mptr) with 8;
      exists (-1); reflexivity]. }
  destruct (Mem.valid_access_store m2 Mint64 b 0 (Vlong Int64.zero)) as [m3 S2].
  { va. apply V; cbn [size_chunk align_chunk];
      [change (size_chunk Mptr) with 8; lia | lia | apply Z.divide_0_r]. }
  destruct (Mem.valid_access_store m3 Mint16unsigned b lean_header_word_offset (Vint a))
    as [mc S3].
  { va. unfold lean_header_word_offset. apply V; cbn [size_chunk align_chunk];
      [change (size_chunk Mptr) with 8; lia | lia | exists 2; reflexivity]. }
  assert (PDX: exists mp, if Int.ltu n a
    then Mem.store Mint64 mc b (Int.unsigned a - 8) (Vlong Int64.zero) = Some mp else mp = mc).
  { destruct (Int.ltu n a); [|exists mc; reflexivity].
    destruct (Mem.valid_access_store mc Mint64 b (Int.unsigned a - 8) (Vlong Int64.zero))
      as [mp S]; [|exists mp; exact S].
    va. apply V; cbn [size_chunk align_chunk]; [change (size_chunk Mptr) with 8; lia | lia |].
    apply Z.divide_sub_r; [exact D8 | apply Z.divide_refl]. }
  destruct PDX as [mp PD].
  assert (VP: forall ofs chunk, 0 <= ofs -> ofs + size_chunk chunk <= Int.unsigned a ->
            (align_chunk chunk | ofs) -> Mem.valid_access mp chunk b ofs Writable).
  { intros ofs chunk L H D. clear - L H D V S1 S2 S3 PD. revert PD.
    destruct (Int.ltu n a); intros PD; [|subst mp]; va;
      (apply V; [change (size_chunk Mptr) with 8; lia | exact H | exact D]). }
  destruct (st_header_out_exists b mp tg no) as [m' SH].
  { apply VP; cbn [size_chunk align_chunk]; [lia | lia | apply Z.divide_0_r]. }
  { unfold lean_header_word_offset. apply VP; cbn [size_chunk align_chunk];
      [lia | lia | exists 1; reflexivity]. }
  { intros h1 T1. exists a.
    apply (small_header_word ma b _ a (Int.ltu n a) m2 m3 mc mp h1 S1 S2 S3 PD T1).
    - intros P. unfold Int.ltu in P. destruct (zlt (Int.unsigned n) (Int.unsigned a));
        [|discriminate]. destruct D8 as [k Hk]. lia.
    - exact A16.
    - apply Mem.valid_access_implies with Writable; [|constructor]. va. unfold lean_header_word_offset.
      apply VP; cbn [size_chunk align_chunk]; [lia | lia | exists 1; reflexivity]. }
  exists (Vptr b Ptrofs.zero), m'. exists tg, no, ss, b, Ptrofs.zero, mp.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact SH].
  exists n, b, mc. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [|exact PD].
  left. exists n. split; [reflexivity|].
  exists a, ma, b, m2, m3. repeat split; first [reflexivity | assumption].
Qed.

(** The large branch: at an argument [ctor_spec] accepts whose aligned size is above 1024,
    [contract_mi_malloc]'s outcome ([ctor_memory_out_exists]) extends to an outcome of the
    body's relation at [sem]'s [mi_malloc]. *)
Lemma alloc_ctor_big_exists: forall init_run mark_run io_error sem se tg no ss m,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  LeanRuntimeContracts.ctor_spec (Vint tg :: Vint no :: Vint ss :: nil) <> None ->
  128 * 8 < Int.unsigned (align8 (ctor_size no ss)) ->
  exists v m', ctor_body_out (sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object se)
    (Vint tg :: Vint no :: Vint ss :: nil) m E0 v m'.
Proof.
  intros init_run mark_run io_error sem se tg no ss m R CS BIG. unfold ctor_body_out.
  destruct (ctor_sizes tg no ss CS) as (B & A16).
  destruct (ctor_memory_out_exists _ _ _ _ se (ctor_size no ss) m R BIG) as (v & m1 & K).
  pose proof K as (n' & b & mc & E & _ & EV & KB & PD). injection E as <-. subst v.
  destruct KB as [KS|KB].
  { exfalso. destruct KS as (n2 & E2 & x & ma & b' & m2 & m3 & Ex & _ & _ & OK & _).
    injection E2 as <-. injection Ex as <-.
    unfold LeanRuntimeHelpers.small_object_size_ok, LeanRuntimeHelpers.mi_small_size_max in OK.
    apply andb_prop in OK as [_ OK]. apply Z.leb_le in OK. lia. }
  destruct KB as (n2 & b' & ma & m2 & w & m3 & E2 & _ & Eb & GT & A & S1 & S2 & MI & S3).
  injection E2 as <-. injection Eb as <-.
  pose proof (size_of_uint (align8 (ctor_size no ss))) as SZ.
  set (n := ctor_size no ss) in *. set (a := align8 n) in *.
  assert (V: forall ofs chunk, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= Int.unsigned a ->
            (align_chunk chunk | ofs) -> Mem.valid_access ma chunk b ofs Writable).
  { intros ofs chunk L H D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact L | rewrite SZ; exact H | exact D]. }
  assert (VM: forall ofs chunk, 0 <= ofs -> ofs + size_chunk chunk <= 16 ->
            (align_chunk chunk | ofs) -> Mem.valid_access m1 chunk b ofs Writable).
  { intros ofs chunk L H D. clear - L H D V S1 S2 S3 PD BIG. revert PD.
    destruct (Int.ltu n a); intros PD; [|subst m1]; va;
      (apply V; [change (size_chunk Mptr) with 8; lia | lia | exact D]). }
  destruct (st_header_out_exists b m1 tg no) as [m' SH].
  { apply VM; cbn [size_chunk align_chunk]; [lia | lia | apply Z.divide_0_r]. }
  { unfold lean_header_word_offset. apply VM; cbn [size_chunk align_chunk];
      [lia | lia | exists 1; reflexivity]. }
  { intros h1 T1. exists (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w a).
    clear - T1 PD S3 BIG. unfold lean_header_word_offset in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ T1) by (right; right; simpl; lia).
    revert PD. destruct (Int.ltu n a); intros PD; [|subst m1].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ PD) by (right; left; simpl; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ S3). reflexivity.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S3). reflexivity. }
  exists (Vptr b Ptrofs.zero), m'. exists tg, no, ss, b, Ptrofs.zero, m1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact K | exact SH].
Qed.

(** At every argument [ctor_spec] accepts and every memory, the body's relation has an
    outcome. *)
Theorem alloc_ctor_exists: forall init_run mark_run io_error sem se vargs m,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  exists v m', ctor_body_out (sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object se)
    vargs m E0 v m'.
Proof.
  intros init_run mark_run io_error sem se vargs m R CS.
  destruct (ctor_spec_shape vargs CS) as (tg & no & ss & ->).
  destruct (Z_le_gt_dec (Int.unsigned (align8 (ctor_size no ss))) (128 * 8)) as [S|G].
  - apply alloc_ctor_small_exists; assumption.
  - eapply alloc_ctor_big_exists; [exact R | exact CS | lia].
Qed.

(** Every outcome of the field [contract_alloc_ctor] is an outcome of the body's relation:
    the body has an outcome there ([alloc_ctor_exists]), which is the field's
    ([alloc_ctor_out_exact]), and the field has one ([alloc_init_det]). *)
Theorem alloc_ctor_field_out: forall init_run mark_run io_error sem se vargs m t v m',
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m' ->
  ctor_body_out (sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object se) vargs m t v m'.
Proof.
  intros init_run mark_run io_error sem se vargs m t v m' R F.
  assert (CS: LeanRuntimeContracts.ctor_spec vargs <> None)
    by (destruct F as [args sz l m0 m1 b m2 S _ _]; congruence).
  destruct (alloc_ctor_exists _ _ _ _ se vargs m R CS) as (v2 & m2 & K).
  pose proof (alloc_ctor_out_exact se _ _ _ _ _ _ CS K) as F2.
  destruct (alloc_init_det _ _ _ _ _ _ _ _ _ _ F F2) as (-> & -> & ->). exact K.
Qed.

(** At the arguments [ctor_spec] accepts, the body's relation and the field's are equal. *)
Corollary alloc_ctor_field_iff: forall init_run mark_run io_error sem se vargs m t v m',
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  (ctor_body_out (sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object se) vargs m t v m' <->
   LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m').
Proof.
  intros init_run mark_run io_error sem se vargs m t v m' R CS. split.
  - apply alloc_ctor_out_exact. exact CS.
  - eapply alloc_ctor_field_out. exact R.
Qed.

(** A body that meets the body's relation (for [lean_alloc_ctor]: [alloc_ctor_meets] at its
    callees' bodies, [ctor_memory_meets] over [alloc_small_object_meets]) meets the field: for
    every outcome the field grants, final memory included, the call returns it. *)
Corollary alloc_ctor_field_meets: forall init_run mark_run io_error sem se (tge: genv) f,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  body_meets function_entry2 (ctor_body_out (sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object se))
    f tge ->
  body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f tge.
Proof.
  intros init_run mark_run io_error sem se tge f R BM vargs m t v m' k F CC.
  apply BM; [eapply alloc_ctor_field_out; eauto | exact CC].
Qed.

Lemma store_list_valid: forall l m b m' chunk b' ofs p,
  LeanRuntimeContracts.store_list m b l = Some m' ->
  Mem.valid_access m chunk b' ofs p -> Mem.valid_access m' chunk b' ofs p.
Proof.
  induction l as [|[[c o] x] l IH]; cbn [LeanRuntimeContracts.store_list];
    intros m b m' chunk b' ofs p S VA; [congruence|].
  destruct (Mem.store c m b o x) as [m1|] eqn:ST; [|discriminate].
  eapply IH; [exact S | eapply Mem.store_valid_access_1; eauto].
Qed.

(** [lean_io_result_mk_ok(x)] over the field and [ctor_set_out]: at every pointer or boxed
    scalar [x] and every memory, the 16-byte object of [ctor_spec (0, 1, 0)] with [x] stored
    in its field. *)
Theorem mk_ok_exists: forall se x m, ptr_val x ->
  exists v m', mk_ok_out (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se)
    ctor_set_out (x :: nil) m E0 v m'.
Proof.
  intros se x m PV.
  assert (CS: LeanRuntimeContracts.ctor_spec (Vint Int.zero :: Vint Int.one :: Vint Int.zero :: nil)
    = Some (Ptrofs.repr 16, LeanRuntimeContracts.header_stores 16 1 0)) by reflexivity.
  assert (U16: Ptrofs.unsigned (Ptrofs.repr 16) = 16) by reflexivity.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.repr 16))) as [m1 b] eqn:A.
  assert (V: forall ofs chunk, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= 16 ->
            (align_chunk chunk | ofs) -> Mem.valid_access m1 chunk b ofs Writable).
  { intros ofs chunk L H D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact L | rewrite U16; exact H | exact D]. }
  assert (SL: exists m2, LeanRuntimeContracts.store_list m1 b
    (LeanRuntimeContracts.object_stores (Ptrofs.repr 16) (LeanRuntimeContracts.header_stores 16 1 0))
    = Some m2).
  { unfold LeanRuntimeContracts.object_stores, LeanRuntimeContracts.header_stores,
      lean_object_m_rc_offset, lean_header_word_offset.
    cbn [LeanRuntimeContracts.store_list].
    destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.repr 16)))
      as [m2 S1].
    { apply V; [lia | change (size_chunk Mptr) with 8; lia | change (align_chunk Mptr) with 8;
        exists (-1); reflexivity]. }
    rewrite S1.
    destruct (Mem.valid_access_store m2 Mint32 b 0 (Vint Int.one)) as [m3 S2].
    { va. apply V; cbn [size_chunk align_chunk];
        [change (size_chunk Mptr) with 8; lia | lia | apply Z.divide_0_r]. }
    rewrite S2.
    destruct (Mem.valid_access_store m3 Mint32 b 4
      (Vint (LeanRuntimeContracts.header_word 16 1 0))) as [m4 S3].
    { va. apply V; cbn [size_chunk align_chunk];
        [change (size_chunk Mptr) with 8; lia | lia | exists 1; reflexivity]. }
    rewrite S3. eauto. }
  destruct SL as [m2 SL].
  assert (VS: Mem.valid_access m2 Mptr b 8 Writable).
  { eapply store_list_valid; [exact SL|]. apply V; change (size_chunk Mptr) with 8;
      change (align_chunk Mptr) with 8; [lia | lia | apply Z.divide_refl]. }
  destruct (Mem.valid_access_store _ _ _ _ x VS) as [m' S].
  exists (Vptr b Ptrofs.zero), m'. exists x, b, Ptrofs.zero, m2.
  split; [reflexivity|]. split; [exact PV|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  - apply LeanRuntimeContracts.alloc_init_sem_intro with (sz := Ptrofs.repr 16)
      (l := LeanRuntimeContracts.header_stores 16 1 0) (m1 := m1); assumption.
  - exists b, Ptrofs.zero, Int.zero, x. split; [reflexivity|]. split; [exact PV|].
    split; [|split; reflexivity].
    unfold Mem.storev. rewrite Ptrofs.add_zero_l.
    change (Ptrofs.unsigned (LeanRuntimeContracts.field_offset Int.zero)) with 8.
    rewrite zle_true by (change Ptrofs.modulus with 18446744073709551616; cbn [size_chunk];
      change (size_chunk Mptr) with 8; lia).
    exact S.
Qed.

(** ** [lean_alloc_ctor] at ccomp's export *)

(** [fd] is the function at the symbol [id] of [ge]. *)
Definition found (ge: genv) (id: ident) (fd: fundef) : Prop :=
  exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some fd.

(** CompCert's SimplLocals ([transf_program p = OK tp]) keeps each function at its symbol, as
    [transf_fundef] translates it (SimplLocalsproof's [symbols_preserved] and
    [function_ptr_translated]). *)
Lemma found_transf: forall p tp id fd tfd,
  SimplLocals.transf_program p = OK tp -> found (globalenv p) id fd ->
  SimplLocals.transf_fundef fd = OK tfd -> found (globalenv tp) id tfd.
Proof.
  intros p tp id fd tfd T (b & S & F) TF.
  pose proof (SimplLocalsproof.match_transf_program _ _ T) as M.
  destruct (SimplLocalsproof.function_ptr_translated _ _ M _ _ F) as (tf & F' & TF').
  exists b. rewrite (SimplLocalsproof.symbols_preserved _ _ M). split; [exact S|congruence].
Qed.

(** An internal function, at [transf_function]'s output. *)
Corollary found_simpl: forall p tp f f', SimplLocals.transf_program p = OK tp ->
  SimplLocals.transf_function f = OK f' -> forall id,
  found (globalenv p) id (Internal f) -> found (globalenv tp) id (Internal f').
Proof.
  intros p tp f f' T E id F. eapply found_transf; [exact T|exact F|]. cbn. rewrite E. reflexivity.
Qed.

(** An external function, unchanged. *)
Corollary found_simpl_ext: forall p tp ef ts t cc id, SimplLocals.transf_program p = OK tp ->
  found (globalenv p) id (External ef ts t cc) -> found (globalenv tp) id (External ef ts t cc).
Proof. intros p tp ef ts t cc id T F. eapply found_transf; [exact T|exact F|reflexivity]. Qed.

(** SimplLocals keeps the composites. *)
Lemma cenv_simpl: forall p tp, SimplLocals.transf_program p = OK tp ->
  genv_cenv (globalenv tp) = genv_cenv (globalenv p).
Proof.
  intros p tp T. exact (SimplLocalsproof.comp_env_preserved _ _ (SimplLocalsproof.match_transf_program _ _ T)).
Qed.

(** [found ge id fd] at a closed [ge] and [id] (a program of ccomp's export), by computation. *)
Ltac found_src := match goal with |- found ?ge ?id _ =>
  let b := eval vm_compute in (Genv.find_symbol ge id) in
  match b with Some ?b' => exists b'; split; vm_compute; reflexivity end end.

(** Every [x <> y] that the [list_norepet] hypotheses give, as hypotheses. *)
Local Ltac norepet_split :=
  repeat match goal with N: list_norepet (_ :: _) |- _ => inv N end;
  repeat match goal with
  | H: ~ In _ (_ :: _) |- _ => simpl in H
  | H: ~ (_ \/ _) |- _ => apply Decidable.not_or in H; destruct H
  | H: ~ In _ nil |- _ => clear H
  | H: ~ False |- _ => clear H
  end.
Local Ltac neq := match goal with |- _ <> _ => first [assumption | apply not_eq_sym; assumption] end.

(** The field's relation does not depend on the symbol environment. *)
Lemma alloc_init_se: forall spec se1 se2 vargs m t v m',
  LeanRuntimeContracts.alloc_init_sem spec se1 vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem spec se2 vargs m t v m'.
Proof. intros spec se1 se2 vargs m t v m' A. inversion A; subst. econstructor; eassumption. Qed.

(** ** The three true externals of [lean_alloc_ctor]'s body (K10)

    [lean_alloc_ctor]'s body (lean.h) calls three externals that have no Clight body in ccomp's
    export: [lean_alloc_small_object_core], [lean_inc_heartbeat] and [mi_malloc] (inside
    [lean_alloc_small_object]).  [alloc_ctor_externals sem] is the three fields of the helper
    record [LeanRuntimeHelperContracts] that name them, at [sem]; [alloc_ctor_chain_ext] is the
    chain under those three fields, and [alloc_ctor_chain] (the whole record) is its corollary by
    [alloc_ctor_externals_of]. *)
Definition alloc_ctor_externals (sem: String.string -> signature -> extcall_sem) : Prop :=
  LeanRuntimeHelpers.small_core_layout sem /\
  (forall ge m, sem "lean_inc_heartbeat"%string LeanRuntimeContracts.sig_void ge nil m E0 Vundef m) /\
  LeanRuntimeHelpers.mi_malloc_layout sem.

(** The helper record gives the three fields ([contract_alloc_small_object_core],
    [contract_inc_heartbeat], [contract_mi_malloc]), at every semantics. *)
Lemma alloc_ctor_externals_of: forall init_run mark_run io_error sem,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  alloc_ctor_externals sem.
Proof.
  intros init_run mark_run io_error sem R.
  exact (conj (LeanRuntimeHelpers.contract_alloc_small_object_core _ _ _ _ R)
    (conj (LeanRuntimeHelpers.contract_inc_heartbeat _ _ _ _ R)
      (LeanRuntimeHelpers.contract_mi_malloc _ _ _ _ R))).
Qed.

(** [sem] at the three names, [sem0] at every other name. *)
Definition alloc_ctor_patch (sem sem0: String.string -> signature -> extcall_sem) :
    String.string -> signature -> extcall_sem :=
  fun name sg =>
    if orb (String.eqb name "lean_alloc_small_object_core"%string)
         (orb (String.eqb name "lean_inc_heartbeat"%string) (String.eqb name "mi_malloc"%string))
    then sem name sg else sem0 name sg.

(** The record at [alloc_ctor_patch sem sem0], from the three fields at [sem] and the record at
    [sem0]: every field names one external, by evaluation of the names.  Every [sem], [sem0]
    and record parameters. *)
Lemma alloc_ctor_patch_contracts: forall init_run mark_run io_error sem sem0,
  alloc_ctor_externals sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem0 ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error (alloc_ctor_patch sem sem0).
Proof.
  intros init_run mark_run io_error sem sem0 (C & H & M) R0.
  destruct R0; constructor; first [exact C | exact H | exact M | assumption].
Qed.

(** ** K38 at lean.h:517's [mi_malloc] sizes: K48

  [lean_alloc_small_object] (lean.h:509-529, Lean v4.35.0) calls [mi_malloc] at one place,
  lean.h:517 ([void * mem = mi_malloc(sz);]), after [sz = lean_align(sz,
  LEAN_OBJECT_SIZE_DELTA)] (lean.h:512; [sz] is an [unsigned], so the result is a multiple of 8
  below 2^32) and only when [sz <= MI_SMALL_SIZE_MAX] fails (lean.h:513), with [sz]
  zero-extended to [size_t].  [mi_malloc_size_ok n] is that set of [size_t] values: [n] above
  [MI_SMALL_SIZE_MAX] (1024), at most [Int.max_unsigned] and a multiple of
  [LEAN_OBJECT_SIZE_DELTA] (8); [mi_malloc_size_ok_cases]: the set has 1032 and 2^32 - 8, and
  not 1024, 1036 or 2^32.  K38's field [LeanRuntimeHelpers.mi_malloc_layout] asks [mi_malloc] at
  every size from [lean_object_size] (8) on; [mi_malloc_layout_on] is the same field with
  [mi_malloc_size_ok n = true] in place of that size premise, and [alloc_ctor_externals_on]
  (K48) is K38 ([alloc_ctor_externals]) with that field.  Each of K38 and its field implies the
  narrowed one ([mi_malloc_layout_on_of], [alloc_ctor_externals_on_of]).
  - [alloc_ctor_chain_on]: the statement of [alloc_ctor_chain_ext] word for word, with
    [alloc_ctor_externals_on external_functions_sem] in place of [alloc_ctor_externals
    external_functions_sem].  The helper record is taken at [alloc_ctor_patch_on
    external_functions_sem (helper_model nil)] ([alloc_ctor_patch_on_contracts]):
    [external_functions_sem] at the three names, except [mi_malloc] at an argument
    [mi_malloc_size_ok] refuses, where it is [helper_model nil].  The body calls [mi_malloc]
    only at [align8 n] with [128 * 8 < align8 n] ([HelperBodies.alloc_big_out]), which
    [mi_malloc_size_ok] accepts ([mi_args_ok_big]), so the body's outcomes at the two
    semantics are the same ([ctor_body_out_on]).
  - [alloc_ctor_chain_ext] below (the chain under K38) is its corollary by
    [alloc_ctor_externals_on_of].
  K48 holds at a semantics that meets [extcall_properties] at every name and signature:
  AllocModel.v's [alloc_ctor_externals_on_satisfiable]. *)
Section MiMallocSizes.
Local Open Scope Z_scope.

Definition mi_malloc_size_ok (n: int64) : bool :=
  ((LeanRuntimeHelpers.mi_small_size_max <? Int64.unsigned n) && (Int64.unsigned n <=? Int.max_unsigned)
   && (Int64.unsigned n mod lean_object_size_delta =? 0))%Z.

Lemma mi_malloc_size_ok_cases:
  mi_malloc_size_ok (Int64.repr 1032) = true /\ mi_malloc_size_ok (Int64.repr 4294967288) = true /\
  mi_malloc_size_ok (Int64.repr 1024) = false /\ mi_malloc_size_ok (Int64.repr 1036) = false /\
  mi_malloc_size_ok (Int64.repr 4294967296) = false.
Proof. split; [|split; [|split; [|split]]]; vm_compute; reflexivity. Qed.

Lemma mi_malloc_size_ok_size: forall n, mi_malloc_size_ok n = true ->
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n).
Proof.
  intros n OK. unfold mi_malloc_size_ok, LeanRuntimeHelpers.mi_small_size_max in OK.
  apply andb_prop in OK. destruct OK as [OK _]. apply andb_prop in OK. destruct OK as [L U].
  apply Z.ltb_lt in L. apply Z.leb_le in U. change Int.max_unsigned with 4294967295 in U.
  pose proof (Int64.unsigned_range_2 n) as R.
  assert (E: Ptrofs.unsigned (Ptrofs.of_int64 n) = Int64.unsigned n).
  { unfold Ptrofs.of_int64. apply Ptrofs.unsigned_repr.
    assert (B: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity. lia. }
  rewrite E. unfold lean_object_size. lia.
Qed.

Definition mi_malloc_layout_on (sem: string -> signature -> extcall_sem) : Prop :=
  forall ge n m m1 b m2,
    mi_malloc_size_ok n = true ->
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
    exists w m3,
      Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 /\
      sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m E0
        (Vptr b Ptrofs.zero) m3.

Lemma mi_malloc_layout_on_of: forall sem,
  LeanRuntimeHelpers.mi_malloc_layout sem -> mi_malloc_layout_on sem.
Proof. intros sem M ge n m m1 b m2 OK. exact (M ge n m m1 b m2 (mi_malloc_size_ok_size n OK)). Qed.

Definition alloc_ctor_externals_on (sem: string -> signature -> extcall_sem) : Prop :=
  LeanRuntimeHelpers.small_core_layout sem /\
  (forall ge m, sem "lean_inc_heartbeat"%string LeanRuntimeContracts.sig_void ge nil m E0 Vundef m) /\
  mi_malloc_layout_on sem.

Lemma alloc_ctor_externals_on_of: forall sem,
  Bridge.HelperCtor.alloc_ctor_externals sem -> alloc_ctor_externals_on sem.
Proof.
  intros sem [C [H M]]. split; [exact C | split; [exact H | exact (mi_malloc_layout_on_of sem M)]].
Qed.

(** [sem] at [mi_malloc] where [mi_malloc_size_ok] accepts the argument, [sem0] where it
    refuses it; [alloc_ctor_patch sem sem0] at every other name. *)
Definition mi_args_ok (vargs: list val) : bool :=
  match vargs with Vlong n :: nil => mi_malloc_size_ok n | _ => false end.

Definition alloc_ctor_patch_on (sem sem0: string -> signature -> extcall_sem) :
    string -> signature -> extcall_sem :=
  fun name sg =>
    if String.eqb name "mi_malloc"%string
    then (fun ge vargs m t v m' =>
            if mi_args_ok vargs then sem name sg ge vargs m t v m' else sem0 name sg ge vargs m t v m')
    else Bridge.HelperCtor.alloc_ctor_patch sem sem0 name sg.

Lemma patch_on_mi: forall sem sem0 sg ge vargs m t v m',
  alloc_ctor_patch_on sem sem0 "mi_malloc"%string sg ge vargs m t v m' =
  (if mi_args_ok vargs then sem "mi_malloc"%string sg ge vargs m t v m'
   else sem0 "mi_malloc"%string sg ge vargs m t v m').
Proof. reflexivity. Qed.

Lemma patch_on_ok: forall sem sem0 sg ge vargs m t v m', mi_args_ok vargs = true ->
  (alloc_ctor_patch_on sem sem0 "mi_malloc"%string sg ge vargs m t v m' <->
   sem "mi_malloc"%string sg ge vargs m t v m').
Proof.
  intros sem sem0 sg ge vargs m t v m' OK. rewrite patch_on_mi, OK. split; intro X; exact X.
Qed.

Lemma patch_on_refused: forall sem sem0 sg ge vargs m t v m', mi_args_ok vargs = false ->
  (alloc_ctor_patch_on sem sem0 "mi_malloc"%string sg ge vargs m t v m' <->
   sem0 "mi_malloc"%string sg ge vargs m t v m').
Proof.
  intros sem sem0 sg ge vargs m t v m' OK. rewrite patch_on_mi, OK. split; intro X; exact X.
Qed.

Lemma mi_malloc_layout_patch_on: forall sem sem0,
  mi_malloc_layout_on sem -> LeanRuntimeHelpers.mi_malloc_layout sem0 ->
  LeanRuntimeHelpers.mi_malloc_layout (alloc_ctor_patch_on sem sem0).
Proof.
  intros sem sem0 M M0 ge n m m1 b m2 SZ A S1.
  destruct (mi_malloc_size_ok n) eqn:OK.
  - destruct (M ge n m m1 b m2 OK A S1) as (w & m3 & S2 & X).
    exists w, m3. split; [exact S2|].
    exact (proj2 (patch_on_ok sem sem0 LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m E0
      (Vptr b Ptrofs.zero) m3 OK) X).
  - destruct (M0 ge n m m1 b m2 SZ A S1) as (w & m3 & S2 & X).
    exists w, m3. split; [exact S2|].
    exact (proj2 (patch_on_refused sem sem0 LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m E0
      (Vptr b Ptrofs.zero) m3 OK) X).
Qed.

(** The helper record at [alloc_ctor_patch_on sem sem0], from the narrowed three fields at
    [sem] and the record at [sem0], as [alloc_ctor_patch_contracts]. *)
Lemma alloc_ctor_patch_on_contracts: forall init_run mark_run io_error sem sem0,
  alloc_ctor_externals_on sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem0 ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error (alloc_ctor_patch_on sem sem0).
Proof.
  intros init_run mark_run io_error sem sem0 (C & H & M) R0.
  pose proof (mi_malloc_layout_patch_on sem sem0 M (LeanRuntimeHelpers.contract_mi_malloc _ _ _ _ R0)) as M'.
  destruct R0; constructor; first [exact C | exact H | exact M' | assumption].
Qed.

(** The body's one [mi_malloc] size is in the set: [align8 n] above [128 * 8] is a multiple
    of 8 below 2^32 ([align8_div], [Int.unsigned_range_2]). *)
Lemma mi_args_ok_big: forall n, 128 * 8 < Int.unsigned (align8 n) ->
  mi_args_ok (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil) = true.
Proof.
  intros n BIG.
  change (mi_args_ok (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil))
    with (mi_malloc_size_ok (Int64.repr (Int.unsigned (align8 n)))).
  pose proof (Int.unsigned_range_2 (align8 n)) as R. destruct (align8_div n) as [q Q].
  unfold mi_malloc_size_ok, LeanRuntimeHelpers.mi_small_size_max, lean_object_size_delta.
  rewrite Int64.unsigned_repr
    by (change Int64.max_unsigned with 18446744073709551615; change Int.max_unsigned with 4294967295 in R; lia).
  apply andb_true_intro; split; [apply andb_true_intro; split|].
  - apply Z.ltb_lt. lia.
  - apply Z.leb_le. lia.
  - apply Z.eqb_eq. rewrite Q. apply Z.mod_mul. discriminate.
Qed.

(** The body's outcomes at two [mi_malloc] relations that agree at the body's calls. *)
Lemma ctor_body_out_on: forall (mi1 mi2: contract),
  (forall n m m3 b, 128 * 8 < Int.unsigned (align8 n) ->
     mi1 (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil) m E0 (Vptr b Ptrofs.zero) m3 ->
     mi2 (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil) m E0 (Vptr b Ptrofs.zero) m3) ->
  forall vargs m t v m', ctor_body_out mi1 vargs m t v m' -> ctor_body_out mi2 vargs m t v m'.
Proof.
  intros mi1 mi2 IM vargs m t v m' (tg & no & ss & b & ofs & m1 & E & T & V & KM & SH).
  destruct KM as (n & b2 & m2 & E2 & T2 & V2 & K & ST).
  exists tg, no, ss, b, ofs, m1. split; [exact E|]. split; [exact T|]. split; [exact V|].
  split; [|exact SH].
  exists n, b2, m2. split; [exact E2|]. split; [exact T2|]. split; [exact V2|].
  split; [|exact ST].
  destruct K as [K|K]; [left; exact K|right].
  destruct K as (n3 & b3 & m4 & m5 & w & m6 & E3 & T3 & V3 & GT & A & S1 & S2 & MI & S3).
  exists n3, b3, m4, m5, w, m6.
  exact (conj E3 (conj T3 (conj V3 (conj GT (conj A (conj S1 (conj S2 (conj (IM _ _ _ _ GT MI) S3)))))))).
Qed.

(** The chain under K48: [alloc_ctor_chain_ext]'s statement with [alloc_ctor_externals_on
    external_functions_sem] in place of [alloc_ctor_externals external_functions_sem]. *)
Theorem alloc_ctor_chain_on: forall (ge: genv) dbg
    tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o ma mb mt mpanic aa ab apanic
    sz sz1 r e ct1 ct2 align aso st1 st_r st_e av aa' asz at1 at2 at3 amem ao core ast cs hb mim
    oom st_mem st_o' ho htg hot rc other tag setrc so sn,
  alloc_ctor_externals_on external_functions_sem ->
  debug_ok ge dbg ->
  found ge mul (Internal (mul_checked_fn dbg ma mb mt mpanic)) ->
  found ge add (Internal (add_checked_fn dbg aa ab apanic)) ->
  found ge mem (Internal (ctor_memory_fn dbg sz sz1 r e ct1 ct2 obj align aso st1 st_r st_e)) ->
  found ge align (Internal (align_fn dbg av aa')) ->
  found ge aso (Internal (alloc_small_fn dbg asz at1 at2 at3 amem ao obj align core ast
    (alloc_big asz at3 amem ao obj cs hb mim oom st_mem st_o'))) ->
  found ge core (External (EF_external "lean_alloc_small_object_core"%string
    LeanRuntimeHelpers.sig_alloc_small_object_core) (tuint :: nil) (tobj obj) cc_default) ->
  found ge hb (External (EF_external "lean_inc_heartbeat"%string LeanRuntimeContracts.sig_void)
    nil tvoid cc_default) ->
  found ge mim (External (EF_external "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object)
    (tulong :: nil) (tptr tvoid) cc_default) ->
  found ge sth (Internal (st_header_fn dbg ho htg hot obj other tag setrc)) ->
  found ge setrc (Internal (set_rc_fn dbg so sn obj rc)) ->
  obj_layout ge obj rc cs other tag ->
  sizeof ge (Tstruct cobj noattr) = lean_ctor_object_size ->
  list_norepet (tg :: no :: ss :: o :: t4 :: t3 :: t2 :: t1 :: nil) ->
  list_norepet (ma :: mb :: mt :: nil) -> aa <> ab ->
  list_norepet (sz :: sz1 :: r :: e :: ct1 :: ct2 :: nil) -> av <> aa' ->
  list_norepet (asz :: amem :: ao :: at3 :: at2 :: at1 :: nil) ->
  list_norepet (ho :: htg :: hot :: nil) -> list_norepet (rc :: cs :: other :: tag :: nil) ->
  so <> sn ->
  sets_ptr ge st_o o (Etempvar t4 (tobj obj)) ->
  sets_l2i ge st1 sz1 ct1 -> sets_ptr ge st_r r (Etempvar ct2 (tobj obj)) ->
  sets_ptr ge st_e e (Ecast (Ebinop Oadd (Ecast (Etempvar r (tobj obj)) (tptr tschar))
    (Etempvar sz1 tuint) (tptr tschar)) (tptr tulong)) ->
  sets_l2i ge ast asz at1 -> sets_ptr ge st_mem amem (Etempvar at3 (tptr tvoid)) ->
  sets_ptr ge st_o' ao (Ecast (Etempvar amem (tptr tvoid)) (tobj obj)) ->
  forall se, body_meets function_entry2 (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se)
    (alloc_ctor_fn dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge.
Proof.
  intros until sn. intros R3 DBG (bm & Sm & Pm) (bd & Sd & Pd) (bc & Sc & Pc) (ba & Sa & Pa)
    (bs & Ss & Ps) (bk & Sk & Pk) (bh & Sh & Ph) (bi & Si & Pi) (bt & St & Pt) (br & Sr & Pr)
    L SZ N0 N1 N2 N3 N4 N5 N6 N7 N8 S0 S1 S2 S3 S4 S5 S6.
  pose proof (alloc_ctor_patch_on_contracts _ _ _ _ _ R3
    (LeanRuntimeHelpers.helper_model_contracts nil (fun _ _ => False))) as R.
  enough (BM: body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec ge)
    (alloc_ctor_fn dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge).
  { intros se vargs m t v m' k A. apply BM. eapply alloc_init_se. exact A. }
  eapply alloc_ctor_field_meets; [exact R|].
  assert (MONO: forall n m0 m3 b, 128 * 8 < Int.unsigned (align8 n) ->
    alloc_ctor_patch_on external_functions_sem (LeanRuntimeHelpers.helper_model nil) "mi_malloc"%string
      LeanRuntimeHelpers.sig_alloc_object ge (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil) m0 E0
      (Vptr b Ptrofs.zero) m3 ->
    external_functions_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge
      (Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil) m0 E0 (Vptr b Ptrofs.zero) m3).
  { intros n m0 m3 b BIG MI.
    exact (proj1 (patch_on_ok external_functions_sem (LeanRuntimeHelpers.helper_model nil)
      LeanRuntimeHelpers.sig_alloc_object ge _ m0 E0 (Vptr b Ptrofs.zero) m3 (mi_args_ok_big n BIG)) MI). }
  enough (BE: body_meets function_entry2
    (ctor_body_out (external_functions_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge))
    (alloc_ctor_fn dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge).
  { intros vargs m t v m' k K CC.
    exact (BE vargs m t v m' k
      (ctor_body_out_on
        (alloc_ctor_patch_on external_functions_sem (LeanRuntimeHelpers.helper_model nil) "mi_malloc"%string
          LeanRuntimeHelpers.sig_alloc_object ge)
        (external_functions_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge)
        MONO vargs m t v m' K) CC). }
  unfold ctor_body_out.
  eapply alloc_ctor_meets; try eassumption; try reflexivity; clear N0; norepet_split.
  - apply mul_checked_meets; [exact DBG|neq..].
  - apply add_checked_meets; assumption.
  - eapply ctor_memory_meets; try eassumption; try reflexivity; try neq.
    + apply align_meets; assumption.
    + eapply alloc_small_object_meets with (rc := rc) (other := other) (tag := tag); try eassumption; try reflexivity; try neq.
      * apply align_meets; assumption.
      * intros vs m0 tr v0 m1 C. exact (core_field_allows _ _ _ _ R ge vs m0 tr v0 m1 C).
      * intros m0. exact (proj1 (proj2 R3) ge m0).
      * intros vs m0 tr v0 m1 C. exact C.
  - eapply st_header_meets with (rc := rc) (cs := cs); try eassumption; try reflexivity; try neq.
    eapply set_rc_meets; eassumption.
Qed.

End MiMallocSizes.

(** [lean_alloc_ctor]'s body [alloc_ctor_fn dbg ..] meets the field [alloc_init_sem ctor_spec se]
    at every [se], in every [ge] where its callees are [found] at their symbols with
    HelperBodies.v's and HelperAlloc.v's bodies at [dbg]: [lean_usize_mul_checked],
    [lean_usize_add_checked], [lean_alloc_ctor_memory] over [lean_align] and
    [lean_alloc_small_object] (over the externals [lean_alloc_small_object_core],
    [lean_inc_heartbeat] and [mi_malloc] at the helper record's names and signatures), and
    [lean_set_st_header] over [lean_internal_set_rc]; with one [lean_object] layout, the size of
    [lean_ctor_object], the assignments [sets_ptr] and [sets_l2i] the body theorems take, and
    the temporaries of each body distinct.  Premise: the three fields [alloc_ctor_externals] at
    [external_functions_sem], the semantics of an [EF_external] call.  Proof: [alloc_ctor_chain_on]
    (which composes [alloc_ctor_field_meets] over [alloc_ctor_meets], [mul_checked_meets],
    [add_checked_meets], [ctor_memory_meets], [align_meets], [alloc_small_object_meets],
    [st_header_meets] and [set_rc_meets]) at [alloc_ctor_externals_on_of]. *)
Theorem alloc_ctor_chain_ext: forall (ge: genv) dbg
    tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o ma mb mt mpanic aa ab apanic
    sz sz1 r e ct1 ct2 align aso st1 st_r st_e av aa' asz at1 at2 at3 amem ao core ast cs hb mim
    oom st_mem st_o' ho htg hot rc other tag setrc so sn,
  alloc_ctor_externals external_functions_sem ->
  debug_ok ge dbg ->
  found ge mul (Internal (mul_checked_fn dbg ma mb mt mpanic)) ->
  found ge add (Internal (add_checked_fn dbg aa ab apanic)) ->
  found ge mem (Internal (ctor_memory_fn dbg sz sz1 r e ct1 ct2 obj align aso st1 st_r st_e)) ->
  found ge align (Internal (align_fn dbg av aa')) ->
  found ge aso (Internal (alloc_small_fn dbg asz at1 at2 at3 amem ao obj align core ast
    (alloc_big asz at3 amem ao obj cs hb mim oom st_mem st_o'))) ->
  found ge core (External (EF_external "lean_alloc_small_object_core"
    LeanRuntimeHelpers.sig_alloc_small_object_core) (tuint :: nil) (tobj obj) cc_default) ->
  found ge hb (External (EF_external "lean_inc_heartbeat" LeanRuntimeContracts.sig_void)
    nil tvoid cc_default) ->
  found ge mim (External (EF_external "mi_malloc" LeanRuntimeHelpers.sig_alloc_object)
    (tulong :: nil) (tptr tvoid) cc_default) ->
  found ge sth (Internal (st_header_fn dbg ho htg hot obj other tag setrc)) ->
  found ge setrc (Internal (set_rc_fn dbg so sn obj rc)) ->
  obj_layout ge obj rc cs other tag ->
  sizeof ge (Tstruct cobj noattr) = lean_ctor_object_size ->
  list_norepet (tg :: no :: ss :: o :: t4 :: t3 :: t2 :: t1 :: nil) ->
  list_norepet (ma :: mb :: mt :: nil) -> aa <> ab ->
  list_norepet (sz :: sz1 :: r :: e :: ct1 :: ct2 :: nil) -> av <> aa' ->
  list_norepet (asz :: amem :: ao :: at3 :: at2 :: at1 :: nil) ->
  list_norepet (ho :: htg :: hot :: nil) -> list_norepet (rc :: cs :: other :: tag :: nil) ->
  so <> sn ->
  sets_ptr ge st_o o (Etempvar t4 (tobj obj)) ->
  sets_l2i ge st1 sz1 ct1 -> sets_ptr ge st_r r (Etempvar ct2 (tobj obj)) ->
  sets_ptr ge st_e e (Ecast (Ebinop Oadd (Ecast (Etempvar r (tobj obj)) (tptr tschar))
    (Etempvar sz1 tuint) (tptr tschar)) (tptr tulong)) ->
  sets_l2i ge ast asz at1 -> sets_ptr ge st_mem amem (Etempvar at3 (tptr tvoid)) ->
  sets_ptr ge st_o' ao (Ecast (Etempvar amem (tptr tvoid)) (tobj obj)) ->
  forall se, body_meets function_entry2 (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se)
    (alloc_ctor_fn dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge.
Proof.
  intros until sn. intros R3.
  exact (alloc_ctor_chain_on ge dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o ma mb mt mpanic aa ab apanic
    sz sz1 r e ct1 ct2 align aso st1 st_r st_e av aa' asz at1 at2 at3 amem ao core ast cs hb mim
    oom st_mem st_o' ho htg hot rc other tag setrc so sn
    (alloc_ctor_externals_on_of _ R3)).
Qed.

(** [alloc_ctor_chain_ext] under the helper record at [external_functions_sem], the semantics
    of an [EF_external] call: the record gives the three fields ([alloc_ctor_externals_of]). *)
Theorem alloc_ctor_chain: forall init_run mark_run io_error (ge: genv) dbg
    tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o ma mb mt mpanic aa ab apanic
    sz sz1 r e ct1 ct2 align aso st1 st_r st_e av aa' asz at1 at2 at3 amem ao core ast cs hb mim
    oom st_mem st_o' ho htg hot rc other tag setrc so sn,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  debug_ok ge dbg ->
  found ge mul (Internal (mul_checked_fn dbg ma mb mt mpanic)) ->
  found ge add (Internal (add_checked_fn dbg aa ab apanic)) ->
  found ge mem (Internal (ctor_memory_fn dbg sz sz1 r e ct1 ct2 obj align aso st1 st_r st_e)) ->
  found ge align (Internal (align_fn dbg av aa')) ->
  found ge aso (Internal (alloc_small_fn dbg asz at1 at2 at3 amem ao obj align core ast
    (alloc_big asz at3 amem ao obj cs hb mim oom st_mem st_o'))) ->
  found ge core (External (EF_external "lean_alloc_small_object_core"
    LeanRuntimeHelpers.sig_alloc_small_object_core) (tuint :: nil) (tobj obj) cc_default) ->
  found ge hb (External (EF_external "lean_inc_heartbeat" LeanRuntimeContracts.sig_void)
    nil tvoid cc_default) ->
  found ge mim (External (EF_external "mi_malloc" LeanRuntimeHelpers.sig_alloc_object)
    (tulong :: nil) (tptr tvoid) cc_default) ->
  found ge sth (Internal (st_header_fn dbg ho htg hot obj other tag setrc)) ->
  found ge setrc (Internal (set_rc_fn dbg so sn obj rc)) ->
  obj_layout ge obj rc cs other tag ->
  sizeof ge (Tstruct cobj noattr) = lean_ctor_object_size ->
  list_norepet (tg :: no :: ss :: o :: t4 :: t3 :: t2 :: t1 :: nil) ->
  list_norepet (ma :: mb :: mt :: nil) -> aa <> ab ->
  list_norepet (sz :: sz1 :: r :: e :: ct1 :: ct2 :: nil) -> av <> aa' ->
  list_norepet (asz :: amem :: ao :: at3 :: at2 :: at1 :: nil) ->
  list_norepet (ho :: htg :: hot :: nil) -> list_norepet (rc :: cs :: other :: tag :: nil) ->
  so <> sn ->
  sets_ptr ge st_o o (Etempvar t4 (tobj obj)) ->
  sets_l2i ge st1 sz1 ct1 -> sets_ptr ge st_r r (Etempvar ct2 (tobj obj)) ->
  sets_ptr ge st_e e (Ecast (Ebinop Oadd (Ecast (Etempvar r (tobj obj)) (tptr tschar))
    (Etempvar sz1 tuint) (tptr tschar)) (tptr tulong)) ->
  sets_l2i ge ast asz at1 -> sets_ptr ge st_mem amem (Etempvar at3 (tptr tvoid)) ->
  sets_ptr ge st_o' ao (Ecast (Etempvar amem (tptr tvoid)) (tobj obj)) ->
  forall se, body_meets function_entry2 (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se)
    (alloc_ctor_fn dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge.
Proof.
  intros until sn. intros R.
  exact (alloc_ctor_chain_ext ge dbg tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o ma mb mt mpanic aa ab apanic
    sz sz1 r e ct1 ct2 align aso st1 st_r st_e av aa' asz at1 at2 at3 amem ao core ast cs hb mim
    oom st_mem st_o' ho htg hot rc other tag setrc so sn
    (alloc_ctor_externals_of _ _ _ _ R)).
Qed.

(** ** [ext_meets] at the arguments the field admits

    [InternalizeOn.ext_meets_on] (audit/compcert/InternalizeOn.v) is [ext_meets] at the
    arguments a predicate admits. *)

(** At every argument [ctor_spec] accepts and every memory, the field [contract_alloc_ctor]
    has an outcome, with the empty trace.  The relation [alloc_init_sem ctor_spec] does not
    mention the external functions' semantics, so the model of
    [LeanRuntimeHelpers.helper_contracts_satisfiable] gives [alloc_ctor_exists]'s premise,
    and [alloc_ctor_out_exact] takes the body's outcome to the field's. *)
Lemma alloc_init_ctor_exists: forall se vargs m,
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  exists v m', LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m E0 v m'.
Proof.
  intros se vargs m CS.
  destruct (LeanRuntimeHelpers.helper_contracts_satisfiable nil eq_refl eq_refl)
    as (sem & _ & _ & _ & R).
  destruct (alloc_ctor_exists _ _ _ _ se vargs m (R (fun _ _ => False)) CS) as (v & m' & K).
  exists v, m'. exact (alloc_ctor_out_exact se _ _ _ _ _ _ CS K).
Qed.

(** [ext_meets] of the field at [lean_alloc_ctor], at the arguments [ctor_spec] accepts
    (every tag, field count and scalar size within lean.h's bounds; the Lean rule's bounds
    [tagFit], [objectFieldsFit] and [scalarBytesFit] lie inside them): in every [ge], every
    outcome of the external call [EF_external "lean_alloc_ctor" sig_alloc_ctor] there is the
    field's.  The field grants its outcome ([contract_alloc_ctor] at
    [alloc_init_ctor_exists]), and [ec_determ] of [external_functions_sem] at
    [lean_alloc_ctor] makes it the only one.  Premises: the runtime record at
    [external_functions_sem] and [extcall_properties] there (CompCert's
    [external_functions_properties] at this name, as a premise).  Outside [ctor_spec]'s
    bounds the field has no outcome, so [ext_meets] itself does not hold there;
    InternalizeOn.v's [internalize_on] takes this form ([ion_body]) at the price of
    [calls_admitted]. *)
Theorem alloc_ctor_ext_meets_on: forall (ge: genv),
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  extcall_properties (external_functions_sem "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor)
    LeanRuntimeContracts.sig_alloc_ctor ->
  InternalizeOn.ext_meets_on (fun vargs => LeanRuntimeContracts.ctor_spec vargs <> None)
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec ge)
    (EF_external "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor) ge.
Proof.
  intros ge Rc EP vargs m t v m' CS X. cbn [external_call] in X.
  destruct (alloc_init_ctor_exists ge vargs m CS) as (v2 & m2 & F).
  assert (C: external_functions_sem "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor ge
               vargs m E0 v2 m2).
  { destruct F as [args sz l m0 m1 b m3 S A L].
    exact (LeanRuntimeContracts.contract_alloc_ctor _ Rc ge _ _ _ _ _ _ _ S A L). }
  destruct (ec_determ EP _ _ _ _ _ _ _ _ _ C X) as (MT & D).
  inversion MT; subst. destruct (D eq_refl) as (-> & ->). exact F.
Qed.
