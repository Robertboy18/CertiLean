(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit lemmas for Clight memory accesses at LP64: [Mem.loadv]
  and [Mem.storev] at unsigned pointer offsets, the casts of the generated
  prefix, automatic arrays and their subscripts, and the readback of by-value
  and pointer assignments. LocalAllocationSemantics.v and
  BoxedArgumentSemantics.v build on these lemmas.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

Require Import Coqlib.
From Coq Require Import Psatz.
Require Import Maps.
Require Import Integers.
Require Import AST.
Require Import Values.
Require Import Memory.
Require Import Ctypes.
Require Import Cop.
Require Import Clight.
Require Import SimplLocalsproof.

Open Scope Z_scope.

(**
  CompCert 3.18's [Mem.loadv] and [Mem.storev] check that the accessed bytes
  end at or below [Ptrofs.modulus]. On x86_64 every chunk's alignment equals
  its size, which divides [Ptrofs.modulus], so every valid access at an
  unsigned pointer offset already satisfies that check.
*)
Lemma lean_valid_access_below_modulus:
  forall (chunk: memory_chunk) (m: mem) (b: block) (ofs: ptrofs)
         (p: permission),
  Mem.valid_access m chunk b (Ptrofs.unsigned ofs) p ->
  Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus.
Proof.
  intros chunk m b ofs p [_ [k Hk]].
  pose proof (Ptrofs.unsigned_range ofs) as Hrange.
  assert (Hmodulus: Ptrofs.modulus = 18446744073709551616)
    by (vm_compute; reflexivity).
  rewrite Hmodulus in *.
  destruct chunk;
    cbv [align_chunk size_chunk Archi.align_int64 Archi.align_float64]
      in Hk |- *;
    try rewrite Z.max_id in Hk;
    lia.
Qed.

(** A successful [Mem.load] at an unsigned pointer offset is a successful [Mem.loadv]. *)
Lemma lean_loadv_of_load:
  forall (chunk: memory_chunk) (m: mem) (b: block) (ofs: ptrofs) (v: val),
  Mem.load chunk m b (Ptrofs.unsigned ofs) = Some v ->
  Mem.loadv chunk m (Vptr b ofs) = Some v.
Proof.
  intros chunk m b ofs v Hload.
  simpl.
  rewrite zle_true.
  - exact Hload.
  - eapply lean_valid_access_below_modulus.
    eapply Mem.load_valid_access.
    exact Hload.
Qed.

(** A successful [Mem.store] at an unsigned pointer offset is a successful [Mem.storev]. *)
Lemma lean_storev_of_store:
  forall (chunk: memory_chunk) (m: mem) (b: block) (ofs: ptrofs)
         (v: val) (m': mem),
  Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m' ->
  Mem.storev chunk m (Vptr b ofs) v = Some m'.
Proof.
  intros chunk m b ofs v m' Hstore.
  simpl.
  rewrite zle_true.
  - exact Hstore.
  - eapply lean_valid_access_below_modulus.
    eapply Mem.store_valid_access_3.
    exact Hstore.
Qed.

(**
  Exact [Cop.sem_add] reduction for the signed-[int] natural literals emitted
  by Lean while the index fits below [2^31].
*)
Lemma lean_boxed_argument_pointer_add_int:
  forall (cenv: composite_env) (ty: type)
         (b: block) (ofs: ptrofs) (index: Z) (m: mem),
  0 <= index < 2 ^ 31 ->
  sem_add cenv
    (Vptr b ofs) (Tpointer ty noattr)
    (Vint (Int.repr index)) (Tint I32 Signed noattr)
    m =
  Some
    (Vptr b
      (Ptrofs.add ofs
        (Ptrofs.repr (sizeof cenv ty * index)))).
Proof.
  intros cenv ty b ofs index m Hindex.
  unfold sem_add, classify_add, sem_add_ptr_int.
  simpl.
  unfold ptrofs_of_int, Ptrofs.of_ints.
  rewrite Int.signed_repr by
    (change (-2147483648 <= index <= 2147483647); lia).
  repeat f_equal.
  unfold Ptrofs.mul.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; auto with ints.
Qed.

(**
  Exact [Cop.sem_add] reduction for the signed-[long] natural literals emitted
  by Lean on LP64 after the signed-[int] range is exhausted.
*)
Lemma lean_boxed_argument_pointer_add_long:
  forall (cenv: composite_env) (ty: type)
         (b: block) (ofs: ptrofs) (index: Z) (m: mem),
  0 <= index < 2 ^ 63 ->
  sem_add cenv
    (Vptr b ofs) (Tpointer ty noattr)
    (Vlong (Int64.repr index)) (Tlong Signed noattr)
    m =
  Some
    (Vptr b
      (Ptrofs.add ofs
        (Ptrofs.repr (sizeof cenv ty * index)))).
Proof.
  intros cenv ty b ofs index m Hindex.
  unfold sem_add, classify_add, sem_add_ptr_long.
  simpl.
  unfold Ptrofs.of_int64.
  rewrite Int64.unsigned_repr by
    (change (0 <= index <= 18446744073709551615); lia).
  repeat f_equal.
  unfold Ptrofs.mul.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; auto with ints.
Qed.

(**
  Every signed-[int] value can be converted to the generated [uint8_t]
  argument type.
*)
Lemma lean_signed_int_to_uint8_cast_exists:
  forall (bits: int) (m: mem),
  exists converted,
    sem_cast
      (Vint bits)
      (Tint I32 Signed noattr)
      (Tint I8 Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every signed-[long] value can be converted to the generated [uint8_t]
  argument type.
*)
Lemma lean_signed_long_to_uint8_cast_exists:
  forall (bits: int64) (m: mem),
  exists converted,
    sem_cast
      (Vlong bits)
      (Tlong Signed noattr)
      (Tint I8 Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every signed-[int] value can be converted to the generated [uint32_t]
  argument type.
*)
Lemma lean_signed_int_to_uint32_cast_exists:
  forall (bits: int) (m: mem),
  exists converted,
    sem_cast
      (Vint bits)
      (Tint I32 Signed noattr)
      (Tint I32 Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every signed-[long] value can be converted to the generated [uint32_t]
  argument type.
*)
Lemma lean_signed_long_to_uint32_cast_exists:
  forall (bits: int64) (m: mem),
  exists converted,
    sem_cast
      (Vlong bits)
      (Tlong Signed noattr)
      (Tint I32 Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every signed-[int] value can be converted to the generated LP64
  [uint64_t] argument type.
*)
Lemma lean_signed_int_to_uint64_cast_exists:
  forall (bits: int) (m: mem),
  exists converted,
    sem_cast
      (Vint bits)
      (Tint I32 Signed noattr)
      (Tlong Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every signed-[long] value can be converted to the generated LP64
  [uint64_t] argument type.
*)
Lemma lean_signed_long_to_uint64_cast_exists:
  forall (bits: int64) (m: mem),
  exists converted,
    sem_cast
      (Vlong bits)
      (Tlong Signed noattr)
      (Tlong Unsigned noattr)
      m =
    Some converted.
Proof.
  intros.
  eexists.
  reflexivity.
Qed.

(**
  Every successful cast produces a value canonical for the target type.
*)
Lemma lean_cast_idempotent:
  forall (value converted: val) (source_type target_type: type) (m: mem),
  sem_cast value source_type target_type m = Some converted ->
  sem_cast converted target_type target_type m = Some converted.
Proof.
  intros.
  eapply cast_idempotent; eauto.
Qed.

(**
  The exact scaled offset used by Lean's
  [ClightSemantics.automaticArrayElementOffset] in the CompCert model.
*)
Definition lean_automatic_array_element_offset
    (cenv: composite_env) (ty: type) (index: Z) : ptrofs :=
  Ptrofs.add Ptrofs.zero
    (Ptrofs.repr (sizeof cenv ty * index)).

(**
  A Clight array lvalue is read by reference, producing its exact base
  pointer without reading an element from memory.
*)
Lemma lean_automatic_array_rvalue:
  forall (ty: type) (length: Z) (attribute: attr)
         (m: mem) (b: block) (ofs: ptrofs),
  deref_loc (Tarray ty length attribute) m b ofs Full (Vptr b ofs).
Proof.
  intros.
  apply deref_loc_reference.
  reflexivity.
Qed.

(**
  Exact [Cop.sem_add] reduction for the array-typed left operand emitted by
  [lowerArrayInitializers].  [typeconv] performs the C array-to-pointer
  conversion before the signed-[int] addition is classified.
*)
Lemma lean_automatic_array_add_int:
  forall (cenv: composite_env) (ty: type)
         (length: Z) (attribute: attr)
         (b: block) (index: Z) (m: mem),
  0 <= index < 2 ^ 31 ->
  sem_add cenv
    (Vptr b Ptrofs.zero) (Tarray ty length attribute)
    (Vint (Int.repr index)) (Tint I32 Signed noattr)
    m =
  Some
    (Vptr b
      (lean_automatic_array_element_offset cenv ty index)).
Proof.
  intros cenv ty length attribute b index m Hindex.
  unfold lean_automatic_array_element_offset.
  unfold sem_add, classify_add, sem_add_ptr_int.
  simpl.
  unfold ptrofs_of_int, Ptrofs.of_ints.
  rewrite Int.signed_repr by
    (change (-2147483648 <= index <= 2147483647); lia).
  repeat f_equal.
  unfold Ptrofs.mul.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; auto with ints.
Qed.

(**
  One theorem-shaped package matching the Lean
  [ClightSemantics.AutomaticArraySubscriptLaws] boundary.
*)
Record lean_automatic_array_subscript_laws : Prop := {
  automatic_array_rvalue:
    forall (ty: type) (length: Z) (attribute: attr)
           (m: mem) (b: block),
    deref_loc (Tarray ty length attribute)
      m b Ptrofs.zero Full (Vptr b Ptrofs.zero);

  automatic_array_signed_int_addition:
    forall (cenv: composite_env) (ty: type)
           (length: Z) (attribute: attr)
           (b: block) (index: Z) (m: mem),
    0 <= index < 2 ^ 31 ->
    sem_add cenv
      (Vptr b Ptrofs.zero) (Tarray ty length attribute)
      (Vint (Int.repr index)) (Tint I32 Signed noattr)
      m =
    Some
      (Vptr b
        (lean_automatic_array_element_offset cenv ty index))
}.

Theorem lean_automatic_array_subscript_laws_checked:
  lean_automatic_array_subscript_laws.
Proof.
  constructor.
  - intros.
    apply lean_automatic_array_rvalue.
  - intros.
    eapply lean_automatic_array_add_int; eauto.
Qed.

Print Assumptions lean_automatic_array_subscript_laws_checked.

(** Pointer values are canonical values of their exact pointer type. *)
Lemma lean_pointer_val_casted:
  forall (value_block: block) (value_offset: ptrofs)
         (pointee: type) (attribute: attr),
  val_casted
    (Vptr value_block value_offset)
    (Tpointer pointee attribute).
Proof.
  intros.
  constructor.
Qed.

(** Same-type casting therefore leaves a pointer value unchanged. *)
Lemma lean_pointer_same_type_cast:
  forall (value_block: block) (value_offset: ptrofs)
         (pointee: type) (attribute: attr) (m: mem),
  sem_cast
    (Vptr value_block value_offset)
    (Tpointer pointee attribute)
    (Tpointer pointee attribute)
    m =
  Some (Vptr value_block value_offset).
Proof.
  intros.
  apply cast_val_casted.
  apply lean_pointer_val_casted.
Qed.

(**
  Every value produced by a successful CompCert cast is canonical at the
  target type, so every later same-type cast returns that value unchanged.
*)
Lemma lean_cast_result_same_type:
  forall (value converted: val) (source_ty target_ty: type) (m: mem),
  sem_cast value source_ty target_ty m = Some converted ->
  forall canonical_memory,
  sem_cast converted target_ty target_ty canonical_memory =
    Some converted.
Proof.
  intros value converted source_ty target_ty m Hcast canonical_memory.
  apply cast_val_casted.
  eapply cast_val_is_casted; eauto.
Qed.

(**
  Storing a canonical value at any [By_value] type makes that exact value
  immediately readable from the assigned scalar location.
*)
Lemma lean_by_value_assignment_readback:
  forall (cenv: composite_env) (ty: type) (chunk: memory_chunk)
         (m m': mem) (destination: block) (offset: ptrofs) (value: val),
  access_mode ty = By_value chunk ->
  val_casted value ty ->
  assign_loc cenv ty m destination offset Full value m' ->
  deref_loc ty m' destination offset Full value.
Proof.
  intros cenv ty chunk m m' destination offset value
    Haccess Hcast Hassign.
  inv Hassign; try congruence.
  econstructor; eauto.
  apply Mem.storev_store in H0.
  apply lean_loadv_of_load.
  exploit Mem.load_store_same; eauto.
  erewrite val_casted_load_result; eauto.
Qed.

(**
  One theorem-shaped package matching the shared Lean
  [ClightSemantics.ByValueAssignmentLaws] boundary.
*)
Record lean_by_value_assignment_laws (ge: genv) : Prop := {
  by_value_casted_after_cast:
    forall (value converted: val) (source_ty target_ty: type) (m: mem),
    sem_cast value source_ty target_ty m = Some converted ->
    forall canonical_memory,
    sem_cast converted target_ty target_ty canonical_memory =
      Some converted;

  by_value_assignment_readback:
    forall (ty: type) (chunk: memory_chunk) (value: val),
    access_mode ty = By_value chunk ->
    (forall canonical_memory,
      sem_cast value ty ty canonical_memory = Some value) ->
    forall (m m': mem) (destination: block) (offset: ptrofs),
    assign_loc (genv_cenv ge) ty m destination
      offset Full value m' ->
    deref_loc ty m' destination offset Full value
}.

Theorem lean_by_value_assignment_laws_checked:
  forall ge, lean_by_value_assignment_laws ge.
Proof.
  intro ge.
  constructor.
  - intros value converted source_ty target_ty m Hcast canonical_memory.
    exact
      (lean_cast_result_same_type value converted source_ty target_ty
        m Hcast canonical_memory).
  - intros ty chunk value Haccess Hcast m m' destination offset Hassign.
    eapply lean_by_value_assignment_readback.
    + exact Haccess.
    + eapply cast_val_is_casted.
      exact (Hcast m).
    + exact Hassign.
Qed.

Print Assumptions lean_by_value_assignment_laws_checked.

(**
  A canonical pointer-typed value stored into a scalar local is immediately
  readable from that exact local.
*)
Lemma lean_pointer_assignment_readback:
  forall (cenv: composite_env) (pointee: type) (attribute: attr)
         (m m': mem) (destination: block) (value: val),
  val_casted value (Tpointer pointee attribute) ->
  assign_loc cenv (Tpointer pointee attribute) m destination
    Ptrofs.zero Full value m' ->
  deref_loc (Tpointer pointee attribute) m' destination
    Ptrofs.zero Full value.
Proof.
  intros cenv pointee attribute m m' destination value Hcast Hassign.
  inv Hassign; try discriminate.
  econstructor; eauto.
  apply Mem.storev_store in H0.
  rewrite Ptrofs.unsigned_zero in H0.
  apply lean_loadv_of_load.
  rewrite Ptrofs.unsigned_zero.
  exploit Mem.load_store_same; eauto.
  erewrite val_casted_load_result; eauto.
Qed.

(**
  A pointer-typed scalar assignment preserves a pointer-typed read in a
  different memory block.
*)
Lemma lean_pointer_assignment_preserves_other_pointer:
  forall (cenv: composite_env)
         (assigned_pointee read_pointee: type)
         (assigned_attr read_attr: attr)
         (m m': mem)
         (assigned_block read_block: block)
         (assigned_offset read_offset: ptrofs)
         (assigned_value read_value: val),
  assigned_block <> read_block ->
  assign_loc cenv (Tpointer assigned_pointee assigned_attr)
    m assigned_block assigned_offset Full assigned_value m' ->
  deref_loc (Tpointer read_pointee read_attr)
    m read_block read_offset Full read_value ->
  deref_loc (Tpointer read_pointee read_attr)
    m' read_block read_offset Full read_value.
Proof.
  intros cenv assigned_pointee read_pointee assigned_attr read_attr
    m m' assigned_block read_block assigned_offset read_offset
    assigned_value read_value Hblocks Hassign Hread.
  inv Hassign; try discriminate.
  inv Hread; try discriminate.
  econstructor; eauto.
  match goal with
  | Hstore: Mem.storev _ _ _ _ = Some _,
    Hload: Mem.loadv _ _ _ = Some _ |- _ =>
      apply Mem.storev_store in Hstore;
      apply Mem.loadv_load in Hload;
      apply lean_loadv_of_load;
      rewrite <- Hload;
      eapply Mem.load_store_other; eauto
  end.
Qed.

(**
  A scalar memory store to one block preserves every Clight dereference in a
  distinct block, including ordinary values and bitfields.
*)
Lemma lean_deref_loc_preserved_by_storev_other:
  forall (ty: type) (m m': mem)
         (assigned_block read_block: block)
         (assigned_offset read_offset: ptrofs)
         (assigned_chunk: memory_chunk)
         (assigned_value read_value: val)
         (read_bitfield: bitfield),
  assigned_block <> read_block ->
  Mem.storev assigned_chunk m
    (Vptr assigned_block assigned_offset) assigned_value = Some m' ->
  deref_loc ty m read_block read_offset read_bitfield read_value ->
  deref_loc ty m' read_block read_offset read_bitfield read_value.
Proof.
  intros ty m m' assigned_block read_block assigned_offset read_offset
    assigned_chunk assigned_value read_value read_bitfield
    Hblocks Hstore Hread.
  inv Hread.
  - econstructor; eauto.
    apply Mem.storev_store in Hstore.
    apply Mem.loadv_load in H0.
    apply lean_loadv_of_load.
    rewrite <- H0.
    eapply Mem.load_store_other; eauto.
  - eapply deref_loc_reference; eauto.
  - eapply deref_loc_copy; eauto.
  - inv H.
    econstructor; eauto.
    econstructor; eauto.
    apply Mem.storev_store in Hstore.
    match goal with
    | Hload: Mem.loadv _ m (Vptr read_block read_offset) = Some _ |- _ =>
        apply Mem.loadv_load in Hload;
        apply lean_loadv_of_load;
        rewrite <- Hload;
        eapply Mem.load_store_other; eauto
    end.
Qed.

(**
  A block-copy store to one block likewise preserves every Clight
  dereference in a distinct block.
*)
Lemma lean_deref_loc_preserved_by_storebytes_other:
  forall (ty: type) (m m': mem)
         (assigned_block read_block: block)
         (assigned_offset: Z) (read_offset: ptrofs)
         (bytes: list memval)
         (read_value: val) (read_bitfield: bitfield),
  assigned_block <> read_block ->
  Mem.storebytes m assigned_block assigned_offset bytes = Some m' ->
  deref_loc ty m read_block read_offset read_bitfield read_value ->
  deref_loc ty m' read_block read_offset read_bitfield read_value.
Proof.
  intros ty m m' assigned_block read_block assigned_offset read_offset
    bytes read_value read_bitfield Hblocks Hstore Hread.
  inv Hread.
  - econstructor; eauto.
    apply Mem.loadv_load in H0.
    apply lean_loadv_of_load.
    rewrite <- H0.
    eapply Mem.load_storebytes_other; eauto.
  - eapply deref_loc_reference; eauto.
  - eapply deref_loc_copy; eauto.
  - inv H.
    econstructor; eauto.
    econstructor; eauto.
    match goal with
    | Hload: Mem.loadv _ m (Vptr read_block read_offset) = Some _ |- _ =>
        apply Mem.loadv_load in Hload;
        apply lean_loadv_of_load;
        rewrite <- Hload;
        eapply Mem.load_storebytes_other; eauto
    end.
Qed.

(**
  General Clight assignment separation: assigning any full value, copied
  aggregate, or bitfield in one block preserves dereferences in another.
*)
Lemma lean_assignment_preserves_other_dereference:
  forall (cenv: composite_env)
         (assigned_ty read_ty: type)
         (m m': mem)
         (assigned_block read_block: block)
         (assigned_offset read_offset: ptrofs)
         (assigned_bitfield read_bitfield: bitfield)
         (assigned_value read_value: val),
  assigned_block <> read_block ->
  assign_loc cenv assigned_ty m assigned_block assigned_offset
    assigned_bitfield assigned_value m' ->
  deref_loc read_ty m read_block read_offset read_bitfield read_value ->
  deref_loc read_ty m' read_block read_offset read_bitfield read_value.
Proof.
  intros cenv assigned_ty read_ty m m' assigned_block read_block
    assigned_offset read_offset assigned_bitfield read_bitfield
    assigned_value read_value Hblocks Hassign Hread.
  inv Hassign.
  - eapply lean_deref_loc_preserved_by_storev_other; eauto.
  - eapply lean_deref_loc_preserved_by_storebytes_other; eauto.
  - inv H.
    eapply lean_deref_loc_preserved_by_storev_other; eauto.
Qed.

(** Signed integer zero is canonical at the generated `argc` type. *)
Lemma lean_signed_zero_val_casted:
  val_casted (Vint Int.zero) type_int32s.
Proof.
  constructor.
  reflexivity.
Qed.

(** Storing signed integer zero makes it immediately readable. *)
Lemma lean_signed_zero_assignment_readback:
  forall (cenv: composite_env) (m m': mem) (destination: block),
  assign_loc cenv type_int32s m destination
    Ptrofs.zero Full (Vint Int.zero) m' ->
  deref_loc type_int32s m' destination
    Ptrofs.zero Full (Vint Int.zero).
Proof.
  intros cenv m m' destination Hassign.
  inv Hassign; try discriminate.
  econstructor; eauto.
  apply Mem.storev_store in H0.
  rewrite Ptrofs.unsigned_zero in H0.
  apply lean_loadv_of_load.
  rewrite Ptrofs.unsigned_zero.
  exploit Mem.load_store_same; eauto.
  erewrite val_casted_load_result; eauto.
  apply lean_signed_zero_val_casted.
Qed.

(** The module-initializer flag converts from signed [int] to [uint8_t]. *)
Lemma lean_generated_main_one_to_uint8_cast:
  forall (m: mem),
  sem_cast
    (Vint Int.one)
    type_int32s
    (Tint I8 Unsigned noattr)
    m =
  Some (Vint Int.one).
Proof.
  intros.
  reflexivity.
Qed.

(** Integer one is canonical at the generated initializer's [uint8_t] type. *)
Lemma lean_initializer_uint8_one_val_casted:
  val_casted (Vint Int.one) (Tint I8 Unsigned noattr).
Proof.
  constructor.
  reflexivity.
Qed.

(** Same-type casting retains the initializer's incoming flag value. *)
Lemma lean_initializer_uint8_one_same_type_cast:
  forall (m: mem),
  sem_cast
    (Vint Int.one)
    (Tint I8 Unsigned noattr)
    (Tint I8 Unsigned noattr)
    m =
  Some (Vint Int.one).
Proof.
  intros.
  apply cast_val_casted.
  apply lean_initializer_uint8_one_val_casted.
Qed.

(** Storing the incoming initializer flag makes it immediately readable. *)
Lemma lean_initializer_uint8_one_assignment_readback:
  forall (cenv: composite_env) (m m': mem) (destination: block),
  assign_loc cenv (Tint I8 Unsigned noattr) m destination
    Ptrofs.zero Full (Vint Int.one) m' ->
  deref_loc (Tint I8 Unsigned noattr) m' destination
    Ptrofs.zero Full (Vint Int.one).
Proof.
  intros cenv m m' destination Hassign.
  inv Hassign; try discriminate.
  econstructor; eauto.
  apply Mem.storev_store in H0.
  rewrite Ptrofs.unsigned_zero in H0.
  apply lean_loadv_of_load.
  rewrite Ptrofs.unsigned_zero.
  exploit Mem.load_store_same; eauto.
  erewrite val_casted_load_result; eauto.
  apply lean_initializer_uint8_one_val_casted.
Qed.

(**
  On LP64, CompCert's `Vlong 0` null representation is canonical at every
  generated `char **` parameter type.
*)
Lemma lean_argv_zero_val_casted:
  forall (char_signedness: signedness),
  val_casted
    (Vlong Int64.zero)
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr).
Proof.
  intros.
  apply val_casted_long_ptr.
  reflexivity.
Qed.

(** Same-type casting retains the generated LP64 null argument value. *)
Lemma lean_argv_zero_same_type_cast:
  forall (char_signedness: signedness) (m: mem),
  sem_cast
    (Vlong Int64.zero)
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr)
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr)
    m =
  Some (Vlong Int64.zero).
Proof.
  intros.
  apply cast_val_casted.
  apply lean_argv_zero_val_casted.
Qed.

(** Storing that null value makes it immediately readable as `char **`. *)
Lemma lean_argv_zero_assignment_readback:
  forall (cenv: composite_env) (char_signedness: signedness)
         (m m': mem) (destination: block),
  assign_loc cenv
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr)
    m destination Ptrofs.zero Full (Vlong Int64.zero) m' ->
  deref_loc
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr)
    m' destination Ptrofs.zero Full (Vlong Int64.zero).
Proof.
  intros.
  eapply lean_pointer_assignment_readback; eauto.
  apply lean_argv_zero_val_casted.
Qed.
