(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit lemmas for the generated boxed-argument prefix.
  The Clight access laws it uses are in ClightAccessSemantics.v and the local
  allocation laws in LocalAllocationSemantics.v.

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
Require Import ClightAccessSemantics.
Require Import LocalAllocationSemantics.

Open Scope Z_scope.

(**
  Exact CompCert computations used by the zero-argument process adapter that
  invokes Lean's generated two-argument [main] on LP64.
*)
Lemma lean_process_entry_classification:
  forall (char_signedness: signedness),
  classify_fun
    (Tfunction
      (type_int32s ::
        Tpointer
          (Tpointer
            (Tint I8 char_signedness noattr)
            noattr)
          noattr ::
        nil)
      type_int32s
      cc_default) =
  fun_case_f
    (type_int32s ::
      Tpointer
        (Tpointer
          (Tint I8 char_signedness noattr)
          noattr)
        noattr ::
      nil)
    type_int32s
    cc_default.
Proof.
  reflexivity.
Qed.

(** A signed 32-bit CompCert value is canonical at its exact C type. *)
Lemma lean_process_entry_signed_int_same_type_cast:
  forall (bits: int) (m: mem),
  sem_cast
    (Vint bits)
    type_int32s
    type_int32s
    m =
  Some (Vint bits).
Proof.
  intros.
  apply cast_val_casted.
  constructor.
  reflexivity.
Qed.

(**
  On the pinned x86-64 target, converting signed integer zero to the generated
  [char **] parameter type produces CompCert's 64-bit null value.
*)
Lemma lean_process_entry_argv_zero_cast:
  forall (char_signedness: signedness) (m: mem),
  sem_cast
    (Vint Int.zero)
    type_int32s
    (Tpointer
      (Tpointer
        (Tint I8 char_signedness noattr)
        noattr)
      noattr)
    m =
  Some (Vlong Int64.zero).
Proof.
  intros.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  simpl.
  reflexivity.
Qed.

(** The synthetic standard-entry wrapper has no automatic local blocks. *)
Lemma lean_process_entry_empty_blocks:
  forall (ge: genv),
  blocks_of_env ge empty_env = nil.
Proof.
  intros.
  reflexivity.
Qed.

(** Freeing that empty block list is the identity memory transition. *)
Lemma lean_process_entry_free_empty:
  forall (ge: genv) (m: mem),
  Mem.free_list m (blocks_of_env ge empty_env) = Some m.
Proof.
  intros.
  reflexivity.
Qed.

(**
  One theorem-shaped package for every concrete CompCert computation used by
  the generated-main invocation and wrapper return.
*)
Record lean_process_entry_laws (ge: genv) : Prop := {
  process_entry_classification:
    forall (char_signedness: signedness),
    classify_fun
      (Tfunction
        (type_int32s ::
          Tpointer
            (Tpointer
              (Tint I8 char_signedness noattr)
              noattr)
            noattr ::
          nil)
        type_int32s
        cc_default) =
    fun_case_f
      (type_int32s ::
        Tpointer
          (Tpointer
            (Tint I8 char_signedness noattr)
            noattr)
          noattr ::
        nil)
      type_int32s
      cc_default;

  process_entry_signed_int_same_type_cast:
    forall (bits: int) (m: mem),
    sem_cast
      (Vint bits)
      type_int32s
      type_int32s
      m =
    Some (Vint bits);

  process_entry_argv_zero_cast:
    forall (char_signedness: signedness) (m: mem),
    sem_cast
      (Vint Int.zero)
      type_int32s
      (Tpointer
        (Tpointer
          (Tint I8 char_signedness noattr)
          noattr)
        noattr)
      m =
    Some (Vlong Int64.zero);

  process_entry_empty_blocks:
    blocks_of_env ge empty_env = nil;

  process_entry_free_empty:
    forall (m: mem),
    Mem.free_list m (blocks_of_env ge empty_env) = Some m
}.

(**
  The general function-type classification equation consumed by generated
  direct-call resolution in Lean.
*)
Record lean_function_classification_laws : Prop := {
  lean_classify_function_type:
    forall (arguments: list type) (result: type)
           (convention: calling_convention),
    classify_fun (Tfunction arguments result convention) =
      fun_case_f arguments result convention
}.

Theorem lean_function_classification_laws_checked:
  lean_function_classification_laws.
Proof.
  constructor.
  reflexivity.
Qed.

Print Assumptions lean_function_classification_laws_checked.

(**
  One theorem-shaped package for the CompCert facts used to recover the
  generated [main] parameters after [function_entry1].

  This record mirrors [CompCertV318GeneratedMainParameterLaws] in the Lean
  development: assignments preserve reads in other local blocks, local blocks
  identify their source identifiers, and the exact signed-zero and LP64-null
  parameter values are stable under entry assignment and same-type casts.
*)
Record lean_generated_main_parameter_laws (ge: genv) : Prop := {
  generated_main_assignment_separation:
    forall (assigned_ty read_ty: type)
           (m m': mem)
           (assigned_block read_block: block)
           (assigned_offset read_offset: ptrofs)
           (assigned_bitfield read_bitfield: bitfield)
           (assigned_value read_value: val),
    assigned_block <> read_block ->
    assign_loc (genv_cenv ge) assigned_ty m
      assigned_block assigned_offset assigned_bitfield
      assigned_value m' ->
    deref_loc read_ty m read_block read_offset
      read_bitfield read_value ->
    deref_loc read_ty m' read_block read_offset
      read_bitfield read_value;

  generated_main_entry_local_blocks_injective:
    forall (f: function) (arguments: list val)
           (call_memory entry_memory: mem)
           (locals: env) (temps: temp_env)
           (id1 id2: ident) (b1 b2: block) (ty1 ty2: type),
    function_entry1 ge f arguments call_memory
      locals temps entry_memory ->
    locals ! id1 = Some (b1, ty1) ->
    locals ! id2 = Some (b2, ty2) ->
    b1 = b2 ->
    id1 = id2;

  generated_main_signed_zero_same_type_cast:
    forall (m: mem),
    sem_cast (Vint Int.zero) type_int32s type_int32s m =
      Some (Vint Int.zero);

  generated_main_one_to_uint8_cast:
    forall (m: mem),
    sem_cast
      (Vint Int.one)
      type_int32s
      (Tint I8 Unsigned noattr)
      m =
    Some (Vint Int.one);

  generated_main_uint8_one_same_type_cast:
    forall (m: mem),
    sem_cast
      (Vint Int.one)
      (Tint I8 Unsigned noattr)
      (Tint I8 Unsigned noattr)
      m =
    Some (Vint Int.one);

  generated_main_uint8_one_assignment_readback:
    forall (m m': mem) (destination: block),
    assign_loc (genv_cenv ge) (Tint I8 Unsigned noattr)
      m destination Ptrofs.zero Full (Vint Int.one) m' ->
    deref_loc (Tint I8 Unsigned noattr)
      m' destination Ptrofs.zero Full (Vint Int.one);

  generated_main_signed_zero_assignment_readback:
    forall (m m': mem) (destination: block),
    assign_loc (genv_cenv ge) type_int32s m destination
      Ptrofs.zero Full (Vint Int.zero) m' ->
    deref_loc type_int32s m' destination
      Ptrofs.zero Full (Vint Int.zero);

  generated_main_argv_zero_same_type_cast:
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
    Some (Vlong Int64.zero);

  generated_main_argv_zero_assignment_readback:
    forall (char_signedness: signedness)
           (m m': mem) (destination: block),
    assign_loc (genv_cenv ge)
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
      m' destination Ptrofs.zero Full (Vlong Int64.zero)
}.

Theorem lean_generated_main_parameter_laws_checked:
  forall ge, lean_generated_main_parameter_laws ge.
Proof.
  intro ge.
  constructor.
  - intros.
    eapply lean_assignment_preserves_other_dereference; eauto.
  - intros f arguments call_memory entry_memory locals temps
      id1 id2 b1 b2 ty1 ty2 Hentry Hlookup1 Hlookup2 Hblocks.
    destruct (peq id1 id2) as [Hidentifiers | Hidentifiers].
    + exact Hidentifiers.
    + exfalso.
      eapply
        (lean_function_entry1_local_blocks_injective
          ge f arguments call_memory entry_memory locals temps
          id1 id2 b1 b2 ty1 ty2);
        eauto.
  - intros.
    apply lean_process_entry_signed_int_same_type_cast.
  - intros.
    apply lean_generated_main_one_to_uint8_cast.
  - intros.
    apply lean_initializer_uint8_one_same_type_cast.
  - intros.
    eapply lean_initializer_uint8_one_assignment_readback; eauto.
  - intros.
    eapply lean_signed_zero_assignment_readback; eauto.
  - intros.
    apply lean_argv_zero_same_type_cast.
  - intros.
    eapply lean_argv_zero_assignment_readback; eauto.
Qed.

Print Assumptions lean_generated_main_parameter_laws_checked.

Theorem lean_process_entry_laws_checked:
  forall ge, lean_process_entry_laws ge.
Proof.
  intro ge.
  constructor.
  - apply lean_process_entry_classification.
  - apply lean_process_entry_signed_int_same_type_cast.
  - apply lean_process_entry_argv_zero_cast.
  - apply (lean_process_entry_empty_blocks ge).
  - apply (lean_process_entry_free_empty ge).
Qed.

Print Assumptions lean_process_entry_laws_checked.

(**
  One theorem-shaped package for the CompCert facts consumed by the Lean
  production boxed-entry execution theorem.

  The emitter's LP64 target agreement remains a checked Lean-side property;
  every semantic field below is proved directly against CompCert 3.18.
*)
Record lean_boxed_entry_laws (ge: genv) : Prop := {
  boxed_entry_assignment_preserves_other_dereference:
    forall (assigned_ty read_ty: type)
           (m m': mem)
           (assigned_block read_block: block)
           (assigned_offset read_offset: ptrofs)
           (assigned_bitfield read_bitfield: bitfield)
           (assigned_value read_value: val),
    assigned_block <> read_block ->
    assign_loc (genv_cenv ge) assigned_ty
      m assigned_block assigned_offset assigned_bitfield
      assigned_value m' ->
    deref_loc read_ty m read_block read_offset
      read_bitfield read_value ->
    deref_loc read_ty m' read_block read_offset
      read_bitfield read_value;

  boxed_entry_cast_idempotent:
    forall (value converted: val)
           (source_type target_type: type) (m: mem),
    sem_cast value source_type target_type m = Some converted ->
    sem_cast converted target_type target_type m = Some converted;

  boxed_entry_function_classification:
    lean_function_classification_laws;

  boxed_entry_pointer_add_int:
    forall (ty: type)
           (b: block) (ofs: ptrofs) (index: Z) (m: mem),
    0 <= index < 2 ^ 31 ->
    sem_add (genv_cenv ge)
      (Vptr b ofs) (Tpointer ty noattr)
      (Vint (Int.repr index)) (Tint I32 Signed noattr)
      m =
    Some
      (Vptr b
        (Ptrofs.add ofs
          (Ptrofs.repr (sizeof (genv_cenv ge) ty * index))));

  boxed_entry_pointer_add_long:
    forall (ty: type)
           (b: block) (ofs: ptrofs) (index: Z) (m: mem),
    0 <= index < 2 ^ 63 ->
    sem_add (genv_cenv ge)
      (Vptr b ofs) (Tpointer ty noattr)
      (Vlong (Int64.repr index)) (Tlong Signed noattr)
      m =
    Some
      (Vptr b
        (Ptrofs.add ofs
          (Ptrofs.repr (sizeof (genv_cenv ge) ty * index))));

  boxed_entry_signed_int_to_uint8_cast:
    forall (bits: int) (m: mem),
    exists converted,
      sem_cast
        (Vint bits)
        (Tint I32 Signed noattr)
        (Tint I8 Unsigned noattr)
        m =
      Some converted;

  boxed_entry_signed_long_to_uint8_cast:
    forall (bits: int64) (m: mem),
    exists converted,
      sem_cast
        (Vlong bits)
        (Tlong Signed noattr)
        (Tint I8 Unsigned noattr)
        m =
      Some converted;

  boxed_entry_signed_int_to_uint32_cast:
    forall (bits: int) (m: mem),
    exists converted,
      sem_cast
        (Vint bits)
        (Tint I32 Signed noattr)
        (Tint I32 Unsigned noattr)
        m =
      Some converted;

  boxed_entry_signed_long_to_uint32_cast:
    forall (bits: int64) (m: mem),
    exists converted,
      sem_cast
        (Vlong bits)
        (Tlong Signed noattr)
        (Tint I32 Unsigned noattr)
        m =
      Some converted;

  boxed_entry_signed_int_to_uint64_cast:
    forall (bits: int) (m: mem),
    exists converted,
      sem_cast
        (Vint bits)
        (Tint I32 Signed noattr)
        (Tlong Unsigned noattr)
        m =
      Some converted;

  boxed_entry_signed_long_to_uint64_cast:
    forall (bits: int64) (m: mem),
    exists converted,
      sem_cast
        (Vlong bits)
        (Tlong Signed noattr)
        (Tlong Unsigned noattr)
        m =
      Some converted;

  boxed_entry_by_value_assignment_laws:
    lean_by_value_assignment_laws ge;

  boxed_entry_pointer_same_type_cast:
    forall (value_block: block) (value_offset: ptrofs)
           (pointee: type) (attribute: attr) (m: mem),
    sem_cast
      (Vptr value_block value_offset)
      (Tpointer pointee attribute)
      (Tpointer pointee attribute)
      m =
    Some (Vptr value_block value_offset);

  boxed_entry_pointer_assignment_readback:
    forall (pointee: type) (attribute: attr)
           (m m': mem) (destination value_block: block)
           (value_offset: ptrofs),
    assign_loc (genv_cenv ge) (Tpointer pointee attribute)
      m destination Ptrofs.zero Full
      (Vptr value_block value_offset) m' ->
    deref_loc (Tpointer pointee attribute) m' destination
      Ptrofs.zero Full (Vptr value_block value_offset);

  boxed_entry_pointer_assignment_preserves_other_pointer:
    forall (assigned_pointee read_pointee: type)
           (assigned_attr read_attr: attr)
           (m m': mem)
           (assigned_block read_block: block)
           (assigned_offset read_offset: ptrofs)
           (assigned_value read_value: val),
    assigned_block <> read_block ->
    assign_loc (genv_cenv ge)
      (Tpointer assigned_pointee assigned_attr)
      m assigned_block assigned_offset Full assigned_value m' ->
    deref_loc (Tpointer read_pointee read_attr)
      m read_block read_offset Full read_value ->
    deref_loc (Tpointer read_pointee read_attr)
      m' read_block read_offset Full read_value;

  boxed_entry_function_entry1_memory_laws:
    lean_function_entry1_memory_laws ge;

  boxed_entry_local_blocks_injective:
    forall (f: function) (arguments: list val)
           (call_memory entry_memory: mem)
           (locals: env) (temps: temp_env)
           (id1 id2: ident) (b1 b2: block) (ty1 ty2: type),
    function_entry1 ge f arguments call_memory
      locals temps entry_memory ->
    locals ! id1 = Some (b1, ty1) ->
    locals ! id2 = Some (b2, ty2) ->
    id1 <> id2 ->
    b1 <> b2;

  boxed_entry_preexisting_block_distinct_from_local:
    forall (f: function) (arguments: list val)
           (call_memory entry_memory: mem)
           (locals: env) (temps: temp_env)
           (existing_block local_block: block)
           (identifier: ident) (ty: type),
    function_entry1 ge f arguments call_memory
      locals temps entry_memory ->
    Mem.valid_block call_memory existing_block ->
    locals ! identifier = Some (local_block, ty) ->
    local_block <> existing_block;

  boxed_entry_singleton_pointer_local_stores_available:
    forall (f: function)
           (argument_identifier: ident)
           (argument_pointee: type) (argument_attr: attr)
           (argument_value: val)
           (call_memory entry_memory: mem)
           (locals: env) (temps: temp_env),
    function_entry1 ge f (argument_value :: nil) call_memory
      locals temps entry_memory ->
    f.(fn_params) =
      ((argument_identifier,
        Tpointer argument_pointee argument_attr) :: nil) ->
    pointer_local_store_available (genv_cenv ge) locals entry_memory;

  boxed_entry_pointer_assignment_preserves_store_availability:
    forall (e: env) (m m': mem)
           (assigned_pointee: type) (assigned_attribute: attr)
           (assigned_block: block) (assigned_offset: ptrofs)
           (assigned_value: val),
    pointer_local_store_available (genv_cenv ge) e m ->
    assign_loc (genv_cenv ge)
      (Tpointer assigned_pointee assigned_attribute)
      m assigned_block assigned_offset Full assigned_value m' ->
    pointer_local_store_available (genv_cenv ge) e m'
}.

Theorem lean_boxed_entry_laws_checked:
  Archi.ptr64 = true ->
  forall ge, lean_boxed_entry_laws ge.
Proof.
  intros Hptr64 ge.
  constructor.
  - intros.
    eapply lean_assignment_preserves_other_dereference; eauto.
  - apply lean_cast_idempotent.
  - apply lean_function_classification_laws_checked.
  - intros.
    eapply lean_boxed_argument_pointer_add_int; eauto.
  - intros.
    eapply lean_boxed_argument_pointer_add_long; eauto.
  - apply lean_signed_int_to_uint8_cast_exists.
  - apply lean_signed_long_to_uint8_cast_exists.
  - apply lean_signed_int_to_uint32_cast_exists.
  - apply lean_signed_long_to_uint32_cast_exists.
  - apply lean_signed_int_to_uint64_cast_exists.
  - apply lean_signed_long_to_uint64_cast_exists.
  - apply lean_by_value_assignment_laws_checked.
  - intros.
    apply lean_pointer_same_type_cast.
  - intros.
    eapply lean_pointer_assignment_readback; eauto.
    apply lean_pointer_val_casted.
  - intros.
    eapply lean_pointer_assignment_preserves_other_pointer; eauto.
  - exact (lean_function_entry1_memory_laws_checked Hptr64 ge).
  - intros.
    eapply lean_function_entry1_local_blocks_injective; eauto.
  - intros.
    eapply lean_function_entry1_preexisting_block_distinct_from_local; eauto.
  - intros.
    eapply lean_function_entry1_singleton_pointer_local_stores_available;
      eauto.
  - intros.
    eapply lean_pointer_assignment_preserves_local_store_availability;
      eauto.
Qed.

Print Assumptions lean_boxed_entry_laws_checked.
