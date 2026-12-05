(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit lemmas for the Lean 4.35.0 lean_obj_tag header slice.

  Compile this file inside the pinned CompCert build after copying it to the
  repository root:

    coqc -R . compcert LeanObjectTagSemantics.v
*)

Require Import Coqlib.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Ctypes.
Require Import Cop.

Open Scope Z_scope.

Lemma lean_is_scalar_heap_mask_none:
  forall (b: block) (ofs: ptrofs) (m: mem),
  sem_and
    (Vptr b ofs) (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr)
    m = None.
Proof.
  intros.
  reflexivity.
Qed.

Lemma lean_tagged_pointer_to_uint64:
  forall (word: int64) (ty: type) (m: mem),
  sem_cast
    (Vlong word) (Tpointer ty noattr)
    (Tlong Unsigned noattr) m =
  Some (Vlong word).
Proof.
  intros.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  reflexivity.
Qed.

Lemma lean_tagged_mask_reduces:
  forall (word: int64) (m: mem),
  sem_and
    (Vlong word) (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr)
    m =
  Some (Vlong (Int64.and word Int64.one)).
Proof.
  intros.
  unfold sem_and, sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  reflexivity.
Qed.

Lemma lean_tagged_one_comparison:
  forall (m: mem),
  sem_cmp Ceq
    (Vlong Int64.one) (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr)
    m =
  Some (Vint Int.one).
Proof.
  intros.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  reflexivity.
Qed.

Lemma lean_scalar_result_to_uint8:
  forall (m: mem),
  sem_cast
    (Vint Int.one) (Tint I32 Signed noattr)
    (Tint I8 Unsigned noattr) m =
  Some (Vint Int.one).
Proof.
  intros.
  reflexivity.
Qed.

Lemma lean_scalar_result_is_true:
  forall (m: mem),
  bool_val
    (Vint Int.one) (Tint I8 Unsigned noattr) m =
  Some true.
Proof.
  intros.
  reflexivity.
Qed.

Lemma lean_tagged_shift_reduces:
  forall (word: int64),
  sem_shr
    (Vlong word) (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr) =
  Some
    (Vlong
      (Int64.shru word
        (Int64.repr (Int.unsigned Int.one)))).
Proof.
  intros.
  reflexivity.
Qed.

Lemma lean_uint64_return_identity:
  forall (word: int64) (m: mem),
  sem_cast
    (Vlong word) (Tlong Unsigned noattr)
    (Tlong Unsigned noattr) m =
  Some (Vlong word).
Proof.
  intros.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  reflexivity.
Qed.

Lemma lean_uint64_to_uint32_reduces:
  forall (word: int64) (m: mem),
  sem_cast
    (Vlong word) (Tlong Unsigned noattr)
    (Tint I32 Unsigned noattr) m =
  Some (Vint (Int.repr (Int64.unsigned word))).
Proof.
  intros.
  reflexivity.
Qed.

Lemma lean_tagged_and_one:
  forall payload: Z,
  0 <= payload < 2 ^ 32 ->
  Int64.and
    (Int64.repr (2 * payload + 1))
    Int64.one =
  Int64.one.
Proof.
  intros payload Hpayload.
  unfold Int64.and.
  rewrite Int64.unsigned_repr.
  2: change (0 <= 2 * payload + 1 <= 18446744073709551615);
     lia.
  rewrite Int64.unsigned_one.
  change (
    Int64.repr
      (Z.land (2 * payload + 1) (Z.ones 1)) =
    Int64.one).
  rewrite Z.land_ones by lia.
  change (
    Int64.repr ((2 * payload + 1) mod 2) =
    Int64.one).
  replace (2 * payload + 1) with (1 + payload * 2) by lia.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

Lemma lean_tagged_shift_one:
  forall payload: Z,
  0 <= payload < 2 ^ 32 ->
  Int64.shru
    (Int64.repr (2 * payload + 1))
    (Int64.repr (Int.unsigned Int.one)) =
  Int64.repr payload.
Proof.
  intros payload Hpayload.
  unfold Int64.shru.
  rewrite Int64.unsigned_repr.
  2: change (0 <= 2 * payload + 1 <= 18446744073709551615);
     lia.
  rewrite Int64.unsigned_repr.
  2: rewrite Int.unsigned_one;
     change (0 <= 1 <= 18446744073709551615);
     lia.
  rewrite Int.unsigned_one.
  rewrite Z.shiftr_div_pow2 by lia.
  change (
    Int64.repr ((2 * payload + 1) / 2) =
    Int64.repr payload).
  replace (2 * payload + 1) with (payload * 2 + 1) by lia.
  rewrite Z.div_add_l by lia.
  replace (1 / 2) with 0 by reflexivity.
  replace (payload + 0) with payload by lia.
  reflexivity.
Qed.

Lemma lean_payload_uint64_to_uint32:
  forall payload: Z,
  0 <= payload < 2 ^ 32 ->
  Int.repr
    (Int64.unsigned (Int64.repr payload)) =
  Int.repr payload.
Proof.
  intros payload Hpayload.
  rewrite Int64.unsigned_repr.
  reflexivity.
  change (0 <= payload <= 18446744073709551615).
  lia.
Qed.

Lemma lean_tagged_mask:
  forall (payload: Z) (m: mem),
  0 <= payload < 2 ^ 32 ->
  sem_and
    (Vlong (Int64.repr (2 * payload + 1)))
    (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr)
    m =
  Some (Vlong Int64.one).
Proof.
  intros payload m Hpayload.
  rewrite lean_tagged_mask_reduces.
  rewrite lean_tagged_and_one by exact Hpayload.
  reflexivity.
Qed.

Lemma lean_tagged_shift:
  forall (payload: Z),
  0 <= payload < 2 ^ 32 ->
  sem_shr
    (Vlong (Int64.repr (2 * payload + 1)))
    (Tlong Unsigned noattr)
    (Vint Int.one) (Tint I32 Signed noattr) =
  Some (Vlong (Int64.repr payload)).
Proof.
  intros payload Hpayload.
  rewrite lean_tagged_shift_reduces.
  rewrite lean_tagged_shift_one by exact Hpayload.
  reflexivity.
Qed.

Lemma lean_payload_return_to_uint32:
  forall (payload: Z) (m: mem),
  0 <= payload < 2 ^ 32 ->
  sem_cast
    (Vlong (Int64.repr payload))
    (Tlong Unsigned noattr)
    (Tint I32 Unsigned noattr) m =
  Some (Vint (Int.repr payload)).
Proof.
  intros payload m Hpayload.
  rewrite lean_uint64_to_uint32_reduces.
  rewrite lean_payload_uint64_to_uint32 by exact Hpayload.
  reflexivity.
Qed.

(** Exact switch decoding for the four unsigned scalar representations used
    by production LCNF case discriminants. *)

Lemma lean_switch_uint8:
  forall value: int,
  sem_switch_arg
    (Vint value) (Tint I8 Unsigned noattr) =
  Some (Int.unsigned value).
Proof.
  reflexivity.
Qed.

Lemma lean_switch_uint16:
  forall value: int,
  sem_switch_arg
    (Vint value) (Tint I16 Unsigned noattr) =
  Some (Int.unsigned value).
Proof.
  reflexivity.
Qed.

Lemma lean_switch_uint32:
  forall value: int,
  sem_switch_arg
    (Vint value) (Tint I32 Unsigned noattr) =
  Some (Int.unsigned value).
Proof.
  reflexivity.
Qed.

Lemma lean_switch_uint64:
  forall value: int64,
  sem_switch_arg
    (Vlong value) (Tlong Unsigned noattr) =
  Some (Int64.unsigned value).
Proof.
  reflexivity.
Qed.

(** Representation-level equality facts used below. *)

Lemma lean_int_eq_repr:
  forall left right: Z,
  0 <= left < 2 ^ 32 ->
  0 <= right < 2 ^ 32 ->
  Int.eq (Int.repr left) (Int.repr right) =
    Z.eqb left right.
Proof.
  intros left right Hleft Hright.
  destruct (Z.eq_dec left right) as [Hequal | Hdifferent].
  - subst right.
    rewrite Int.eq_true.
    symmetry.
    apply Z.eqb_refl.
  - rewrite Int.eq_false.
    + symmetry.
      apply Z.eqb_neq.
      exact Hdifferent.
    + intro Hrepr.
      apply Hdifferent.
      pose proof (f_equal Int.unsigned Hrepr) as Hunsigned.
      assert (HleftRange: 0 <= left <= Int.max_unsigned).
      { unfold Int.max_unsigned.
        change (0 <= left <= 4294967295).
        lia. }
      assert (HrightRange: 0 <= right <= Int.max_unsigned).
      { unfold Int.max_unsigned.
        change (0 <= right <= 4294967295).
        lia. }
      rewrite (Int.unsigned_repr left HleftRange) in Hunsigned.
      rewrite (Int.unsigned_repr right HrightRange) in Hunsigned.
      exact Hunsigned.
Qed.

Lemma lean_int64_eq_repr:
  forall left right: Z,
  0 <= left < 2 ^ 64 ->
  0 <= right < 2 ^ 64 ->
  Int64.eq (Int64.repr left) (Int64.repr right) =
    Z.eqb left right.
Proof.
  intros left right Hleft Hright.
  destruct (Z.eq_dec left right) as [Hequal | Hdifferent].
  - subst right.
    rewrite Int64.eq_true.
    symmetry.
    apply Z.eqb_refl.
  - rewrite Int64.eq_false.
    + symmetry.
      apply Z.eqb_neq.
      exact Hdifferent.
    + intro Hrepr.
      apply Hdifferent.
      pose proof (f_equal Int64.unsigned Hrepr) as Hunsigned.
      assert (HleftRange: 0 <= left <= Int64.max_unsigned).
      { unfold Int64.max_unsigned.
        change (0 <= left <= 18446744073709551615).
        lia. }
      assert (HrightRange: 0 <= right <= Int64.max_unsigned).
      { unfold Int64.max_unsigned.
        change (0 <= right <= 18446744073709551615).
        lia. }
      rewrite (Int64.unsigned_repr left HleftRange) in Hunsigned.
      rewrite (Int64.unsigned_repr right HrightRange) in Hunsigned.
      exact Hunsigned.
Qed.

Lemma lean_bool_val_of_bool:
  forall (value: bool) (m: mem),
  bool_val
    (Val.of_bool value) (Tint I32 Signed noattr) m =
  Some value.
Proof.
  intros value m.
  destruct value; reflexivity.
Qed.

(** Equality against the signed 32-bit decimal literals emitted for values
    below [2^31]. *)

Lemma lean_equal_uint8_int:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 8 ->
  0 <= pivot < 2 ^ 31 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I8 Unsigned noattr)
    (Vint (Int.repr pivot)) (Tint I32 Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  simpl.
  rewrite lean_int_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint16_int:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 16 ->
  0 <= pivot < 2 ^ 31 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I16 Unsigned noattr)
    (Vint (Int.repr pivot)) (Tint I32 Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  simpl.
  rewrite lean_int_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint32_int:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 32 ->
  0 <= pivot < 2 ^ 31 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I32 Unsigned noattr)
    (Vint (Int.repr pivot)) (Tint I32 Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  simpl.
  rewrite lean_int_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint64_int:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 64 ->
  0 <= pivot < 2 ^ 31 ->
  sem_cmp Ceq
    (Vlong (Int64.repr value)) (Tlong Unsigned noattr)
    (Vint (Int.repr pivot)) (Tint I32 Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  simpl.
  rewrite Int.signed_repr.
  2: change (-2147483648 <= pivot <= 2147483647); lia.
  rewrite lean_int64_eq_repr.
  2: exact Hvalue.
  2: change (0 <= pivot < 2 ^ 64); lia.
  reflexivity.
Qed.

(** Equality against the signed 64-bit [long] decimal literals emitted by the
    pinned LP64 frontend after the signed-32 range is exhausted. *)

Lemma lean_equal_uint8_long:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 8 ->
  0 <= pivot < 2 ^ 63 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I8 Unsigned noattr)
    (Vlong (Int64.repr pivot)) (Tlong Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  simpl.
  rewrite Int.unsigned_repr.
  2: change (0 <= value <= 4294967295); lia.
  rewrite lean_int64_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint16_long:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 16 ->
  0 <= pivot < 2 ^ 63 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I16 Unsigned noattr)
    (Vlong (Int64.repr pivot)) (Tlong Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  simpl.
  rewrite Int.unsigned_repr.
  2: change (0 <= value <= 4294967295); lia.
  rewrite lean_int64_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint32_long:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 32 ->
  0 <= pivot < 2 ^ 63 ->
  sem_cmp Ceq
    (Vint (Int.repr value)) (Tint I32 Unsigned noattr)
    (Vlong (Int64.repr pivot)) (Tlong Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast, cast_int_long.
  change Archi.ptr64 with true.
  simpl.
  rewrite Int.unsigned_repr.
  2: change (0 <= value <= 4294967295); lia.
  rewrite lean_int64_eq_repr.
  reflexivity.
  all: lia.
Qed.

Lemma lean_equal_uint64_long:
  forall (value pivot: Z) (m: mem),
  0 <= value < 2 ^ 64 ->
  0 <= pivot < 2 ^ 63 ->
  sem_cmp Ceq
    (Vlong (Int64.repr value)) (Tlong Unsigned noattr)
    (Vlong (Int64.repr pivot)) (Tlong Signed noattr)
    m =
  Some (Val.of_bool (Z.eqb value pivot)).
Proof.
  intros value pivot m Hvalue Hpivot.
  unfold sem_cmp, classify_cmp.
  unfold sem_binarith, classify_binarith, binarith_type.
  unfold sem_cast, classify_cast.
  change Archi.ptr64 with true.
  simpl.
  rewrite lean_int64_eq_repr.
  reflexivity.
  all: lia.
Qed.

(** The exact two literal representations selected by the pinned LP64 C
    frontend for a successfully emitted nonnegative decimal token. *)

Definition lean_lp64_nat_literal_value (pivot: Z) : val :=
  if zlt pivot (2 ^ 31)
  then Vint (Int.repr pivot)
  else Vlong (Int64.repr pivot).

Definition lean_lp64_nat_literal_type (pivot: Z) : type :=
  if zlt pivot (2 ^ 31)
  then Tint I32 Signed noattr
  else Tlong Signed noattr.

(** The four comparison-and-truth laws consumed by optimized generated cases.
    Together with [lean_switch_uint8] through [lean_switch_uint64], these are
    the eight concrete operator laws in the Lean interface. *)

Lemma lean_equal_uint8_truth_lp64:
  forall (cenv: composite_env) (value pivot: Z)
    (m: mem) (condition: val),
  0 <= value < 2 ^ 8 ->
  0 <= pivot < 2 ^ 63 ->
  sem_binary_operation cenv Oeq
    (Vint (Int.repr value)) (Tint I8 Unsigned noattr)
    (lean_lp64_nat_literal_value pivot)
    (lean_lp64_nat_literal_type pivot)
    m = Some condition ->
  bool_val condition (Tint I32 Signed noattr) m =
    Some (Z.eqb pivot value).
Proof.
  intros cenv value pivot m condition Hvalue Hpivot Hcomparison.
  unfold sem_binary_operation in Hcomparison.
  unfold lean_lp64_nat_literal_value,
    lean_lp64_nat_literal_type in Hcomparison.
  destruct (zlt pivot (2 ^ 31)) as [Hsmall | Hlarge].
  - rewrite lean_equal_uint8_int in Hcomparison.
    2: exact Hvalue.
    2: lia.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
  - rewrite lean_equal_uint8_long in Hcomparison.
    2: exact Hvalue.
    2: exact Hpivot.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
Qed.

Lemma lean_equal_uint16_truth_lp64:
  forall (cenv: composite_env) (value pivot: Z)
    (m: mem) (condition: val),
  0 <= value < 2 ^ 16 ->
  0 <= pivot < 2 ^ 63 ->
  sem_binary_operation cenv Oeq
    (Vint (Int.repr value)) (Tint I16 Unsigned noattr)
    (lean_lp64_nat_literal_value pivot)
    (lean_lp64_nat_literal_type pivot)
    m = Some condition ->
  bool_val condition (Tint I32 Signed noattr) m =
    Some (Z.eqb pivot value).
Proof.
  intros cenv value pivot m condition Hvalue Hpivot Hcomparison.
  unfold sem_binary_operation in Hcomparison.
  unfold lean_lp64_nat_literal_value,
    lean_lp64_nat_literal_type in Hcomparison.
  destruct (zlt pivot (2 ^ 31)) as [Hsmall | Hlarge].
  - rewrite lean_equal_uint16_int in Hcomparison.
    2: exact Hvalue.
    2: lia.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
  - rewrite lean_equal_uint16_long in Hcomparison.
    2: exact Hvalue.
    2: exact Hpivot.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
Qed.

Lemma lean_equal_uint32_truth_lp64:
  forall (cenv: composite_env) (value pivot: Z)
    (m: mem) (condition: val),
  0 <= value < 2 ^ 32 ->
  0 <= pivot < 2 ^ 63 ->
  sem_binary_operation cenv Oeq
    (Vint (Int.repr value)) (Tint I32 Unsigned noattr)
    (lean_lp64_nat_literal_value pivot)
    (lean_lp64_nat_literal_type pivot)
    m = Some condition ->
  bool_val condition (Tint I32 Signed noattr) m =
    Some (Z.eqb pivot value).
Proof.
  intros cenv value pivot m condition Hvalue Hpivot Hcomparison.
  unfold sem_binary_operation in Hcomparison.
  unfold lean_lp64_nat_literal_value,
    lean_lp64_nat_literal_type in Hcomparison.
  destruct (zlt pivot (2 ^ 31)) as [Hsmall | Hlarge].
  - rewrite lean_equal_uint32_int in Hcomparison.
    2: exact Hvalue.
    2: lia.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
  - rewrite lean_equal_uint32_long in Hcomparison.
    2: exact Hvalue.
    2: exact Hpivot.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
Qed.

Lemma lean_equal_uint64_truth_lp64:
  forall (cenv: composite_env) (value pivot: Z)
    (m: mem) (condition: val),
  0 <= value < 2 ^ 64 ->
  0 <= pivot < 2 ^ 63 ->
  sem_binary_operation cenv Oeq
    (Vlong (Int64.repr value)) (Tlong Unsigned noattr)
    (lean_lp64_nat_literal_value pivot)
    (lean_lp64_nat_literal_type pivot)
    m = Some condition ->
  bool_val condition (Tint I32 Signed noattr) m =
    Some (Z.eqb pivot value).
Proof.
  intros cenv value pivot m condition Hvalue Hpivot Hcomparison.
  unfold sem_binary_operation in Hcomparison.
  unfold lean_lp64_nat_literal_value,
    lean_lp64_nat_literal_type in Hcomparison.
  destruct (zlt pivot (2 ^ 31)) as [Hsmall | Hlarge].
  - rewrite lean_equal_uint64_int in Hcomparison.
    2: exact Hvalue.
    2: lia.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
  - rewrite lean_equal_uint64_long in Hcomparison.
    2: exact Hvalue.
    2: exact Hpivot.
    rewrite Z.eqb_sym in Hcomparison;
    inversion Hcomparison;
    subst condition;
    apply lean_bool_val_of_bool.
Qed.
