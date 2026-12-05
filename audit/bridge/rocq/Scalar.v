(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between the scalar fields of [Concrete.clightModel]
    ([Scalar.switchArgument], [Scalar.boolValue], [Scalar.unary],
    [Scalar.cast] and [Scalar.binary]) and CompCert 3.18's [sem_switch_arg],
    [bool_val], [sem_notbool], [sem_neg], [sem_cast] and
    [sem_binary_operation] (README.md, lemma S3), through the value
    bijection of Value.v (S1) and the memory relation of Memory.v (S2).
    Every theorem below is an equation at every value, for the operand
    types stated.

    Proved below, without floats:
    - [switchArgument] for every type ([switchArgument_match]);
      [boolValue] and [notBool] for every type that [classify_bool] does
      not classify as a float ([boolValue_match], [notBool_match]);
      [negative] for every type that [classify_neg] does not classify as a
      float ([negative_match]).
    - The words: [Word32] and [Word64] [add], [sub], [mul], [neg] and the
      five orders ([word32_add_match], [word32_sub_match],
      [word32_mul_match], [word32_neg_match], [word32_equal_match],
      [word32_unsignedLess_match], [word32_unsignedLessEqual_match],
      [word32_signedLess_match], [word32_signedLessEqual_match] and their
      [word64_] versions); [compareWord32] and [compareWord64] for every
      comparison and signedness ([compareWord32_match],
      [compareWord64_match]); [evaluateWord32] and [evaluateWord64] for
      [Oadd], [Osub], [Omul] and the six comparisons
      ([evaluateWord32_match], [evaluateWord64_match]).
    - Casts: [Word32.cast], [Word32.toLong] and [Word64.toInt]
      ([word32_cast_match], [word32_toLong_match], [word64_toInt_match]),
      and [cast] against [sem_cast] for every pair of types whose
      [classify_cast] is not one of the 12 float conversions ([cast_match],
      under [cast_float_free]; the identity casts [cast_case_f2f] and
      [cast_case_s2s] of a [float] or [single] are included).
    - The dispatch of [binary] through [sem_binarith] when the common type
      is [int] or [long] ([binaryArithmetic_match], under [binarith_word]),
      and [binary] for [Oadd], [Osub], [Omul] and the six comparisons there
      ([binary_word_match], under [word_operation]).
    - Division and remainder: [Odiv] and [Omod] when the common type is
      unsigned [int] or unsigned [long] ([word32_divu_match],
      [word32_modu_match], [word64_divu_match], [word64_modu_match],
      [binaryArithmetic_unsigned_match], [binary_unsigned_division_match],
      under [binarith_unsigned] and [word_division]), and when it is [int]
      or [long] of either signedness ([word32_divs_match],
      [word32_mods_match], [word64_divs_match], [word64_mods_match],
      [binary_division_match], under [binarith_word]; the last section).
    - Shifts: [Oshl] and [Oshr], signed and unsigned, on every pair of
      operand types ([word32_shiftLeft_match], [word64_shiftLeft_match],
      [word32_shiftLeftLong_match], [word64_shiftLeftInt_match] and
      [binary_shiftLeft_match]; [word32_shiftRightUnsigned_match],
      [word64_shiftRightUnsigned_match],
      [word32_shiftRightLongUnsigned_match],
      [word64_shiftRightIntUnsigned_match], the four [Signed] versions and
      [binary_shiftRight_match]).
    - [notInt], [Oand], [Oor] and [Oxor] (the bitwise section, [int], [long]).

    Open:
    - The floating operations, since [Binary64] and [Binary32] are not
      related to Flocq: the float cases of [boolValue], [notBool],
      [negative], the 12 float conversions of [cast], [absFloat], and [binary] when the common type
      is [float] or [single].
    - [binary] with a pointer operand (the pointer cases of [sem_add],
      [sem_sub] and [sem_cmp]) and for the other classifications of
      [sem_binarith].
    - [sizeOf], [alignOf] and the field offsets.

    The proofs never compute with a Lean numeral: Lean's [Nat] is unary in
    the import, so they reduce matchers with [scalar_red] (a [lazy] over
    the helpers chosen by name, [MatcherRed] in Memory.v) and rewrite through
    [bvn]. *)
From Stdlib Require Import ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Ctypes Cop.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Value Bridge.Cop Bridge.Memory.

Module L := Bridge.ImportStep.

Local Abbreviation LValue := L.LeanCodegen_CompCert_V318_Concrete_Value.

(** [MatcherRed.run true []] (Memory.v): unfold, with beta, iota and
    zeta, the helpers of the V318 namespaces that [MatcherRed] finds in the
    goal, and nothing else: no numeral is computed. *)
Ltac scalar_red := ltac2:(MatcherRed.scalar ()).

(** * Words *)

(** [uint32_toNat_match] (Memory.v) read right to left, at [bvn]. *)
Lemma uint32_unsigned (u : L.UInt32) :
  Int.unsigned (uint32_of_lean u) = Z.of_N (bvn (L.UInt32_toBitVec u)).
Proof. exact (eq_sym (uint32_toNat_match u)). Qed.

(** [uint64_toNat_match] (Memory.v) read right to left, at [bvn]. *)
Lemma uint64_unsigned (u : L.UInt64) :
  Int64.unsigned (uint64_of_lean u) = Z.of_N (bvn (L.UInt64_toBitVec u)).
Proof. exact (eq_sym (uint64_toNat_match u)). Qed.

(** * [switchArgument] against [sem_switch_arg] *)

Theorem switchArgument_match (v : LValue) (t : type) :
  option_of_lean Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_switchArgument v (type_to_lean t)) =
  sem_switch_arg (val_of_lean v) t.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_switchArgument, sem_switch_arg.
  rewrite classifySwitch_eq. destruct (classify_switch t), v; scalar_red; cbn [switch_case_to_lean val_of_lean option_of_lean];
    try reflexivity.
  - f_equal. rewrite uint32_unsigned. reflexivity.
  - f_equal. rewrite uint64_unsigned. reflexivity.
Qed.

(** A [UInt32] built from [BitVec.ofNat 32 x] is [Int.repr x]. *)
Lemma uint32_of_ofNat (x : Lean.Nat) :
  uint32_of_lean (L.UInt32_ofBitVec (L.BitVec_ofNat uint32_width x)) = Int.repr (Z.of_N (Lean.N_of_Nat x)).
Proof.
  unfold uint32_of_lean. cbn [L.toBitVec]. rewrite bitvec_ofNat_val. numerals.
  rewrite N2Z.inj_mod. apply repr_mod_modulus.
Qed.

Lemma repr64_mod_modulus (x : Z) : Int64.repr (x mod 2 ^ 64) = Int64.repr x.
Proof. apply Int64.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int64.modulus Int64.modulus_pos). Qed.

Lemma uint64_of_ofNat (x : Lean.Nat) :
  uint64_of_lean (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width x)) = Int64.repr (Z.of_N (Lean.N_of_Nat x)).
Proof.
  unfold uint64_of_lean. cbn [L.toBitVec0]. rewrite bitvec_ofNat_val. numerals.
  rewrite N2Z.inj_mod. apply repr64_mod_modulus.
Qed.

Local Abbreviation NAdd a b :=
  (L.HAdd_hAdd_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHAdd_inst1 Lean.Nat L.instAddNat) a b).
Local Abbreviation NMul a b :=
  (L.HMul_hMul_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHMul_inst1 Lean.Nat L.instMulNat) a b).
Local Abbreviation NSub a b :=
  (L.HSub_hSub_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHSub_inst1 Lean.Nat L.instSubNat) a b).

(** The unsigned value of a [UInt32] and a [UInt64] through [BitVec.toNat]. *)
Lemma toNat32 (u : L.UInt32) :
  Z.of_N (Lean.N_of_Nat (L.BitVec_toNat uint32_width (L.UInt32_toBitVec u))) = Int.unsigned (uint32_of_lean u).
Proof. exact (uint32_toNat_match u). Qed.

Lemma toNat64 (u : L.UInt64) :
  Z.of_N (Lean.N_of_Nat (L.BitVec_toNat uint64_width (L.UInt64_toBitVec u))) = Int64.unsigned (uint64_of_lean u).
Proof. exact (uint64_toNat_match u). Qed.

Lemma toNat32_lt (u : L.UInt32) : (Lean.N_of_Nat (L.BitVec_toNat uint32_width (L.UInt32_toBitVec u)) < 2 ^ 32)%N.
Proof. exact (bvn_lt _ (L.UInt32_toBitVec u)). Qed.

Lemma toNat64_lt (u : L.UInt64) : (Lean.N_of_Nat (L.BitVec_toNat uint64_width (L.UInt64_toBitVec u)) < 2 ^ 64)%N.
Proof. exact (bvn_lt _ (L.UInt64_toBitVec u)). Qed.

(** Replace [Lean.N_of_Nat] of the widths by their values. *)
Ltac widths :=
  try change (Lean.N_of_Nat uint32_width) with 32%N; try change (Lean.N_of_Nat uint64_width) with 64%N.

(** * [Word32] and [Word64] arithmetic against [Int] and [Int64] *)

Theorem word32_add_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_add a b) = Int.add (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_add a b) with
    (L.UInt32_ofBitVec (L.BitVec_ofNat uint32_width
      (NAdd (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a)) (L.BitVec_toNat uint32_width (L.UInt32_toBitVec b))))).
  rewrite uint32_of_ofNat, N_of_Nat_hadd, N2Z.inj_add, !toNat32. reflexivity.
Qed.

Theorem word32_mul_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_mul a b) = Int.mul (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_mul a b) with
    (L.UInt32_ofBitVec (L.BitVec_ofNat uint32_width
      (NMul (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a)) (L.BitVec_toNat uint32_width (L.UInt32_toBitVec b))))).
  rewrite uint32_of_ofNat, N_of_Nat_hmul, N2Z.inj_mul, !toNat32. reflexivity.
Qed.

Theorem word32_sub_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_sub a b) = Int.sub (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_sub a b) with
    (L.UInt32_ofBitVec (L.BitVec_ofNat uint32_width
      (NAdd (NSub (bitvec_modulus uint32_width) (L.BitVec_toNat uint32_width (L.UInt32_toBitVec b)))
         (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a))))).
  pose proof (toNat32_lt b) as Bb.
  rewrite uint32_of_ofNat, N_of_Nat_hadd, N_of_Nat_hsub, N_of_Nat_bitvec_modulus. widths.
  rewrite N2Z.inj_add, N2Z.inj_sub by lia. change (Z.of_N (2 ^ 32)) with Int.modulus. rewrite !toNat32.
  unfold Int.sub. apply Int.eqm_samerepr. exists 1%Z. lia.
Qed.

Theorem word32_neg_match (a : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_neg a) = Int.neg (uint32_of_lean a).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_neg a) with
    (L.UInt32_ofBitVec (L.BitVec_ofNat uint32_width
      (NSub (bitvec_modulus uint32_width) (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a))))).
  pose proof (toNat32_lt a) as Ba.
  rewrite uint32_of_ofNat, N_of_Nat_hsub, N_of_Nat_bitvec_modulus. widths.
  rewrite N2Z.inj_sub by lia. change (Z.of_N (2 ^ 32)) with Int.modulus. rewrite !toNat32.
  unfold Int.neg. apply Int.eqm_samerepr. exists 1%Z. lia.
Qed.

Theorem word64_add_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_add a b) = Int64.add (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_add a b) with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width
      (NAdd (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a)) (L.BitVec_toNat uint64_width (L.UInt64_toBitVec b))))).
  rewrite uint64_of_ofNat, N_of_Nat_hadd, N2Z.inj_add, !toNat64. reflexivity.
Qed.

Theorem word64_mul_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_mul a b) = Int64.mul (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_mul a b) with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width
      (NMul (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a)) (L.BitVec_toNat uint64_width (L.UInt64_toBitVec b))))).
  rewrite uint64_of_ofNat, N_of_Nat_hmul, N2Z.inj_mul, !toNat64. reflexivity.
Qed.

Theorem word64_sub_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_sub a b) = Int64.sub (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_sub a b) with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width
      (NAdd (NSub (bitvec_modulus uint64_width) (L.BitVec_toNat uint64_width (L.UInt64_toBitVec b)))
         (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a))))).
  pose proof (toNat64_lt b) as Bb.
  rewrite uint64_of_ofNat, N_of_Nat_hadd, N_of_Nat_hsub, N_of_Nat_bitvec_modulus. widths.
  rewrite N2Z.inj_add, N2Z.inj_sub by lia. change (Z.of_N (2 ^ 64)) with Int64.modulus. rewrite !toNat64.
  unfold Int64.sub. apply Int64.eqm_samerepr. exists 1%Z. lia.
Qed.

Theorem word64_neg_match (a : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_neg a) = Int64.neg (uint64_of_lean a).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_neg a) with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width
      (NSub (bitvec_modulus uint64_width) (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a))))).
  pose proof (toNat64_lt a) as Ba.
  rewrite uint64_of_ofNat, N_of_Nat_hsub, N_of_Nat_bitvec_modulus. widths.
  rewrite N2Z.inj_sub by lia. change (Z.of_N (2 ^ 64)) with Int64.modulus. rewrite !toNat64.
  unfold Int64.neg. apply Int64.eqm_samerepr. exists 1%Z. lia.
Qed.

Local Abbreviation IAdd a b :=
  (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd) a b).
Local Abbreviation ISub a b :=
  (L.HSub_hSub_inst7 L.Int L.Int L.Int (L.instHSub_inst1 L.Int L.Int_instSub) a b).
Local Abbreviation IOne :=
  (L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero) (L.instOfNat (Lean.Nat_succ Lean.Nat_zero))).

(** * Constants and [valueOfBool] *)

Lemma uint64_of_ofInt (i : L.Int) :
  uint64_of_lean (L.UInt64_ofBitVec (L.BitVec_ofInt uint64_width i)) = Int64.repr (Z_of_lean i).
Proof.
  unfold uint64_of_lean. cbn [L.toBitVec0].
  change (Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.BitVec_ofInt uint64_width i))))
    with (bvn (L.BitVec_ofInt uint64_width i)).
  rewrite ofInt_val. change (Z.of_N (Lean.N_of_Nat uint64_width)) with 64%Z. apply repr64_mod_modulus.
Qed.

Lemma word64_zero_match : uint64_of_lean L.LeanCodegen_CompCert_V318_Concrete_Word64_zero = Int64.zero.
Proof.
  change L.LeanCodegen_CompCert_V318_Concrete_Word64_zero with
    (L.UInt64_ofBitVec (L.BitVec_ofInt uint64_width (L.Int_ofNat Lean.Nat_zero))).
  rewrite uint64_of_ofInt. reflexivity.
Qed.

Lemma bool_of_lean_not (b : L.Bool) : bool_of_lean (L.Bool_not b) = negb (bool_of_lean b).
Proof. destruct b; reflexivity. Qed.

Lemma bool_of_lean_or (a b : L.Bool) :
  bool_of_lean (L.Bool_or a b) = (bool_of_lean a || bool_of_lean b)%bool.
Proof. destruct a, b; reflexivity. Qed.

Theorem valueOfBool_match (b : L.Bool) :
  val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool b) = Val.of_bool (bool_of_lean b).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool. rewrite ite_decide, decide_bool_true.
  destruct (bool_of_lean b); cbn [val_of_lean]; rewrite ?uint32_of_one, ?uint32_of_zero; reflexivity.
Qed.

(** * Decisions on [Nat] and [BitVec] *)

Lemma bvn_inj (w : Lean.Nat) (x y : L.BitVec w) : bvn x = bvn y -> x = y.
Proof.
  destruct x as [[v h]], y as [[v' h']]. intros E.
  change (Lean.N_of_Nat v = Lean.N_of_Nat v') in E.
  apply (f_equal Lean.Nat_of_N) in E. rewrite !Nat_of_N_of_Nat in E. subst v'. reflexivity.
Qed.

Lemma decide_bitvec_eq (w : Lean.Nat) (x y : L.BitVec w) :
  bool_of_lean (L.Decidable_decide _ (L.instDecidableEqBitVec w x y)) = N.eqb (bvn x) (bvn y).
Proof.
  destruct (N.eqb_spec (bvn x) (bvn y)) as [e|ne].
  - apply bvn_inj in e. subst y. apply (decide_eq_true (L.instDecidableEqBitVec w)). reflexivity.
  - destruct (bool_of_lean (L.Decidable_decide _ (L.instDecidableEqBitVec w x y))) eqn:E; [|reflexivity].
    apply (decide_eq_true (L.instDecidableEqBitVec w)) in E. subst y. contradiction.
Qed.

Lemma decide_nat_lt (a b : Lean.Nat) :
  bool_of_lean (L.Decidable_decide _ (L.Nat_decLt a b)) = N.ltb (Lean.N_of_Nat a) (Lean.N_of_Nat b).
Proof.
  destruct (bool_of_lean (L.Decidable_decide _ (L.Nat_decLt a b))) eqn:E.
  - symmetry. apply N.ltb_lt. exact (Nat_lt_N _ _ (decide_true _ _ E)).
  - symmetry. apply N.ltb_ge. destruct (N.lt_ge_cases (Lean.N_of_Nat a) (Lean.N_of_Nat b)) as [lt|ge]; [|exact ge].
    destruct (decide_false _ _ E (N_Nat_lt _ _ lt)).
Qed.

Lemma decide_nat_le (a b : Lean.Nat) :
  bool_of_lean (L.Decidable_decide _ (L.Nat_decLe a b)) = N.leb (Lean.N_of_Nat a) (Lean.N_of_Nat b).
Proof.
  destruct (bool_of_lean (L.Decidable_decide _ (L.Nat_decLe a b))) eqn:E.
  - pose proof (decide_true _ _ E) as le. change (Lean.Nat_le a b) in le. apply Lean.Nat_le_nat_le' in le.
    symmetry. apply N.leb_le. unfold Lean.N_of_Nat. lia.
  - pose proof (decide_false _ _ E) as nle. symmetry. apply N.leb_gt.
    destruct (N.lt_ge_cases (Lean.N_of_Nat b) (Lean.N_of_Nat a)) as [lt|ge]; [exact lt|].
    assert (le : L.LE_le_inst1 Lean.Nat L.instLENat a b)
      by (change (Lean.Nat_le a b); apply Lean.nat_le_Nat_le; unfold Lean.N_of_Nat in ge; lia).
    destruct (nle le).
Qed.

(** The signed value of a [UInt32] and a [UInt64] through [BitVec.toInt]. *)
Lemma toInt32 (u : L.UInt32) :
  Z_of_lean (L.BitVec_toInt uint32_width (L.UInt32_toBitVec u)) = Int.signed (uint32_of_lean u).
Proof.
  rewrite toInt_val. unfold Int.signed. rewrite uint32_unsigned.
  pose proof (toNat32_lt u) as B. change (Lean.N_of_Nat (L.BitVec_toNat uint32_width (L.UInt32_toBitVec u)))
    with (bvn (L.UInt32_toBitVec u)) in B. widths.
  change Int.half_modulus with 2147483648%Z. change Int.modulus with 4294967296%Z.
  change (2 ^ Z.of_N 32)%Z with 4294967296%Z. change (2 ^ 32)%N with 4294967296%N in *.
  enough (E : forall a : N, (a < 4294967296)%N ->
    (if (2 * a <? 4294967296)%N then Z.of_N a else (Z.of_N a - 4294967296)%Z) =
    (if zlt (Z.of_N a) 2147483648 then Z.of_N a else (Z.of_N a - 4294967296)%Z)) by (apply E; exact B).
  intros a Ba. destruct (N.ltb_spec (2 * a) 4294967296), (zlt (Z.of_N a) 2147483648); lia.
Qed.

Lemma toInt64 (u : L.UInt64) :
  Z_of_lean (L.BitVec_toInt uint64_width (L.UInt64_toBitVec u)) = Int64.signed (uint64_of_lean u).
Proof.
  rewrite toInt_val. unfold Int64.signed. rewrite uint64_unsigned.
  pose proof (toNat64_lt u) as B. change (Lean.N_of_Nat (L.BitVec_toNat uint64_width (L.UInt64_toBitVec u)))
    with (bvn (L.UInt64_toBitVec u)) in B. widths.
  change Int64.half_modulus with 9223372036854775808%Z. change Int64.modulus with 18446744073709551616%Z.
  change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z. change (2 ^ 64)%N with 18446744073709551616%N in *.
  enough (E : forall a : N, (a < 18446744073709551616)%N ->
    (if (2 * a <? 18446744073709551616)%N then Z.of_N a else (Z.of_N a - 18446744073709551616)%Z) =
    (if zlt (Z.of_N a) 9223372036854775808 then Z.of_N a else (Z.of_N a - 18446744073709551616)%Z))
    by (apply E; exact B).
  intros a Ba. destruct (N.ltb_spec (2 * a) 18446744073709551616), (zlt (Z.of_N a) 9223372036854775808); lia.
Qed.

(** * [Word32] and [Word64] comparisons against [Int] and [Int64] *)

Lemma eqb_zeq (x y : N) : N.eqb x y = (if zeq (Z.of_N x) (Z.of_N y) then true else false).
Proof. destruct (N.eqb_spec x y), (zeq (Z.of_N x) (Z.of_N y)); first [reflexivity | exfalso; lia]. Qed.
Lemma ltb_zlt (x y : N) : N.ltb x y = (if zlt (Z.of_N x) (Z.of_N y) then true else false).
Proof. destruct (N.ltb_spec x y), (zlt (Z.of_N x) (Z.of_N y)); first [reflexivity | exfalso; lia]. Qed.
Lemma leb_zlt (x y : N) : N.leb x y = negb (if zlt (Z.of_N y) (Z.of_N x) then true else false).
Proof. destruct (N.leb_spec x y), (zlt (Z.of_N y) (Z.of_N x)); first [reflexivity | exfalso; lia]. Qed.
Lemma zleb_zlt (x y : Z) : Z.leb x y = negb (if zlt y x then true else false).
Proof. destruct (Z.leb_spec x y), (zlt y x); first [reflexivity | exfalso; lia]. Qed.

Theorem word32_equal_match (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_equal a b) = Int.eq (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_equal a b) with
    (L.Decidable_decide _ (L.instDecidableEqBitVec uint32_width (L.UInt32_toBitVec a) (L.UInt32_toBitVec b))).
  rewrite decide_bitvec_eq. unfold Int.eq. rewrite !uint32_unsigned. apply eqb_zeq.
Qed.

Theorem word32_unsignedLess_match (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_unsignedLess a b) =
  Int.ltu (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_unsignedLess a b) with
    (L.Decidable_decide _ (L.Nat_decLt (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a))
       (L.BitVec_toNat uint32_width (L.UInt32_toBitVec b)))).
  rewrite decide_nat_lt. unfold Int.ltu. rewrite <- !toNat32. apply ltb_zlt.
Qed.

Theorem word32_unsignedLessEqual_match (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_unsignedLessEqual a b) =
  negb (Int.ltu (uint32_of_lean b) (uint32_of_lean a)).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_unsignedLessEqual a b) with
    (L.Decidable_decide _ (L.Nat_decLe (L.BitVec_toNat uint32_width (L.UInt32_toBitVec a))
       (L.BitVec_toNat uint32_width (L.UInt32_toBitVec b)))).
  rewrite decide_nat_le. unfold Int.ltu. rewrite <- !toNat32. apply leb_zlt.
Qed.

Theorem word32_signedLess_match (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_signedLess a b) =
  Int.lt (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_signedLess a b) with
    (L.Decidable_decide _ (L.Int_decLt (L.BitVec_toInt uint32_width (L.UInt32_toBitVec a))
       (L.BitVec_toInt uint32_width (L.UInt32_toBitVec b)))).
  rewrite decide_lt, !toInt32. unfold Int.lt. rewrite <- zlt_ltb. reflexivity.
Qed.

Theorem word32_signedLessEqual_match (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_signedLessEqual a b) =
  negb (Int.lt (uint32_of_lean b) (uint32_of_lean a)).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word32_signedLessEqual a b) with
    (L.Decidable_decide _ (L.Int_decLe (L.BitVec_toInt uint32_width (L.UInt32_toBitVec a))
       (L.BitVec_toInt uint32_width (L.UInt32_toBitVec b)))).
  rewrite decide_le, !toInt32. unfold Int.lt. apply zleb_zlt.
Qed.

Theorem word64_equal_match (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_equal a b) = Int64.eq (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_equal a b) with
    (L.Decidable_decide _ (L.instDecidableEqBitVec uint64_width (L.UInt64_toBitVec a) (L.UInt64_toBitVec b))).
  rewrite decide_bitvec_eq. unfold Int64.eq. rewrite !uint64_unsigned. apply eqb_zeq.
Qed.

Theorem word64_unsignedLess_match (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_unsignedLess a b) =
  Int64.ltu (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_unsignedLess a b) with
    (L.Decidable_decide _ (L.Nat_decLt (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a))
       (L.BitVec_toNat uint64_width (L.UInt64_toBitVec b)))).
  rewrite decide_nat_lt. unfold Int64.ltu. rewrite <- !toNat64. apply ltb_zlt.
Qed.

Theorem word64_unsignedLessEqual_match (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_unsignedLessEqual a b) =
  negb (Int64.ltu (uint64_of_lean b) (uint64_of_lean a)).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_unsignedLessEqual a b) with
    (L.Decidable_decide _ (L.Nat_decLe (L.BitVec_toNat uint64_width (L.UInt64_toBitVec a))
       (L.BitVec_toNat uint64_width (L.UInt64_toBitVec b)))).
  rewrite decide_nat_le. unfold Int64.ltu. rewrite <- !toNat64. apply leb_zlt.
Qed.

Theorem word64_signedLess_match (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_signedLess a b) =
  Int64.lt (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_signedLess a b) with
    (L.Decidable_decide _ (L.Int_decLt (L.BitVec_toInt uint64_width (L.UInt64_toBitVec a))
       (L.BitVec_toInt uint64_width (L.UInt64_toBitVec b)))).
  rewrite decide_lt, !toInt64. unfold Int64.lt. rewrite <- zlt_ltb. reflexivity.
Qed.

Theorem word64_signedLessEqual_match (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_signedLessEqual a b) =
  negb (Int64.lt (uint64_of_lean b) (uint64_of_lean a)).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Word64_signedLessEqual a b) with
    (L.Decidable_decide _ (L.Int_decLe (L.BitVec_toInt uint64_width (L.UInt64_toBitVec a))
       (L.BitVec_toInt uint64_width (L.UInt64_toBitVec b)))).
  rewrite decide_le, !toInt64. unfold Int64.lt. apply zleb_zlt.
Qed.

(** * [compareWord32] and [compareWord64] against [Int.cmp(u)] and [Int64.cmp(u)] *)

Definition comparison_to_lean (c : comparison) : L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison :=
  match c with
  | Ceq => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_equal
  | Cne => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_notEqual
  | Clt => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_less
  | Cle => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_lessEqual
  | Cgt => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_greater
  | Cge => L.LeanCodegen_CompCert_V318_Concrete_Scalar_Comparison_greaterEqual
  end.

Theorem compareWord32_match (sg : signedness) (c : comparison) (a b : L.UInt32) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_compareWord32 (signedness_to_lean sg) (comparison_to_lean c) a b) =
  match sg with
  | Signed => Int.cmp c (uint32_of_lean a) (uint32_of_lean b)
  | Unsigned => Int.cmpu c (uint32_of_lean a) (uint32_of_lean b)
  end.
Proof.
  destruct sg, c; unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_compareWord32;
    cbn [signedness_to_lean comparison_to_lean]; scalar_red; cbn [Int.cmp Int.cmpu];
    rewrite ?bool_of_lean_not, ?word32_equal_match, ?word32_signedLess_match, ?word32_unsignedLess_match,
      ?word32_signedLessEqual_match, ?word32_unsignedLessEqual_match; reflexivity.
Qed.

Theorem compareWord64_match (sg : signedness) (c : comparison) (a b : L.UInt64) :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_compareWord64 (signedness_to_lean sg) (comparison_to_lean c) a b) =
  match sg with
  | Signed => Int64.cmp c (uint64_of_lean a) (uint64_of_lean b)
  | Unsigned => Int64.cmpu c (uint64_of_lean a) (uint64_of_lean b)
  end.
Proof.
  destruct sg, c; unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_compareWord64;
    cbn [signedness_to_lean comparison_to_lean]; scalar_red; cbn [Int64.cmp Int64.cmpu];
    rewrite ?bool_of_lean_not, ?word64_equal_match, ?word64_signedLess_match, ?word64_unsignedLess_match,
      ?word64_signedLessEqual_match, ?word64_unsignedLessEqual_match; reflexivity.
Qed.

(** * [boolValue] against [bool_val] *)

Lemma ptrofs_unsigned_of_int64 (x : int64) : Ptrofs.unsigned (Ptrofs.of_int64 x) = Int64.unsigned x.
Proof.
  unfold Ptrofs.of_int64. apply Ptrofs.unsigned_repr.
  unfold Ptrofs.max_unsigned. rewrite Ptrofs.modulus_eq64 by reflexivity.
  pose proof (Int64.unsigned_range_2 x) as R. unfold Int64.max_unsigned in R. lia.
Qed.

(** [Context.weakValidPointer] of [Memory.scalarContext] is [Mem.weak_valid_pointer]. *)
Theorem weakValidPointer_match c s m b o : mem_match s m ->
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_Context_weakValidPointer _
     (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) s b o) =
  Mem.weak_valid_pointer m (positive_of_lean b) (Ptrofs.unsigned (Ptrofs.of_int64 (uint64_of_lean o))).
Proof.
  intros M. unfold Mem.weak_valid_pointer. rewrite ptrofs_unsigned_of_int64, <- uint64_toNat_match.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_Context_weakValidPointer _ _ s b o) with
    (L.Bool_or (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validPointer s b (L.Int_ofNat (L.UInt64_toNat o)))
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validPointer s b
          (ISub (L.Int_ofNat (L.UInt64_toNat o)) IOne))).
  rewrite bool_of_lean_or, !(validPointer_match s m _ _ M), Z_of_lean_sub. reflexivity.
Qed.

Theorem boolValue_match c s m (v : LValue) (t : type) :
  mem_match s m -> classify_bool t <> bool_case_f -> classify_bool t <> bool_case_s ->
  option_of_lean bool_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) v (type_to_lean t) s) =
  bool_val (val_of_lean v) t m.
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue, bool_val.
  rewrite classifyBool_eq. destruct (classify_bool t); intros nf ns; try congruence;
    destruct v; scalar_red; cbn [bool_case_to_lean val_of_lean option_of_lean]; try reflexivity.
  - rewrite bool_of_lean_not, word32_equal_match, uint32_of_zero. reflexivity.
  - rewrite bool_of_lean_not, word64_equal_match, word64_zero_match. reflexivity.
  - rewrite ite_decide, decide_bool_true, (weakValidPointer_match c s m _ _ M). cbn [negb Archi.ptr64].
    destruct (Mem.weak_valid_pointer _ _ _); reflexivity.
Qed.

(** * [notBool] and [negative] against [sem_notbool] and [sem_neg] *)

Theorem notBool_match c s m (v : LValue) (t : type) :
  mem_match s m -> classify_bool t <> bool_case_f -> classify_bool t <> bool_case_s ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_notBool _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) v (type_to_lean t) s) =
  sem_notbool (val_of_lean v) t m.
Proof.
  intros M nf ns. unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_notBool, sem_notbool.
  rewrite <- (boolValue_match c s m v t M nf ns).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue _ _ v (type_to_lean t) s) as [|b].
  - reflexivity.
  - change (option_of_lean val_of_lean (L.Option_some_inst1 _
      (L.LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool (L.Bool_not b))) =
      option_map (fun b0 => Val.of_bool (negb b0)) (Some (bool_of_lean b))).
    cbn [option_of_lean option_map]. rewrite valueOfBool_match, bool_of_lean_not. reflexivity.
Qed.

Theorem negative_match (v : LValue) (t : type) :
  classify_neg t <> neg_case_f -> classify_neg t <> neg_case_s ->
  option_of_lean val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_negative v (type_to_lean t)) =
  sem_neg (val_of_lean v) t.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_negative, sem_neg.
  rewrite classifyNegative_eq. destruct (classify_neg t); intros nf ns; try congruence;
    destruct v; scalar_red; cbn [neg_case_to_lean val_of_lean option_of_lean]; try reflexivity.
  - rewrite word32_neg_match. reflexivity.
  - rewrite word64_neg_match. reflexivity.
Qed.

(** * [evaluateWord32] and [evaluateWord64] against the [sem_binarith] callbacks *)

(** The binary operators the Lean code generator emits on [int] and
    [long] operands, other than [Odiv], [Omod], the bitwise operators and
    the shifts. *)
Definition word_operation (op : binary_operation) : bool :=
  match op with
  | Oadd | Osub | Omul | Oeq | One | Olt | Ogt | Ole | Oge => true
  | _ => false
  end.

Definition word_comparison (op : binary_operation) : option comparison :=
  match op with
  | Oeq => Some Ceq | One => Some Cne | Olt => Some Clt | Ogt => Some Cgt | Ole => Some Cle | Oge => Some Cge
  | _ => None
  end.

(** The [int] callback of [sem_add], [sem_sub], [sem_mul] and [sem_cmp]
    ([add_default], [sub_default], [cmp_default]). *)
Definition binarith_int (op : binary_operation) (sg : signedness) (n1 n2 : int) : option val :=
  match op with
  | Oadd => Some (Vint (Int.add n1 n2))
  | Osub => Some (Vint (Int.sub n1 n2))
  | Omul => Some (Vint (Int.mul n1 n2))
  | _ =>
      match word_comparison op with
      | Some c => Some (Val.of_bool (match sg with Signed => Int.cmp c n1 n2 | Unsigned => Int.cmpu c n1 n2 end))
      | None => None
      end
  end.

(** The [long] callback of the same functions. *)
Definition binarith_long (op : binary_operation) (sg : signedness) (n1 n2 : int64) : option val :=
  match op with
  | Oadd => Some (Vlong (Int64.add n1 n2))
  | Osub => Some (Vlong (Int64.sub n1 n2))
  | Omul => Some (Vlong (Int64.mul n1 n2))
  | _ =>
      match word_comparison op with
      | Some c => Some (Val.of_bool (match sg with Signed => Int64.cmp c n1 n2 | Unsigned => Int64.cmpu c n1 n2 end))
      | None => None
      end
  end.

Lemma option_of_lean_map_some {A B C} (f : A -> B) (g : B -> C) (x : A) :
  option_of_lean g (L.Option_map_inst3 A B f (L.Option_some_inst1 A x)) = Some (g (f x)).
Proof. reflexivity. Qed.

Ltac compare_word lemma :=
  first [ rewrite (lemma _ Ceq) | rewrite (lemma _ Cne) | rewrite (lemma _ Clt)
        | rewrite (lemma _ Cle) | rewrite (lemma _ Cgt) | rewrite (lemma _ Cge) ].

Theorem evaluateWord32_match (op : binary_operation) (sg : signedness) (a b : L.UInt32) :
  word_operation op = true ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean op)
       (signedness_to_lean sg) a b) =
  binarith_int op sg (uint32_of_lean a) (uint32_of_lean b).
Proof.
  intros W. destruct op; try discriminate W;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32,
      L.LeanCodegen_CompCert_V318_Concrete_Scalar_comparisonOfOperation;
    cbn [binary_operation_to_lean]; scalar_red; rewrite ?option_of_lean_map_some;
    cbn [option_of_lean val_of_lean binarith_int word_comparison];
    rewrite ?word32_add_match, ?word32_sub_match, ?word32_mul_match; try reflexivity;
    rewrite valueOfBool_match; compare_word compareWord32_match; reflexivity.
Qed.

Theorem evaluateWord64_match (op : binary_operation) (sg : signedness) (a b : L.UInt64) :
  word_operation op = true ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean op)
       (signedness_to_lean sg) a b) =
  binarith_long op sg (uint64_of_lean a) (uint64_of_lean b).
Proof.
  intros W. destruct op; try discriminate W;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64,
      L.LeanCodegen_CompCert_V318_Concrete_Scalar_comparisonOfOperation;
    cbn [binary_operation_to_lean]; scalar_red; rewrite ?option_of_lean_map_some;
    cbn [option_of_lean val_of_lean binarith_long word_comparison];
    rewrite ?word64_add_match, ?word64_sub_match, ?word64_mul_match; try reflexivity;
    rewrite valueOfBool_match; compare_word compareWord64_match; reflexivity.
Qed.

(** * [cast] against [sem_cast], outside the float conversions

    [Word32.cast], [Word32.toLong] and [Word64.toInt] against CompCert's
    [cast_int_int], [cast_int_long] and the [cast_case_l2i] branch, then
    [Scalar.cast] against [sem_cast] for every classification that does not
    convert a value from or to a float or single ([cast_float_free]); the
    identity casts of a [float] and of a [single] are included. *)

Lemma word32_cast_match (sz : intsize) (sg : signedness) (u : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_cast (intsize_to_lean sz) (signedness_to_lean sg) u) =
  cast_int_int sz sg (uint32_of_lean u).
Proof.
  destruct sz, sg; cbn [intsize_to_lean signedness_to_lean cast_int_int];
    [apply cast_i8_signed_match | apply cast_i8_unsigned_match | apply cast_i16_signed_match
    | apply cast_i16_unsigned_match | reflexivity | reflexivity | |];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_cast; scalar_red;
    rewrite ite_decide, decide_bool_true, word32_equal_match, uint32_of_zero;
    (destruct (Int.eq _ _); [exact uint32_of_zero | exact uint32_of_one]).
Qed.

(** [ofInt_val] and the [setWidth] lemmas with [BitVec.toNat] left folded:
    on the 64-bit goals below a [change] to [bvn] does not finish, while these
    rewrite directly. *)
Lemma toNat_ofInt_val (n : Lean.Nat) (i : L.Int) :
  Z.of_N (Lean.N_of_Nat (L.BitVec_toNat n (L.BitVec_ofInt n i))) = (Z_of_lean i mod 2 ^ Z.of_N (Lean.N_of_Nat n))%Z.
Proof. exact (ofInt_val n i). Qed.

Lemma toNat_setWidth_ge_val (w v : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat w <= Lean.N_of_Nat v)%N ->
  Lean.N_of_Nat (L.BitVec_toNat v (L.BitVec_setWidth w v x)) = bvn x.
Proof. exact (setWidth_ge_val w v x). Qed.

Lemma word32_toLong_match (sg : signedness) (u : L.UInt32) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_toLong (signedness_to_lean sg) u) =
  cast_int_long sg (uint32_of_lean u).
Proof.
  destruct sg; cbn [signedness_to_lean cast_int_long];
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_toLong;
  scalar_red;
  unfold uint64_of_lean, uint32_of_lean.
  all: change (Lean.val _ (L.toFin _ (L.toBitVec0 (L.UInt64_ofBitVec ?b)))) with (L.BitVec_toNat _ b).
  all: change (Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.toBitVec u)))) with (bvn (L.UInt32_toBitVec u)).
  - unfold L.BitVec_signExtend. rewrite toNat_ofInt_val, toInt_val. numerals.
    pose proof (bvn_lt _ (L.UInt32_toBitVec u)) as B. numerals.
    set (a := bvn (L.UInt32_toBitVec u)) in *.
    assert (B' : (0 <= Z.of_N a < 4294967296)%Z)
      by (split; [lia | change 4294967296%Z with (Z.of_N (2 ^ 32)); apply N2Z.inj_lt; exact B]).
    unfold Int.signed. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
    change (Z.of_N 32) with 32%Z; change (Z.of_N 64) with 64%Z.
    assert (E : (if (2 * a <? 2 ^ 32)%N then Z.of_N a else (Z.of_N a - 2 ^ 32)%Z) =
      (if zlt (Z.of_N a) Int.half_modulus then Z.of_N a else Z.of_N a - Int.modulus)).
    { change (2 ^ 32)%N with 4294967296%N. change Int.half_modulus with 2147483648%Z.
      change Int.modulus with 4294967296%Z.
      destruct (N.ltb_spec (2 * a) 4294967296), (zlt (Z.of_N a) 2147483648); lia. }
    rewrite E. apply Int64.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int64.modulus Int64.modulus_pos).
  - unfold L.BitVec_zeroExtend. rewrite toNat_setWidth_ge_val by (apply N.leb_le; reflexivity).
    pose proof (bvn_lt _ (L.UInt32_toBitVec u)) as B.
    set (a := bvn (L.UInt32_toBitVec u)) in *.
    assert (B' : (0 <= Z.of_N a < 4294967296)%Z)
      by (split; [lia | change 4294967296%Z with (Z.of_N (2 ^ 32)); apply N2Z.inj_lt; exact B]).
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia). reflexivity.
Qed.

Lemma toNat_setWidth_lt_val (w v : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat v < Lean.N_of_Nat w)%N ->
  Lean.N_of_Nat (L.BitVec_toNat v (L.BitVec_setWidth w v x)) = (bvn x mod 2 ^ Lean.N_of_Nat v)%N.
Proof. exact (setWidth_lt_val w v x). Qed.

Lemma word64_lowWord_match (w : L.UInt64) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_lowWord w) =
  Int.repr (Int64.unsigned (uint64_of_lean w)).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_lowWord, L.BitVec_truncate, uint32_of_lean, uint64_of_lean.
  change (Lean.val _ (L.toFin _ (L.toBitVec (L.UInt32_ofBitVec ?b)))) with (L.BitVec_toNat _ b).
  rewrite toNat_setWidth_lt_val by reflexivity. numerals.
  change (Lean.N_of_Nat (Lean.val _ (L.toFin _ (L.toBitVec0 w)))) with (bvn (L.UInt64_toBitVec w)).
  pose proof (bvn_lt _ (L.UInt64_toBitVec w)) as B. numerals.
  set (a := bvn (L.UInt64_toBitVec w)) in *.
  assert (B' : (0 <= Z.of_N a < 18446744073709551616)%Z)
    by (split; [lia | change 18446744073709551616%Z with (Z.of_N (2 ^ 64)); apply N2Z.inj_lt; exact B]).
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615%Z; lia).
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 32)) with Int.modulus.
  apply Int.eqm_samerepr, Zbits.eqmod_sym, (Zbits.eqmod_mod Int.modulus Int.modulus_pos).
Qed.

Lemma word64_toInt_match (sz : intsize) (sg : signedness) (w : L.UInt64) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_toInt (intsize_to_lean sz) (signedness_to_lean sg) w) =
  cast_int_int sz sg (Int.repr (Int64.unsigned (uint64_of_lean w))).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_toInt.
  rewrite word32_cast_match, word64_lowWord_match. reflexivity.
Qed.

(** [cast_float_free c]: the cast [c] converts no value from or to a
    [float] or [single]: [c] is none of the 12 conversions [s2f], [f2s],
    [i2f], [i2s], [f2i], [s2i], [f2bool], [s2bool], [l2f], [l2s], [f2l]
    and [s2l].  The identity casts [f2f] and [s2s] (from a [float] to a
    [float], a [single] to a [single]) are float free: [Scalar.cast] and
    [sem_cast] both return the value unchanged. *)
Definition cast_float_free (c : classify_cast_cases) : Prop :=
  match c with
  | cast_case_s2f | cast_case_f2s
  | cast_case_i2f _ | cast_case_i2s _ | cast_case_f2i _ _ | cast_case_s2i _ _
  | cast_case_f2bool | cast_case_s2bool
  | cast_case_l2f _ | cast_case_l2s _ | cast_case_f2l _ | cast_case_s2l _ => False
  | _ => True
  end.

Theorem cast_match c s m (v : LValue) (t1 t2 : type) :
  mem_match s m -> cast_float_free (classify_cast t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) v (type_to_lean t1) (type_to_lean t2) s) =
  sem_cast (val_of_lean v) t1 t2 m.
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast, sem_cast.
  rewrite classifyCast_eq. destruct (classify_cast t1 t2); cbn [cast_float_free]; intros F;
    try contradiction; destruct v; scalar_red; cbn [cast_case_to_lean val_of_lean option_of_lean Archi.ptr64 negb];
    try reflexivity.
  - rewrite word32_cast_match. reflexivity.
  - rewrite word32_toLong_match. reflexivity.
  - rewrite word64_toInt_match. reflexivity.
  - rewrite valueOfBool_match, bool_of_lean_not, word32_equal_match, uint32_of_zero.
    destruct (Int.eq _ _); reflexivity.
  - rewrite valueOfBool_match, bool_of_lean_not, word64_equal_match, word64_zero_match.
    destruct (Int64.eq _ _); reflexivity.
  - rewrite ite_decide, decide_bool_true, (weakValidPointer_match c s m _ _ M).
    destruct (Mem.weak_valid_pointer _ _ _); cbn [option_of_lean]; rewrite ?valueOfBool_match; reflexivity.
  - rewrite ite_decide. destruct (ident_eq id1 id2) as [<-|ne].
    + rewrite (proj2 (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive _ _) eq_refl).
      reflexivity.
    + destruct (bool_of_lean (L.Decidable_decide _ _)) eqn:E; [|reflexivity].
      apply (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive) in E.
      apply (f_equal positive_of_lean) in E. rewrite !positive_of_to in E. contradiction.
  - rewrite ite_decide. destruct (ident_eq id1 id2) as [<-|ne].
    + rewrite (proj2 (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive _ _) eq_refl).
      reflexivity.
    + destruct (bool_of_lean (L.Decidable_decide _ _)) eqn:E; [|reflexivity].
      apply (decide_eq_true L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive) in E.
      apply (f_equal positive_of_lean) in E. rewrite !positive_of_to in E. contradiction.
Qed.

(** * [binary] against [sem_binary_operation] on [int] and [long] operands

    When [classify_binarith] selects [int] or [long] ([binarith_word]),
    neither operand is a float or a pointer: the casts to the common type
    are covered by [cast_match], [classify_add], [classify_sub] and
    [classify_cmp] select their default case, and [Scalar.binary] equals
    [sem_binary_operation] for the operators of [word_operation]. *)

Definition binarith_word (c : binarith_cases) : Prop :=
  match c with bin_case_i _ | bin_case_l _ => True | _ => False end.

Lemma binarith_word_float_free t1 t2 :
  binarith_word (classify_binarith t1 t2) ->
  cast_float_free (classify_cast t1 (binarith_type (classify_binarith t1 t2))) /\
  cast_float_free (classify_cast t2 (binarith_type (classify_binarith t1 t2))).
Proof. destruct t1, t2; split_types; cbn; tauto. Qed.

Theorem binaryArithmetic_match c s m op sf ss (v1 v2 : LValue) t1 t2 :
  mem_match s m -> word_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binarith (binarith_int op) (binarith_long op) sf ss (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W B. destruct (binarith_word_float_free t1 t2 B) as [F1 F2].
  pose proof (cast_match c s m v1 t1 _ M F1) as C1.
  pose proof (cast_match c s m v2 t2 _ M F2) as C2.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic, sem_binarith.
  lazy zeta. rewrite classifyBinaryArithmetic_eq, binaryArithmeticType_eq, <- C1, <- C2.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v1 _ _ s) as [|x1]; [reflexivity|].
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v2 _ _ s) as [|x2];
    cbn [option_of_lean]; [scalar_red; reflexivity|].
  destruct (classify_binarith t1 t2); cbn in B; try contradiction; cbn [binarith_case_to_lean].
  all: destruct x1, x2; cbn [val_of_lean]; scalar_red;
    lazy beta iota zeta delta [L.Option_inst1_recl L.LeanCodegen_CompCert_V318_Concrete_Value_recl
      L.LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_recl]; scalar_red.
  all: lazymatch goal with
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 _ _ _ _) = _ =>
        exact (evaluateWord32_match _ _ _ _ W)
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 _ _ _ _) = _ =>
        exact (evaluateWord64_match _ _ _ _ W)
    | |- _ => reflexivity
    end.
Qed.

Lemma binarith_word_default t1 t2 :
  binarith_word (classify_binarith t1 t2) ->
  classify_add t1 t2 = add_default /\ classify_sub t1 t2 = sub_default /\ classify_cmp t1 t2 = cmp_default.
Proof. destruct t1, t2; split_types; cbn; intros B; try contradiction; auto. Qed.

Theorem binary_word_match c ce s m op (v1 v2 : LValue) t1 t2 :
  mem_match s m -> word_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce op (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W B. destruct (binarith_word_default t1 t2 B) as (A & S & C).
  destruct op; try discriminate W; cbn [sem_binary_operation binary_operation_to_lean];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red.
  all: try unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_comparisonOfOperation;
    lazy beta iota zeta delta [L.Option_casesOn_inst2 L.Option_inst1_recl]; scalar_red.
  4-9: unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_compare, sem_cmp;
    rewrite classifyCompare_eq, C; cbn [cmp_case_to_lean]; scalar_red.
  - unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_add, sem_add.
    rewrite classifyAdd_eq, A. cbn [add_case_to_lean]. scalar_red.
    exact (binaryArithmetic_match c s m Oadd _ _ v1 v2 t1 t2 M W B).
  - unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_subtract, sem_sub.
    rewrite classifySubtract_eq, S. cbn [sub_case_to_lean]. scalar_red.
    exact (binaryArithmetic_match c s m Osub _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Omul _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Oeq _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m One _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Olt _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Ogt _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Ole _ _ v1 v2 t1 t2 M W B).
  - exact (binaryArithmetic_match c s m Oge _ _ v1 v2 t1 t2 M W B).
Qed.

(** * Unsigned [Odiv] and [Omod] on [int] and [long] operands

    [evaluateWord32] and [evaluateWord64] at [Unsigned] against the unsigned
    callbacks of [sem_div] and [sem_mod], including the zero-divisor check,
    then [Scalar.binary] against [sem_binary_operation] for [Odiv] and [Omod]
    when [classify_binarith] selects unsigned [int] or [long].  The signed
    cases, with the [minSigned] check, are in the last section
    ([binary_division_match]). *)

Lemma option_map_some {A B} (f : A -> B) (x : A) :
  L.Option_map_inst3 A B f (L.Option_some_inst1 A x) = L.Option_some_inst1 B (f x).
Proof. reflexivity. Qed.

Lemma bvn_zero (w : Lean.Nat) : bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_zero w) = 0%N.
Proof.
  apply N2Z.inj. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_zero,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_repr.
  rewrite toNat_ofInt_val. apply Zmod_0_l.
Qed.

Lemma bvn_udiv (w : Lean.Nat) (x y : L.BitVec w) : bvn y <> 0%N ->
  bvn (L.BitVec_udiv w x y) = (bvn x / bvn y)%N.
Proof. intros h. exact (N_of_Nat_hdiv _ _ h). Qed.

Lemma bvn_umod (w : Lean.Nat) (x y : L.BitVec w) : bvn y <> 0%N ->
  bvn (L.BitVec_umod w x y) = (bvn x mod bvn y)%N.
Proof. intros h. exact (N_of_Nat_hmod _ _ h). Qed.

Lemma uint32_of_bits (x : L.BitVec uint32_width) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits x) = Int.repr (Z.of_N (bvn x)).
Proof. reflexivity. Qed.

Lemma uint64_of_bits (x : L.BitVec uint64_width) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_ofBits x) = Int64.repr (Z.of_N (bvn x)).
Proof. reflexivity. Qed.

Theorem word32_divu_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Odiv)
       (signedness_to_lean Unsigned) a b) =
  (if Int.eq (uint32_of_lean b) Int.zero then None
   else Some (Vint (Int.divu (uint32_of_lean a) (uint32_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Odiv)
       (signedness_to_lean Unsigned) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv__q uint32_width
           (L.UInt32_toBitVec a) (L.UInt32_toBitVec b)))).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv__q.
  rewrite ite_decide, decide_bitvec_eq, bvn_zero, eqb_zeq.
  unfold Int.eq. rewrite <- toNat32. change (Int.unsigned Int.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv.
  rewrite uint32_of_bits, bvn_udiv by (unfold bvn; lia). unfold Int.divu, bvn. rewrite N2Z.inj_div, !toNat32.
  reflexivity.
Qed.

Theorem word32_modu_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Omod)
       (signedness_to_lean Unsigned) a b) =
  (if Int.eq (uint32_of_lean b) Int.zero then None
   else Some (Vint (Int.modu (uint32_of_lean a) (uint32_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Omod)
       (signedness_to_lean Unsigned) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem__q uint32_width
           (L.UInt32_toBitVec a) (L.UInt32_toBitVec b)))).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem__q.
  rewrite ite_decide, decide_bitvec_eq, bvn_zero, eqb_zeq.
  unfold Int.eq. rewrite <- toNat32. change (Int.unsigned Int.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem.
  rewrite uint32_of_bits, bvn_umod by (unfold bvn; lia). unfold Int.modu, bvn. rewrite N2Z.inj_mod, !toNat32.
  reflexivity.
Qed.

Theorem word64_divu_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Odiv)
       (signedness_to_lean Unsigned) a b) =
  (if Int64.eq (uint64_of_lean b) Int64.zero then None
   else Some (Vlong (Int64.divu (uint64_of_lean a) (uint64_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Odiv)
       (signedness_to_lean Unsigned) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word64_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv__q uint64_width
           (L.UInt64_toBitVec a) (L.UInt64_toBitVec b)))).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv__q.
  rewrite ite_decide, decide_bitvec_eq, bvn_zero, eqb_zeq.
  unfold Int64.eq. rewrite <- toNat64. change (Int64.unsigned Int64.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedDiv.
  rewrite uint64_of_bits, bvn_udiv by (unfold bvn; lia). unfold Int64.divu, bvn. rewrite N2Z.inj_div, !toNat64.
  reflexivity.
Qed.

Theorem word64_modu_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Omod)
       (signedness_to_lean Unsigned) a b) =
  (if Int64.eq (uint64_of_lean b) Int64.zero then None
   else Some (Vlong (Int64.modu (uint64_of_lean a) (uint64_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Omod)
       (signedness_to_lean Unsigned) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word64_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem__q uint64_width
           (L.UInt64_toBitVec a) (L.UInt64_toBitVec b)))).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem__q.
  rewrite ite_decide, decide_bitvec_eq, bvn_zero, eqb_zeq.
  unfold Int64.eq. rewrite <- toNat64. change (Int64.unsigned Int64.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedRem.
  rewrite uint64_of_bits, bvn_umod by (unfold bvn; lia). unfold Int64.modu, bvn. rewrite N2Z.inj_mod, !toNat64.
  reflexivity.
Qed.

(** [binaryArithmetic] against [sem_binarith] when [classify_binarith]
    selects unsigned [int] or [long] ([binarith_unsigned]), for any
    callbacks the [evaluateWord32] and [evaluateWord64] callbacks agree with
    at [Unsigned]. *)
Definition binarith_unsigned (c : binarith_cases) : Prop :=
  match c with bin_case_i Unsigned | bin_case_l Unsigned => True | _ => False end.

Lemma binarith_unsigned_word c : binarith_unsigned c -> binarith_word c.
Proof. destruct c as [[|]|[|]| | |]; cbn; tauto. Qed.

Theorem binaryArithmetic_unsigned_match c s m op fi fl sf ss (v1 v2 : LValue) t1 t2 :
  mem_match s m -> binarith_unsigned (classify_binarith t1 t2) ->
  (forall a b, option_of_lean val_of_lean
     (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean op)
        (signedness_to_lean Unsigned) a b) = fi Unsigned (uint32_of_lean a) (uint32_of_lean b)) ->
  (forall a b, option_of_lean val_of_lean
     (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean op)
        (signedness_to_lean Unsigned) a b) = fl Unsigned (uint64_of_lean a) (uint64_of_lean b)) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binarith fi fl sf ss (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M U H32 H64. destruct (binarith_word_float_free t1 t2 (binarith_unsigned_word _ U)) as [F1 F2].
  pose proof (cast_match c s m v1 t1 _ M F1) as C1.
  pose proof (cast_match c s m v2 t2 _ M F2) as C2.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic, sem_binarith.
  lazy zeta. rewrite classifyBinaryArithmetic_eq, binaryArithmeticType_eq, <- C1, <- C2.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v1 _ _ s) as [|x1]; [reflexivity|].
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v2 _ _ s) as [|x2];
    cbn [option_of_lean]; [scalar_red; reflexivity|].
  destruct (classify_binarith t1 t2) as [[|]|[|]| | |]; cbn in U; try contradiction; cbn [binarith_case_to_lean].
  all: destruct x1, x2; cbn [val_of_lean]; scalar_red;
    lazy beta iota zeta delta [L.Option_inst1_recl L.LeanCodegen_CompCert_V318_Concrete_Value_recl
      L.LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_recl]; scalar_red.
  all: lazymatch goal with
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 _ _ _ _) = _ =>
        exact (H32 _ _)
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 _ _ _ _) = _ =>
        exact (H64 _ _)
    | |- _ => reflexivity
    end.
Qed.

Definition word_division (op : binary_operation) : bool :=
  match op with Odiv | Omod => true | _ => false end.

Theorem binary_unsigned_division_match c ce s m op (v1 v2 : LValue) t1 t2 :
  mem_match s m -> word_division op = true -> binarith_unsigned (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce op (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W U. destruct op; try discriminate W; cbn [sem_binary_operation];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; cbn [binary_operation_to_lean]; scalar_red.
  - unfold sem_div. exact (binaryArithmetic_unsigned_match c s m Odiv _ _ _ _ v1 v2 t1 t2 M U
      word32_divu_match word64_divu_match).
  - unfold sem_mod. exact (binaryArithmetic_unsigned_match c s m Omod _ _ _ _ v1 v2 t1 t2 M U
      word32_modu_match word64_modu_match).
Qed.

(** * [Oshl] against [sem_shl]

    The four shift cases of [classify_shift] ([int] or [long] on each
    side): [Word32.shiftLeft], [Word32.shiftLeftLong], [Word64.shiftLeftInt]
    and [Word64.shiftLeft] against the [Int.shl] and [Int64.shl] callbacks
    of [sem_shift], including the range check on the shift amount, then
    [Scalar.binary] against [sem_binary_operation] for [Oshl] on every pair
    of operand types.  [Oshr] is in the next section. *)
Local Abbreviation NShl a s :=
  (L.HShiftLeft_hShiftLeft_inst7 Lean.Nat Lean.Nat Lean.Nat
     (L.instHShiftLeftOfShiftLeft_inst1 Lean.Nat L.Nat_instShiftLeft) a s).
Lemma N_of_Nat_shiftLeft (a s : Lean.Nat) :
  Lean.N_of_Nat (NShl a s) = (Lean.N_of_Nat a * 2 ^ Lean.N_of_Nat s)%N.
Proof.
  revert a. induction s as [|s IH]; intros a.
  - change (Lean.N_of_Nat (NShl a Lean.Nat_zero)) with (Lean.N_of_Nat a).
    change (Lean.N_of_Nat Lean.Nat_zero) with 0%N. lia.
  - change (NShl a (Lean.Nat_succ s)) with
      (NShl (NMul (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
         (L.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)))) a) s).
    rewrite IH, N_of_Nat_hmul. numerals.
    change (Lean.N_of_Nat (Lean.Nat_succ s)) with (N.of_nat (S (Lean.nat_of_Nat s))).
    rewrite Nat2N.inj_succ. change (N.of_nat (Lean.nat_of_Nat s)) with (Lean.N_of_Nat s).
    rewrite N.pow_succ_r'. ring.
Qed.

Lemma bvn_shiftLeft (w : Lean.Nat) (x : L.BitVec w) (n : Lean.Nat) :
  bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft w x n) =
  ((bvn x * 2 ^ Lean.N_of_Nat n) mod 2 ^ Lean.N_of_Nat w)%N.
Proof.
  unfold bvn.
  change (L.BitVec_toNat w (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft w x n)) with
    (Lean.val _ (L.toFin _ (L.BitVec_ofNat w (NShl (L.BitVec_toNat w x) n)))).
  rewrite bitvec_ofNat_val, N_of_Nat_shiftLeft. reflexivity.
Qed.

Theorem word32_shiftLeft_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeft a b)) =
  (if Int.ltu (uint32_of_lean b) Int.iwordsize
   then Some (Vint (Int.shl (uint32_of_lean a) (uint32_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeft,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int.iwordsize) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits, bvn_shiftLeft. numerals.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 32)) with (2 ^ 32)%Z. rewrite repr_mod_modulus.
  unfold Int.shl. rewrite Z.shiftl_mul_pow2 by apply Int.unsigned_range.
  rewrite N2Z.inj_mul, N2Z.inj_pow. unfold bvn. rewrite !toNat32. reflexivity.
Qed.

Theorem word64_shiftLeft_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeft a b)) =
  (if Int64.ltu (uint64_of_lean b) Int64.iwordsize
   then Some (Vlong (Int64.shl (uint64_of_lean a) (uint64_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeft,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned Int64.iwordsize) with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits, bvn_shiftLeft. numerals.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 64)) with (2 ^ 64)%Z. rewrite repr64_mod_modulus.
  unfold Int64.shl. rewrite Z.shiftl_mul_pow2 by apply Int64.unsigned_range.
  rewrite N2Z.inj_mul, N2Z.inj_pow. unfold bvn. rewrite !toNat64. reflexivity.
Qed.

Theorem word32_shiftLeftLong_match (a : L.UInt32) (b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeftLong a b)) =
  (if Int64.ltu (uint64_of_lean b) (Int64.repr 32)
   then Some (Vint (Int.shl (uint32_of_lean a) (Int64.loword (uint64_of_lean b)))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeftLong,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt64_toNat.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned (Int64.repr 32)) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits, bvn_shiftLeft. numerals.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 32)) with (2 ^ 32)%Z. rewrite repr_mod_modulus.
  unfold Int.shl, Int64.loword.
  rewrite (Int.unsigned_repr (Int64.unsigned _))
    by (pose proof (Int64.unsigned_range (uint64_of_lean b)); change Int.max_unsigned with 4294967295%Z; lia).
  rewrite Z.shiftl_mul_pow2 by apply Int64.unsigned_range.
  rewrite N2Z.inj_mul, N2Z.inj_pow. unfold bvn. rewrite toNat32, toNat64. reflexivity.
Qed.

Theorem word64_shiftLeftInt_match (a : L.UInt64) (b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeftInt a b)) =
  (if Int.ltu (uint32_of_lean b) Int64.iwordsize'
   then Some (Vlong (Int64.shl (uint64_of_lean a) (Int64.repr (Int.unsigned (uint32_of_lean b))))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeftInt,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftLeft__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt32_toNat.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int64.iwordsize') with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits, bvn_shiftLeft. numerals.
  rewrite N2Z.inj_mod. change (Z.of_N (2 ^ 64)) with (2 ^ 64)%Z. rewrite repr64_mod_modulus.
  unfold Int64.shl.
  rewrite (Int64.unsigned_repr (Int.unsigned _))
    by (pose proof (Int.unsigned_range (uint32_of_lean b)); change Int64.max_unsigned with 18446744073709551615%Z;
        change Int.modulus with 4294967296%Z in H; lia).
  rewrite Z.shiftl_mul_pow2 by apply Int.unsigned_range.
  rewrite N2Z.inj_mul, N2Z.inj_pow. unfold bvn. rewrite toNat64, toNat32. reflexivity.
Qed.

Theorem binary_shiftLeft_match c ce s m (v1 v2 : LValue) t1 t2 :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean Oshl)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce Oshl (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  cbn [sem_binary_operation binary_operation_to_lean].
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_shift, sem_shl, sem_shift.
  rewrite classifyShift_eq.
  destruct (classify_shift t1 t2); cbn [shift_case_to_lean]; scalar_red.
  all: destruct v1, v2; scalar_red; cbn [val_of_lean option_of_lean]; try reflexivity.
  all: lazymatch goal with
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeft ?a ?b] =>
        exact (word32_shiftLeft_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeft ?a ?b] =>
        exact (word64_shiftLeft_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftLeftLong ?a ?b] =>
        exact (word32_shiftLeftLong_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftLeftInt ?a ?b] =>
        exact (word64_shiftLeftInt_match a b)
    end.
Qed.

(** * [Oshr] against [sem_shr]

    [Nat.shiftRight] is a division by [2 ^ s] and [Int.shiftRight] is
    [Z.shiftr] ([Z_of_lean_shiftRight]).  The four word shifts of
    [Scalar.shift] at [Unsigned] and at [Signed] against the [Int.shru],
    [Int64.shru], [Int.shr] and [Int64.shr] callbacks of [sem_shift], with
    the range check, then [Scalar.binary] against [sem_binary_operation]
    for [Oshr] on every pair of operand types. *)
Local Abbreviation NShr a s :=
  (L.HShiftRight_hShiftRight_inst7 Lean.Nat Lean.Nat Lean.Nat
     (L.instHShiftRightOfShiftRight_inst1 Lean.Nat L.Nat_instShiftRight) a s).
Local Abbreviation NDiv a b :=
  (L.HDiv_hDiv_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHDiv_inst1 Lean.Nat L.Nat_instDiv) a b).

Lemma N_of_Nat_shiftRight (a s : Lean.Nat) :
  Lean.N_of_Nat (NShr a s) = (Lean.N_of_Nat a / 2 ^ Lean.N_of_Nat s)%N.
Proof.
  induction s as [|s IH].
  - change (Lean.N_of_Nat (NShr a Lean.Nat_zero)) with (Lean.N_of_Nat a).
    change (Lean.N_of_Nat Lean.Nat_zero) with 0%N. rewrite N.pow_0_r, N.div_1_r. reflexivity.
  - change (NShr a (Lean.Nat_succ s)) with
      (NDiv (NShr a s) (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
         (L.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))))).
    rewrite N_of_Nat_hdiv by (numerals; discriminate). rewrite IH. numerals.
    change (Lean.N_of_Nat (Lean.Nat_succ s)) with (N.of_nat (S (Lean.nat_of_Nat s))).
    rewrite Nat2N.inj_succ. change (N.of_nat (Lean.nat_of_Nat s)) with (Lean.N_of_Nat s).
    rewrite N.pow_succ_r', N.Div0.div_div.
    rewrite N.mul_comm. reflexivity.
Qed.

Lemma bvn_unsignedShiftRight (w : Lean.Nat) (x : L.BitVec w) (n : Lean.Nat) :
  bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedShiftRight w x n) =
  (bvn x / 2 ^ Lean.N_of_Nat n)%N.
Proof.
  unfold bvn.
  change (L.BitVec_toNat w (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsignedShiftRight w x n)) with
    (NShr (L.BitVec_toNat w x) n).
  apply N_of_Nat_shiftRight.
Qed.

Theorem word32_shiftRightUnsigned_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight (signedness_to_lean Unsigned) a b)) =
  (if Int.ltu (uint32_of_lean b) Int.iwordsize
   then Some (Vint (Int.shru (uint32_of_lean a) (uint32_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int.iwordsize) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  cbn [signedness_to_lean].
  matcher_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits, bvn_unsignedShiftRight.
  unfold Int.shru. rewrite Z.shiftr_div_pow2 by apply Int.unsigned_range.
  rewrite N2Z.inj_div, N2Z.inj_pow. unfold bvn. rewrite !toNat32. reflexivity.
Qed.

Theorem word64_shiftRightUnsigned_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight (signedness_to_lean Unsigned) a b)) =
  (if Int64.ltu (uint64_of_lean b) Int64.iwordsize
   then Some (Vlong (Int64.shru (uint64_of_lean a) (uint64_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned Int64.iwordsize) with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  cbn [signedness_to_lean].
  matcher_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits, bvn_unsignedShiftRight.
  unfold Int64.shru. rewrite Z.shiftr_div_pow2 by apply Int64.unsigned_range.
  rewrite N2Z.inj_div, N2Z.inj_pow. unfold bvn. rewrite !toNat64. reflexivity.
Qed.

Theorem word32_shiftRightLongUnsigned_match (a : L.UInt32) (b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong (signedness_to_lean Unsigned) a b)) =
  (if Int64.ltu (uint64_of_lean b) (Int64.repr 32)
   then Some (Vint (Int.shru (uint32_of_lean a) (Int64.loword (uint64_of_lean b)))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt64_toNat.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned (Int64.repr 32)) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  cbn [signedness_to_lean].
  matcher_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits, bvn_unsignedShiftRight.
  unfold Int.shru, Int64.loword.
  rewrite (Int.unsigned_repr (Int64.unsigned _))
    by (pose proof (Int64.unsigned_range (uint64_of_lean b)); change Int.max_unsigned with 4294967295%Z; lia).
  rewrite Z.shiftr_div_pow2 by apply Int64.unsigned_range.
  rewrite N2Z.inj_div, N2Z.inj_pow. unfold bvn. rewrite toNat32, toNat64. reflexivity.
Qed.

Theorem word64_shiftRightIntUnsigned_match (a : L.UInt64) (b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt (signedness_to_lean Unsigned) a b)) =
  (if Int.ltu (uint32_of_lean b) Int64.iwordsize'
   then Some (Vlong (Int64.shru (uint64_of_lean a) (Int64.repr (Int.unsigned (uint32_of_lean b))))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt32_toNat.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int64.iwordsize') with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  cbn [signedness_to_lean].
  matcher_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits, bvn_unsignedShiftRight.
  unfold Int64.shru.
  rewrite (Int64.unsigned_repr (Int.unsigned _))
    by (pose proof (Int.unsigned_range (uint32_of_lean b)); change Int64.max_unsigned with 18446744073709551615%Z;
        change Int.modulus with 4294967296%Z in H; lia).
  rewrite Z.shiftr_div_pow2 by apply Int.unsigned_range.
  rewrite N2Z.inj_div, N2Z.inj_pow. unfold bvn. rewrite toNat64, toNat32. reflexivity.
Qed.

Lemma Z_of_lean_shiftRight (i : L.Int) (s : Lean.Nat) :
  Z_of_lean (L.HShiftRight_hShiftRight_inst7 L.Int Lean.Nat L.Int L.Int_instHShiftRightNat i s) =
  Z.shiftr (Z_of_lean i) (Z.of_N (Lean.N_of_Nat s)).
Proof.
  change (L.HShiftRight_hShiftRight_inst7 L.Int Lean.Nat L.Int L.Int_instHShiftRightNat i s)
    with (L.Int_shiftRight i s).
  rewrite Z.shiftr_div_pow2 by lia.
  destruct i as [n|n]; unfold L.Int_shiftRight;
    lazy beta iota delta [L.Int_shiftRight_match_1 L.Int_casesOn L.Int_recl]; cbn [Z_of_lean].
  all: rewrite N_of_Nat_shiftRight, N2Z.inj_div, N2Z.inj_pow; change (Z.of_N 2) with 2%Z.
  - reflexivity.
  - assert (P : (0 < 2 ^ Z.of_N (Lean.N_of_Nat s))%Z) by (apply Z.pow_pos_nonneg; lia).
    set (a := Z.of_N (Lean.N_of_Nat n)). set (d := (2 ^ Z.of_N (Lean.N_of_Nat s))%Z).
    assert (A : (0 <= a)%Z) by apply N2Z.is_nonneg.
    apply (Z.div_unique _ _ _ (d - 1 - a mod d)).
    + left. pose proof (Z.mod_pos_bound a d P). lia.
    + pose proof (Z.div_mod a d ltac:(lia)). lia.
Qed.

Local Ltac signedness_red :=
  cbn [signedness_to_lean];
  matcher_red.

Theorem word32_shiftRightSigned_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight (signedness_to_lean Signed) a b)) =
  (if Int.ltu (uint32_of_lean b) Int.iwordsize
   then Some (Vint (Int.shr (uint32_of_lean a) (uint32_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int.iwordsize) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  signedness_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedShiftRight,
    L.BitVec_sshiftRight.
  rewrite toNat_ofInt_val, Z_of_lean_shiftRight. numerals.
  change (2 ^ Z.of_N 32)%Z with (2 ^ 32)%Z. rewrite repr_mod_modulus.
  unfold Int.shr. rewrite toInt32, toNat32. reflexivity.
Qed.

Theorem word64_shiftRightSigned_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight (signedness_to_lean Signed) a b)) =
  (if Int64.ltu (uint64_of_lean b) Int64.iwordsize
   then Some (Vlong (Int64.shr (uint64_of_lean a) (uint64_of_lean b))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_unsigned,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_unsigned.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned Int64.iwordsize) with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  signedness_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedShiftRight,
    L.BitVec_sshiftRight.
  rewrite toNat_ofInt_val, Z_of_lean_shiftRight. numerals.
  change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z. rewrite repr64_mod_modulus.
  unfold Int64.shr. rewrite toInt64, toNat64. reflexivity.
Qed.

Theorem word32_shiftRightLongSigned_match (a : L.UInt32) (b : L.UInt64) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
       (L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong (signedness_to_lean Signed) a b)) =
  (if Int64.ltu (uint64_of_lean b) (Int64.repr 32)
   then Some (Vint (Int.shr (uint32_of_lean a) (Int64.loword (uint64_of_lean b)))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt64_toNat.
  rewrite toNat64. unfold Int64.ltu. numerals.
  change (Int64.unsigned (Int64.repr 32)) with 32%Z. change (Z.of_N 32) with 32%Z.
  destruct (zlt _ 32) as [lt|ge]; [|reflexivity].
  signedness_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint32_of_bits. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedShiftRight,
    L.BitVec_sshiftRight.
  rewrite toNat_ofInt_val, Z_of_lean_shiftRight. numerals.
  change (2 ^ Z.of_N 32)%Z with (2 ^ 32)%Z. rewrite repr_mod_modulus.
  unfold Int.shr, Int64.loword.
  rewrite (Int.unsigned_repr (Int64.unsigned _))
    by (pose proof (Int64.unsigned_range (uint64_of_lean b)); change Int.max_unsigned with 4294967295%Z; lia).
  rewrite toInt32, toNat64. reflexivity.
Qed.

Theorem word64_shiftRightIntSigned_match (a : L.UInt64) (b : L.UInt32) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
       (L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt (signedness_to_lean Signed) a b)) =
  (if Int.ltu (uint32_of_lean b) Int64.iwordsize'
   then Some (Vlong (Int64.shr (uint64_of_lean a) (Int64.repr (Int.unsigned (uint32_of_lean b))))) else None).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_shiftRight__q.
  rewrite ite_decide, decide_nat_lt, ltb_zlt. unfold L.UInt32_toNat.
  rewrite toNat32. unfold Int.ltu. numerals.
  change (Int.unsigned Int64.iwordsize') with 64%Z. change (Z.of_N 64) with 64%Z.
  destruct (zlt _ 64) as [lt|ge]; [|reflexivity].
  signedness_red.
  rewrite !option_map_some. cbn [option_of_lean val_of_lean]. do 2 f_equal.
  rewrite uint64_of_bits. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedShiftRight,
    L.BitVec_sshiftRight.
  rewrite toNat_ofInt_val, Z_of_lean_shiftRight. numerals.
  change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z. rewrite repr64_mod_modulus.
  unfold Int64.shr.
  rewrite (Int64.unsigned_repr (Int.unsigned _))
    by (pose proof (Int.unsigned_range (uint32_of_lean b)); change Int64.max_unsigned with 18446744073709551615%Z;
        change Int.modulus with 4294967296%Z in H; lia).
  rewrite toInt64, toNat32. reflexivity.
Qed.

Theorem binary_shiftRight_match c ce s m (v1 v2 : LValue) t1 t2 :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean Oshr)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce Oshr (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  cbn [sem_binary_operation binary_operation_to_lean].
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_shift, sem_shr, sem_shift.
  rewrite classifyShift_eq.
  destruct (classify_shift t1 t2) as [[|]|[|]|[|]|[|]|];
    cbn [shift_case_to_lean signedness_to_lean]; scalar_red.
  all: destruct v1, v2; scalar_red; cbn [val_of_lean option_of_lean]; try reflexivity.
  all: lazymatch goal with
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight
                    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed ?a ?b] =>
        exact (word32_shiftRightSigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRight _ ?a ?b] =>
        exact (word32_shiftRightUnsigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight
                    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed ?a ?b] =>
        exact (word64_shiftRightSigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRight _ ?a ?b] =>
        exact (word64_shiftRightUnsigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong
                    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed ?a ?b] =>
        exact (word32_shiftRightLongSigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word32_shiftRightLong _ ?a ?b] =>
        exact (word32_shiftRightLongUnsigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt
                    L.LeanCodegen_CompCert_V318_Clight_Signedness_signed ?a ?b] =>
        exact (word64_shiftRightIntSigned_match a b)
    | |- context [L.LeanCodegen_CompCert_V318_Concrete_Word64_shiftRightInt _ ?a ?b] =>
        exact (word64_shiftRightIntUnsigned_match a b)
    end.
Qed.

(** * [notInt], [Oand], [Oor] and [Oxor] against [sem_notint], [sem_and],
    [sem_or] and [sem_xor]

    [Nat.testBit] against [N.testbit], then [Word32] and [Word64] [bitAnd],
    [bitOr], [bitXor] and [bitNot] against [Int.and], [Int.or], [Int.xor]
    and [Int.not] (and their [Int64] versions) through [N.bits_inj] and
    Lean's [Nat.testBit_and], [Nat.testBit_or] and [Nat.testBit_bitwise];
    then [Scalar.notInt] against [sem_notint] for every type, and
    [Scalar.binary] against [sem_binary_operation] for [Oand], [Oor] and
    [Oxor] when the common type is [int] or [long] (under [binarith_word]
    and [bitwise_operation]). *)
Local Abbreviation NAnd a b :=
  (L.HAnd_hAnd_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHAndOfAndOp_inst1 Lean.Nat L.Nat_instAndOp) a b).
Local Abbreviation NOr a b :=
  (L.HOr_hOr_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHOrOfOrOp_inst1 Lean.Nat L.Nat_instOrOp) a b).
Local Abbreviation NXor a b :=
  (L.HXor_hXor_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHXorOfXorOp_inst1 Lean.Nat L.Nat_instXorOp) a b).
Local Abbreviation NMod a b :=
  (L.HMod_hMod_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHMod_inst1 Lean.Nat L.Nat_instMod) a b).
Local Abbreviation NPow a b :=
  (L.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat
     (L.instHPow_inst3 Lean.Nat Lean.Nat (L.instPowNat_inst1 Lean.Nat L.instNatPowNat)) a b).
Local Abbreviation NTwo :=
  (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
     (L.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)))).
Local Abbreviation NOne :=
  (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ Lean.Nat_zero) (L.instOfNatNat (Lean.Nat_succ Lean.Nat_zero))).

Lemma N_of_Nat_inj (a b : Lean.Nat) : Lean.N_of_Nat a = Lean.N_of_Nat b -> a = b.
Proof. intros h. rewrite <- (Nat_of_N_of_Nat a), <- (Nat_of_N_of_Nat b), h. reflexivity. Qed.

Lemma N_of_Nat_hpow (a b : Lean.Nat) : Lean.N_of_Nat (NPow a b) = (Lean.N_of_Nat a ^ Lean.N_of_Nat b)%N.
Proof. exact (N_of_Nat_pow a b). Qed.

Lemma N_of_Nat_div_pow_mod (x i : Lean.Nat) :
  Lean.N_of_Nat (NMod (NDiv x (NPow NTwo i)) NTwo) = ((Lean.N_of_Nat x / 2 ^ Lean.N_of_Nat i) mod 2)%N.
Proof.
  rewrite N_of_Nat_hmod by (numerals; discriminate).
  rewrite N_of_Nat_hdiv by (rewrite N_of_Nat_hpow; numerals; apply N.pow_nonzero; discriminate).
  rewrite N_of_Nat_hpow. numerals. reflexivity.
Qed.

Lemma testBit_N (x i : Lean.Nat) :
  bool_of_lean (L.Nat_testBit x i) = N.testbit (Lean.N_of_Nat x) (Lean.N_of_Nat i).
Proof.
  rewrite (lean_eq_eq _ _ (L.Nat_testBit_eq_decide_div_mod_eq i x)).
  apply Bool.eq_iff_eq_true. rewrite (decide_eq_true L.instDecidableEqNat).
  rewrite N.testbit_eqb, N.eqb_eq, <- N_of_Nat_div_pow_mod.
  split; [intros E; rewrite E; reflexivity | intros E; apply N_of_Nat_inj; exact E].
Qed.

Lemma bool_of_lean_bne (a b : L.Bool) :
  bool_of_lean (L.bne_inst1 L.Bool (L.instBEqOfDecidableEq_inst1 L.Bool L.instDecidableEqBool) a b) =
  xorb (bool_of_lean a) (bool_of_lean b).
Proof. destruct a, b; reflexivity. Qed.

Lemma N_of_Nat_land (a b : Lean.Nat) :
  Lean.N_of_Nat (NAnd a b) = N.land (Lean.N_of_Nat a) (Lean.N_of_Nat b).
Proof.
  apply N.bits_inj. intros i. rewrite N.land_spec, <- (N_of_Nat_of_N i), <- !testBit_N.
  rewrite (lean_eq_eq _ _ (L.Nat_testBit_and a b (Lean.Nat_of_N i))). apply bool_of_lean_and.
Qed.

Lemma N_of_Nat_lor (a b : Lean.Nat) :
  Lean.N_of_Nat (NOr a b) = N.lor (Lean.N_of_Nat a) (Lean.N_of_Nat b).
Proof.
  apply N.bits_inj. intros i. rewrite N.lor_spec, <- (N_of_Nat_of_N i), <- !testBit_N.
  rewrite (lean_eq_eq _ _ (L.Nat_testBit_or a b (Lean.Nat_of_N i))). apply bool_of_lean_or.
Qed.

Lemma N_of_Nat_lxor (a b : Lean.Nat) :
  Lean.N_of_Nat (NXor a b) = N.lxor (Lean.N_of_Nat a) (Lean.N_of_Nat b).
Proof.
  apply N.bits_inj. intros i. rewrite N.lxor_spec, <- (N_of_Nat_of_N i), <- !testBit_N.
  change (NXor a b) with
    (L.Nat_bitwise (L.bne_inst1 L.Bool (L.instBEqOfDecidableEq_inst1 L.Bool L.instDecidableEqBool)) a b).
  rewrite (lean_eq_eq _ _ (L.Nat_testBit_bitwise _ (Lean.eq_refl _) a b (Lean.Nat_of_N i))).
  apply bool_of_lean_bne.
Qed.

Local Abbreviation tn32 u := (L.BitVec_toNat uint32_width (L.UInt32_toBitVec u)).
Local Abbreviation tn64 u := (L.BitVec_toNat uint64_width (L.UInt64_toBitVec u)).

Theorem word32_bitAnd_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitAnd a b) =
  Int.and (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitAnd a b)) with
    (Int.repr (Z.of_N (Lean.N_of_Nat (NAnd (tn32 a) (tn32 b))))).
  rewrite N_of_Nat_land, N2Z.inj_land, !toNat32. reflexivity.
Qed.

Theorem word32_bitOr_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitOr a b) =
  Int.or (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitOr a b)) with
    (Int.repr (Z.of_N (Lean.N_of_Nat (NOr (tn32 a) (tn32 b))))).
  rewrite N_of_Nat_lor, N2Z.inj_lor, !toNat32. reflexivity.
Qed.

Theorem word32_bitXor_match (a b : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitXor a b) =
  Int.xor (uint32_of_lean a) (uint32_of_lean b).
Proof.
  change (uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitXor a b)) with
    (Int.repr (Z.of_N (Lean.N_of_Nat (NXor (tn32 a) (tn32 b))))).
  rewrite N_of_Nat_lxor, N2Z.inj_lxor, !toNat32. reflexivity.
Qed.

Theorem word32_bitNot_match (a : L.UInt32) :
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitNot a) = Int.not (uint32_of_lean a).
Proof.
  change (uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitNot a)) with
    (Int.repr (Z.of_N (Lean.N_of_Nat (NXor (NSub (NPow NTwo uint32_width) NOne) (tn32 a))))).
  rewrite N_of_Nat_lxor, N2Z.inj_lxor, !toNat32, N_of_Nat_hsub, N_of_Nat_hpow.
  unfold uint32_width. numerals. try rewrite N_of_Nat_of_N.
  unfold Int.not, Int.xor. rewrite Int.unsigned_mone, Z.lxor_comm. reflexivity.
Qed.

Theorem word64_bitAnd_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitAnd a b) =
  Int64.and (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitAnd a b)) with
    (Int64.repr (Z.of_N (Lean.N_of_Nat (NAnd (tn64 a) (tn64 b))))).
  rewrite N_of_Nat_land, N2Z.inj_land, !toNat64. reflexivity.
Qed.

Theorem word64_bitNot_match (a : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitNot a) = Int64.not (uint64_of_lean a).
Proof.
  change (uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitNot a)) with
    (Int64.repr (Z.of_N (Lean.N_of_Nat (NXor (NSub (NPow NTwo uint64_width) NOne) (tn64 a))))).
  rewrite N_of_Nat_lxor, N2Z.inj_lxor, !toNat64, N_of_Nat_hsub, N_of_Nat_hpow.
  unfold uint64_width. numerals. try rewrite N_of_Nat_of_N.
  unfold Int64.not, Int64.xor. rewrite Int64.unsigned_mone, Z.lxor_comm. reflexivity.
Qed.

Theorem word64_bitOr_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitOr a b) =
  Int64.or (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitOr a b)) with
    (Int64.repr (Z.of_N (Lean.N_of_Nat (NOr (tn64 a) (tn64 b))))).
  rewrite N_of_Nat_lor, N2Z.inj_lor, !toNat64. reflexivity.
Qed.

Theorem word64_bitXor_match (a b : L.UInt64) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitXor a b) =
  Int64.xor (uint64_of_lean a) (uint64_of_lean b).
Proof.
  change (uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_bitXor a b)) with
    (Int64.repr (Z.of_N (Lean.N_of_Nat (NXor (tn64 a) (tn64 b))))).
  rewrite N_of_Nat_lxor, N2Z.inj_lxor, !toNat64. reflexivity.
Qed.

Theorem notInt_match (v : LValue) (t : type) :
  option_of_lean val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_notInt v (type_to_lean t)) =
  sem_notint (val_of_lean v) t.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_notInt, sem_notint.
  rewrite classifyNotInt_eq. destruct (classify_notint t);
    destruct v; scalar_red; cbn [notint_case_to_lean val_of_lean option_of_lean];
    rewrite ?word32_bitNot_match, ?word64_bitNot_match; reflexivity.
Qed.

Definition bitwise_operation (op : binary_operation) : bool :=
  match op with Oand | Oor | Oxor => true | _ => false end.

Definition bitwise_int (op : binary_operation) (sg : signedness) (n1 n2 : int) : option val :=
  match op with
  | Oand => Some (Vint (Int.and n1 n2))
  | Oor => Some (Vint (Int.or n1 n2))
  | Oxor => Some (Vint (Int.xor n1 n2))
  | _ => None
  end.

Definition bitwise_long (op : binary_operation) (sg : signedness) (n1 n2 : int64) : option val :=
  match op with
  | Oand => Some (Vlong (Int64.and n1 n2))
  | Oor => Some (Vlong (Int64.or n1 n2))
  | Oxor => Some (Vlong (Int64.xor n1 n2))
  | _ => None
  end.

Theorem evaluateWord32_bitwise_match (op : binary_operation) (sg : signedness) (a b : L.UInt32) :
  bitwise_operation op = true ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean op)
       (signedness_to_lean sg) a b) =
  bitwise_int op sg (uint32_of_lean a) (uint32_of_lean b).
Proof.
  intros W. destruct op; try discriminate W;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32;
    cbn [binary_operation_to_lean]; scalar_red; rewrite ?option_of_lean_map_some;
    cbn [option_of_lean val_of_lean bitwise_int];
    rewrite ?word32_bitAnd_match, ?word32_bitOr_match, ?word32_bitXor_match; reflexivity.
Qed.

Theorem evaluateWord64_bitwise_match (op : binary_operation) (sg : signedness) (a b : L.UInt64) :
  bitwise_operation op = true ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean op)
       (signedness_to_lean sg) a b) =
  bitwise_long op sg (uint64_of_lean a) (uint64_of_lean b).
Proof.
  intros W. destruct op; try discriminate W;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64;
    cbn [binary_operation_to_lean]; scalar_red; rewrite ?option_of_lean_map_some;
    cbn [option_of_lean val_of_lean bitwise_long];
    rewrite ?word64_bitAnd_match, ?word64_bitOr_match, ?word64_bitXor_match; reflexivity.
Qed.

Theorem binaryArithmetic_bitwise_match c s m op sf ss (v1 v2 : LValue) t1 t2 :
  mem_match s m -> bitwise_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binarith (bitwise_int op) (bitwise_long op) sf ss (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W B. destruct (binarith_word_float_free t1 t2 B) as [F1 F2].
  pose proof (cast_match c s m v1 t1 _ M F1) as C1.
  pose proof (cast_match c s m v2 t2 _ M F2) as C2.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic, sem_binarith.
  lazy zeta. rewrite classifyBinaryArithmetic_eq, binaryArithmeticType_eq, <- C1, <- C2.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v1 _ _ s) as [|x1]; [reflexivity|].
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v2 _ _ s) as [|x2];
    cbn [option_of_lean]; [scalar_red; reflexivity|].
  destruct (classify_binarith t1 t2); cbn in B; try contradiction; cbn [binarith_case_to_lean].
  all: destruct x1, x2; cbn [val_of_lean]; scalar_red;
    lazy beta iota zeta delta [L.Option_inst1_recl L.LeanCodegen_CompCert_V318_Concrete_Value_recl
      L.LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_recl]; scalar_red.
  all: lazymatch goal with
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 _ _ _ _) = _ =>
        exact (evaluateWord32_bitwise_match _ _ _ _ W)
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 _ _ _ _) = _ =>
        exact (evaluateWord64_bitwise_match _ _ _ _ W)
    | |- _ => reflexivity
    end.
Qed.

Theorem binary_bitwise_match c ce s m op (v1 v2 : LValue) t1 t2 :
  mem_match s m -> bitwise_operation op = true -> binarith_word (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce op (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W B.
  destruct op; try discriminate W; cbn [sem_binary_operation binary_operation_to_lean];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red.
  all: exact (binaryArithmetic_bitwise_match c s m _ _ _ v1 v2 t1 t2 M W B).
Qed.

(** * Signed [Odiv] and [Omod] on [int] and [long] operands

    [BitVec.sdiv] and [BitVec.srem] are [Z.quot] and [Z.rem] of the two's
    complement values, reduced modulo [2 ^ w] ([bvn_sdiv], [bvn_srem]).
    [evaluateWord32] and [evaluateWord64] at [Signed] then agree with the
    signed callbacks of [sem_div] and [sem_mod] at every pair of words,
    including the zero-divisor check and the [minSigned / -1] check
    ([word32_divs_match], [word32_mods_match], [word64_divs_match],
    [word64_mods_match]).  [binary_division_match] is [Scalar.binary]
    against [sem_binary_operation] for [Odiv] and [Omod] whenever
    [classify_binarith] selects [int] or [long], of either signedness. *)

Lemma bvn_neg (w : Lean.Nat) (x : L.BitVec w) :
  bvn (L.BitVec_neg w x) = ((2 ^ Lean.N_of_Nat w - bvn x) mod 2 ^ Lean.N_of_Nat w)%N.
Proof.
  unfold bvn. change (L.BitVec_toNat w (L.BitVec_neg w x)) with
    (Lean.val _ (L.toFin _ (L.BitVec_ofNat w (NSub (bitvec_modulus w) (L.BitVec_toNat w x))))).
  rewrite bitvec_ofNat_val, N_of_Nat_hsub, N_of_Nat_bitvec_modulus. reflexivity.
Qed.

Lemma testbit_top (W a : N) : (0 < W)%N -> (a < 2 ^ W)%N ->
  N.testbit a (W - 1) = N.leb (2 ^ (W - 1)) a.
Proof.
  intros P B. assert (E : (2 ^ W = 2 * 2 ^ (W - 1))%N).
  { rewrite <- N.pow_succ_r'. f_equal. lia. }
  assert (Q : (0 < 2 ^ (W - 1))%N) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  rewrite N.testbit_eqb. destruct (N.leb_spec (2 ^ (W - 1)) a) as [le|lt].
  - assert (D : (a / 2 ^ (W - 1) = 1)%N).
    { apply N.le_antisymm.
      - apply N.lt_succ_r. apply N.Div0.div_lt_upper_bound; lia.
      - apply N.div_le_lower_bound; lia. }
    rewrite D. reflexivity.
  - rewrite N.div_small by lia. reflexivity.
Qed.

Lemma msb_bvn (w : Lean.Nat) (x : L.BitVec w) : (0 < Lean.N_of_Nat w)%N ->
  bool_of_lean (L.BitVec_msb w x) = N.leb (2 ^ (Lean.N_of_Nat w - 1)) (bvn x).
Proof.
  intros P. unfold L.BitVec_msb, L.BitVec_getMsbD, L.BitVec_getLsbD.
  rewrite bool_of_lean_and, decide_nat_lt, testBit_N, !N_of_Nat_hsub. numerals.
  replace (N.ltb 0 (Lean.N_of_Nat w)) with true by (symmetry; apply N.ltb_lt; exact P).
  cbn [andb]. rewrite N.sub_0_r. apply testbit_top; [exact P | apply bvn_lt].
Qed.


Lemma zbvn_neg (w : Lean.Nat) (x : L.BitVec w) :
  Z.of_N (bvn (L.BitVec_neg w x)) = ((- Z.of_N (bvn x)) mod 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
Proof.
  rewrite bvn_neg. pose proof (bvn_lt w x).
  rewrite N2Z.inj_mod, N2Z.inj_sub, N2Z.inj_pow by lia. change (Z.of_N 2) with 2%Z.
  rewrite <- (Z_mod_plus_full (- Z.of_N (bvn x)) 1). f_equal. lia.
Qed.

Lemma zbvn_neg_pos (w : Lean.Nat) (x : L.BitVec w) : (0 < bvn x)%N ->
  Z.of_N (bvn (L.BitVec_neg w x)) = (2 ^ Z.of_N (Lean.N_of_Nat w) - Z.of_N (bvn x))%Z.
Proof.
  intros P. rewrite bvn_neg. pose proof (bvn_lt w x).
  rewrite N.mod_small by lia. rewrite N2Z.inj_sub, N2Z.inj_pow by lia. reflexivity.
Qed.

Lemma zbvn_udiv (w : Lean.Nat) (x y : L.BitVec w) : bvn y <> 0%N ->
  Z.of_N (bvn (L.BitVec_udiv w x y)) = (Z.of_N (bvn x) / Z.of_N (bvn y))%Z.
Proof. intros h. rewrite bvn_udiv by exact h. apply N2Z.inj_div. Qed.

Lemma zbvn_umod (w : Lean.Nat) (x y : L.BitVec w) : bvn y <> 0%N ->
  Z.of_N (bvn (L.BitVec_umod w x y)) = (Z.of_N (bvn x) mod Z.of_N (bvn y))%Z.
Proof. intros h. rewrite bvn_umod by exact h. apply N2Z.inj_mod. Qed.

Lemma bvn_neg_pos (w : Lean.Nat) (x : L.BitVec w) : (0 < bvn x)%N ->
  bvn (L.BitVec_neg w x) = (2 ^ Lean.N_of_Nat w - bvn x)%N.
Proof. intros P. rewrite bvn_neg. pose proof (bvn_lt w x). apply N.mod_small. lia. Qed.

Lemma div_bound (a b : Z) : (0 <= a)%Z -> (0 < b)%Z -> (0 <= a / b <= a)%Z.
Proof.
  intros A B. split; [apply Z.div_pos; lia|].
  rewrite <- (Z.div_1_r a) at 2. apply Z.div_le_compat_l; lia.
Qed.

(** The signed operations by the signs of the operands: their facts as
    [msb] cases and the bounds of [bvn], in [Z]. *)
Local Ltac sign_cases w x y P :=
  rewrite !toInt_val;
  pose proof (msb_bvn w x P) as Mx; pose proof (msb_bvn w y P) as My;
  pose proof (bvn_lt w x) as Bx; pose proof (bvn_lt w y) as By;
  assert (E : (2 ^ Lean.N_of_Nat w = 2 * 2 ^ (Lean.N_of_Nat w - 1))%N)
    by (rewrite <- N.pow_succ_r'; f_equal; lia);
  assert (K0 : (0 < 2 ^ (Lean.N_of_Nat w - 1))%N) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate);
  destruct (L.BitVec_msb w x); destruct (L.BitVec_msb w y); cbn [bool_of_lean] in Mx, My;
    lazy beta iota delta [L.BitVec_sdiv_match_1 L.Bool_casesOn L.Bool_recl];
  symmetry in Mx, My;
  first [apply N.leb_le in Mx | apply N.leb_gt in Mx]; first [apply N.leb_le in My | apply N.leb_gt in My];
  destruct (N.ltb_spec (2 * bvn x) (2 ^ Lean.N_of_Nat w)); try (exfalso; lia);
  destruct (N.ltb_spec (2 * bvn y) (2 ^ Lean.N_of_Nat w)); try (exfalso; lia).

Local Ltac sign_rewrite :=
  try rewrite zbvn_neg;
  first [rewrite zbvn_udiv by (rewrite ?bvn_neg_pos by lia; lia)
        | rewrite zbvn_umod by (rewrite ?bvn_neg_pos by lia; lia)];
  rewrite ?zbvn_neg_pos by lia.

Local Ltac sign_to_Z w x y E Bx By Mx My K0 :=
  replace (2 ^ Z.of_N (Lean.N_of_Nat w))%Z with (2 * Z.of_N (2 ^ (Lean.N_of_Nat w - 1)))%Z
    by (change (2 ^ Z.of_N (Lean.N_of_Nat w))%Z with (Z.of_N 2 ^ Z.of_N (Lean.N_of_Nat w))%Z;
        rewrite <- N2Z.inj_pow, E, N2Z.inj_mul; reflexivity);
  rewrite E in Bx, By;
  apply N2Z.inj_lt in Bx; apply N2Z.inj_lt in By; rewrite N2Z.inj_mul in Bx, By;
  first [apply N2Z.inj_le in Mx | apply N2Z.inj_lt in Mx]; first [apply N2Z.inj_le in My | apply N2Z.inj_lt in My];
  apply N2Z.inj_lt in K0;
  assert (Y' : Z.of_N (bvn y) <> 0%Z) by lia;
  pose proof (N2Z.is_nonneg (bvn x)); pose proof (N2Z.is_nonneg (bvn y));
  set (A := Z.of_N (bvn x)) in *; set (B := Z.of_N (bvn y)) in *;
  set (K := Z.of_N (2 ^ (Lean.N_of_Nat w - 1))) in *; change (Z.of_N 2) with 2%Z in *; change (Z.of_N 0) with 0%Z in *.

Lemma bvn_sdiv (w : Lean.Nat) (x y : L.BitVec w) : (0 < Lean.N_of_Nat w)%N -> bvn y <> 0%N ->
  Z.of_N (bvn (L.BitVec_sdiv w x y)) =
  (Z.quot (Z_of_lean (L.BitVec_toInt w x)) (Z_of_lean (L.BitVec_toInt w y)) mod 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
Proof.
  intros P Y. unfold L.BitVec_sdiv. sign_cases w x y P.
  all: sign_rewrite; sign_to_Z w x y E Bx By Mx My K0.
  - rewrite Z.quot_div_nonneg by lia. symmetry. apply Z.mod_small. pose proof (div_bound A B). lia.
  - replace (B - 2 * K)%Z with (- (2 * K - B))%Z by ring.
    rewrite Z.quot_opp_r, Z.quot_div_nonneg by lia. reflexivity.
  - replace (A - 2 * K)%Z with (- (2 * K - A))%Z by ring.
    rewrite Z.quot_opp_l, Z.quot_div_nonneg by lia. reflexivity.
  - replace (A - 2 * K)%Z with (- (2 * K - A))%Z by ring. replace (B - 2 * K)%Z with (- (2 * K - B))%Z by ring.
    rewrite Z.quot_opp_opp, Z.quot_div_nonneg by lia. symmetry. apply Z.mod_small.
    pose proof (div_bound (2 * K - A) (2 * K - B)). lia.
Qed.

Lemma bvn_srem (w : Lean.Nat) (x y : L.BitVec w) : (0 < Lean.N_of_Nat w)%N -> bvn y <> 0%N ->
  Z.of_N (bvn (L.BitVec_srem w x y)) =
  (Z.rem (Z_of_lean (L.BitVec_toInt w x)) (Z_of_lean (L.BitVec_toInt w y)) mod 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
Proof.
  intros P Y. unfold L.BitVec_srem. sign_cases w x y P.
  all: sign_rewrite; sign_to_Z w x y E Bx By Mx My K0.
  - rewrite Z.rem_mod_nonneg by lia. symmetry. apply Z.mod_small. pose proof (Z.mod_pos_bound A B). lia.
  - replace (B - 2 * K)%Z with (- (2 * K - B))%Z by ring.
    rewrite Z.rem_opp_r, Z.rem_mod_nonneg by lia. symmetry. apply Z.mod_small.
    pose proof (Z.mod_pos_bound A (2 * K - B)). lia.
  - replace (A - 2 * K)%Z with (- (2 * K - A))%Z by ring.
    rewrite Z.rem_opp_l, Z.rem_mod_nonneg by lia. reflexivity.
  - replace (A - 2 * K)%Z with (- (2 * K - A))%Z by ring. replace (B - 2 * K)%Z with (- (2 * K - B))%Z by ring.
    rewrite Z.rem_opp_opp, Z.rem_mod_nonneg by lia. reflexivity.
Qed.

Lemma Z_of_lean_minSigned (w : Lean.Nat) :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_minSigned w) = (- Z.of_N (2 ^ (Lean.N_of_Nat w - 1)))%Z.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_minSigned.
  change (L.Neg_neg_inst1 L.Int L.Int_instNegInt) with L.Int_neg. rewrite Z_of_lean_neg. f_equal.
  change (Z_of_lean (L.Int_ofNat (L.Nat_pow (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
    (L.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))))
    (L.HSub_hSub_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHSub_inst1 Lean.Nat L.instSubNat) w
      (L.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ Lean.Nat_zero) (L.instOfNatNat (Lean.Nat_succ Lean.Nat_zero)))))) =
    Z.of_N (2 ^ (Lean.N_of_Nat w - 1))).
  cbn [Z_of_lean]. rewrite N_of_Nat_pow, N_of_Nat_hsub. numerals. reflexivity.
Qed.

Lemma bvn_minSigned (w : Lean.Nat) : (0 < Lean.N_of_Nat w)%N ->
  Z.of_N (bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_repr w
    (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_minSigned w))) = Z.of_N (2 ^ (Lean.N_of_Nat w - 1)).
Proof.
  intros P. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_repr.
  rewrite toNat_ofInt_val, Z_of_lean_minSigned.
  assert (E : (2 ^ Lean.N_of_Nat w = 2 * 2 ^ (Lean.N_of_Nat w - 1))%N)
    by (rewrite <- N.pow_succ_r'; f_equal; lia).
  assert (K0 : (0 < 2 ^ (Lean.N_of_Nat w - 1))%N) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  change (2 ^ Z.of_N (Lean.N_of_Nat w))%Z with (Z.of_N 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
  rewrite <- N2Z.inj_pow, E, N2Z.inj_mul. apply N2Z.inj_lt in K0.
  set (K := Z.of_N (2 ^ (Lean.N_of_Nat w - 1))) in *. change (Z.of_N 2) with 2%Z. change (Z.of_N 0) with 0%Z in K0.
  symmetry. apply (Z.mod_unique _ _ (-1) K); [left|]; lia.
Qed.

Lemma bvn_minusOne (w : Lean.Nat) : (0 < Lean.N_of_Nat w)%N ->
  Z.of_N (bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_minusOne w)) = (Z.of_N (2 ^ Lean.N_of_Nat w) - 1)%Z.
Proof.
  intros P. unfold bvn, L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_minusOne,
    L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_repr.
  rewrite toNat_ofInt_val. change (L.Neg_neg_inst1 L.Int L.Int_instNegInt) with L.Int_neg.
  rewrite Z_of_lean_neg. change (Z_of_lean (L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero)
    (L.instOfNat (Lean.Nat_succ Lean.Nat_zero)))) with 1%Z.
  change (2 ^ Z.of_N (Lean.N_of_Nat w))%Z with (Z.of_N 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
  rewrite <- N2Z.inj_pow. assert (K0 : (1 < 2 ^ Lean.N_of_Nat w)%N).
  { apply (N.lt_le_trans _ (2 ^ 1)); [reflexivity|]. apply N.pow_le_mono_r; lia. }
  apply N2Z.inj_lt in K0. change (Z.of_N 1) with 1%Z in K0.
  set (T := Z.of_N (2 ^ Lean.N_of_Nat w)) in *.
  symmetry. apply (Z.mod_unique _ _ (-1) (T - 1)); [left|]; lia.
Qed.

Theorem word32_divs_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Odiv)
       (signedness_to_lean Signed) a b) =
  (if Int.eq (uint32_of_lean b) Int.zero
      || Int.eq (uint32_of_lean a) (Int.repr Int.min_signed) && Int.eq (uint32_of_lean b) Int.mone
   then None else Some (Vint (Int.divs (uint32_of_lean a) (uint32_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Odiv)
       (signedness_to_lean Signed) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv__q uint32_width
           (L.UInt32_toBitVec a) (L.UInt32_toBitVec b)))).
  assert (P : (0 < Lean.N_of_Nat uint32_width)%N) by (widths; lia).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv__q.
  rewrite !ite_decide, decide_and, !decide_bitvec_eq, bvn_zero, !eqb_zeq,
    (bvn_minSigned uint32_width P), (bvn_minusOne uint32_width P).
  unfold Int.eq. rewrite <- !toNat32. widths.
  change (Int.unsigned Int.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  change (Int.unsigned (Int.repr Int.min_signed)) with (Z.of_N (2 ^ (32 - 1))).
  change (Int.unsigned Int.mone) with (Z.of_N (2 ^ 32) - 1)%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|]. cbn [orb].
  destruct (zeq _ (Z.of_N (2 ^ (32 - 1)))), (zeq _ (Z.of_N (2 ^ 32) - 1)); cbn [andb].
  1: reflexivity.
  all: rewrite !option_map_some; cbn [option_of_lean val_of_lean]; do 2 f_equal.
  all: unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv.
  all: rewrite uint32_of_bits.
  all: rewrite (bvn_sdiv uint32_width _ _ P) by (unfold bvn; lia).
  all: widths; change (2 ^ Z.of_N 32)%Z with (2 ^ 32)%Z; rewrite repr_mod_modulus, !toInt32.
  all: reflexivity.
Qed.

Theorem word32_mods_match (a b : L.UInt32) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Omod)
       (signedness_to_lean Signed) a b) =
  (if Int.eq (uint32_of_lean b) Int.zero
      || Int.eq (uint32_of_lean a) (Int.repr Int.min_signed) && Int.eq (uint32_of_lean b) Int.mone
   then None else Some (Vint (Int.mods (uint32_of_lean a) (uint32_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean Omod)
       (signedness_to_lean Signed) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_int
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word32_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem__q uint32_width
           (L.UInt32_toBitVec a) (L.UInt32_toBitVec b)))).
  assert (P : (0 < Lean.N_of_Nat uint32_width)%N) by (widths; lia).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem__q.
  rewrite !ite_decide, decide_and, !decide_bitvec_eq, bvn_zero, !eqb_zeq,
    (bvn_minSigned uint32_width P), (bvn_minusOne uint32_width P).
  unfold Int.eq. rewrite <- !toNat32. widths.
  change (Int.unsigned Int.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  change (Int.unsigned (Int.repr Int.min_signed)) with (Z.of_N (2 ^ (32 - 1))).
  change (Int.unsigned Int.mone) with (Z.of_N (2 ^ 32) - 1)%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|]. cbn [orb].
  destruct (zeq _ (Z.of_N (2 ^ (32 - 1)))), (zeq _ (Z.of_N (2 ^ 32) - 1)); cbn [andb].
  1: reflexivity.
  all: rewrite !option_map_some; cbn [option_of_lean val_of_lean]; do 2 f_equal.
  all: unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem.
  all: rewrite uint32_of_bits.
  all: rewrite (bvn_srem uint32_width _ _ P) by (unfold bvn; lia).
  all: widths; change (2 ^ Z.of_N 32)%Z with (2 ^ 32)%Z; rewrite repr_mod_modulus, !toInt32.
  all: reflexivity.
Qed.

Theorem word64_divs_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Odiv)
       (signedness_to_lean Signed) a b) =
  (if Int64.eq (uint64_of_lean b) Int64.zero
      || Int64.eq (uint64_of_lean a) (Int64.repr Int64.min_signed) && Int64.eq (uint64_of_lean b) Int64.mone
   then None else Some (Vlong (Int64.divs (uint64_of_lean a) (uint64_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Odiv)
       (signedness_to_lean Signed) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word64_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv__q uint64_width
           (L.UInt64_toBitVec a) (L.UInt64_toBitVec b)))).
  assert (P : (0 < Lean.N_of_Nat uint64_width)%N) by (widths; lia).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv__q.
  rewrite !ite_decide, decide_and, !decide_bitvec_eq, bvn_zero, !eqb_zeq,
    (bvn_minSigned uint64_width P), (bvn_minusOne uint64_width P).
  unfold Int64.eq. rewrite <- !toNat64. widths.
  change (Int64.unsigned Int64.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  change (Int64.unsigned (Int64.repr Int64.min_signed)) with (Z.of_N (2 ^ (64 - 1))).
  change (Int64.unsigned Int64.mone) with (Z.of_N (2 ^ 64) - 1)%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|]. cbn [orb].
  destruct (zeq _ (Z.of_N (2 ^ (64 - 1)))), (zeq _ (Z.of_N (2 ^ 64) - 1)); cbn [andb].
  1: reflexivity.
  all: rewrite !option_map_some; cbn [option_of_lean val_of_lean]; do 2 f_equal.
  all: unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedDiv.
  all: rewrite uint64_of_bits.
  all: rewrite (bvn_sdiv uint64_width _ _ P) by (unfold bvn; lia).
  all: widths; change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z; rewrite repr64_mod_modulus, !toInt64.
  all: reflexivity.
Qed.

Theorem word64_mods_match (a b : L.UInt64) :
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Omod)
       (signedness_to_lean Signed) a b) =
  (if Int64.eq (uint64_of_lean b) Int64.zero
      || Int64.eq (uint64_of_lean a) (Int64.repr Int64.min_signed) && Int64.eq (uint64_of_lean b) Int64.mone
   then None else Some (Vlong (Int64.mods (uint64_of_lean a) (uint64_of_lean b)))).
Proof.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean Omod)
       (signedness_to_lean Signed) a b) with
    (L.Option_map_inst3 _ LValue L.LeanCodegen_CompCert_V318_Concrete_Value_long
      (L.Option_map_inst3 _ _ L.LeanCodegen_CompCert_V318_Concrete_Word64_ofBits
        (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem__q uint64_width
           (L.UInt64_toBitVec a) (L.UInt64_toBitVec b)))).
  assert (P : (0 < Lean.N_of_Nat uint64_width)%N) by (widths; lia).
  unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem__q.
  rewrite !ite_decide, decide_and, !decide_bitvec_eq, bvn_zero, !eqb_zeq,
    (bvn_minSigned uint64_width P), (bvn_minusOne uint64_width P).
  unfold Int64.eq. rewrite <- !toNat64. widths.
  change (Int64.unsigned Int64.zero) with 0%Z. change (Z.of_N 0) with 0%Z.
  change (Int64.unsigned (Int64.repr Int64.min_signed)) with (Z.of_N (2 ^ (64 - 1))).
  change (Int64.unsigned Int64.mone) with (Z.of_N (2 ^ 64) - 1)%Z.
  unfold bvn. destruct (zeq _ 0) as [z|nz]; [reflexivity|]. cbn [orb].
  destruct (zeq _ (Z.of_N (2 ^ (64 - 1)))), (zeq _ (Z.of_N (2 ^ 64) - 1)); cbn [andb].
  1: reflexivity.
  all: rewrite !option_map_some; cbn [option_of_lean val_of_lean]; do 2 f_equal.
  all: unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signedRem.
  all: rewrite uint64_of_bits.
  all: rewrite (bvn_srem uint64_width _ _ P) by (unfold bvn; lia).
  all: widths; change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z; rewrite repr64_mod_modulus, !toInt64.
  all: reflexivity.
Qed.


Theorem binaryArithmetic_callbacks_match c s m op fi fl sf ss (v1 v2 : LValue) t1 t2 :
  mem_match s m -> binarith_word (classify_binarith t1 t2) ->
  (forall sg a b, option_of_lean val_of_lean
     (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 (binary_operation_to_lean op)
        (signedness_to_lean sg) a b) = fi sg (uint32_of_lean a) (uint32_of_lean b)) ->
  (forall sg a b, option_of_lean val_of_lean
     (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 (binary_operation_to_lean op)
        (signedness_to_lean sg) a b) = fl sg (uint64_of_lean a) (uint64_of_lean b)) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binarith fi fl sf ss (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M B H32 H64. destruct (binarith_word_float_free t1 t2 B) as [F1 F2].
  pose proof (cast_match c s m v1 t1 _ M F1) as C1.
  pose proof (cast_match c s m v2 t2 _ M F2) as C2.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binaryArithmetic, sem_binarith.
  lazy zeta. rewrite classifyBinaryArithmetic_eq, binaryArithmeticType_eq, <- C1, <- C2.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v1 _ _ s) as [|x1]; [reflexivity|].
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_cast _ _ v2 _ _ s) as [|x2];
    cbn [option_of_lean]; [scalar_red; reflexivity|].
  destruct (classify_binarith t1 t2) as [[|]|[|]| | |]; cbn in B; try contradiction; cbn [binarith_case_to_lean].
  all: destruct x1, x2; cbn [val_of_lean]; scalar_red;
    lazy beta iota zeta delta [L.Option_inst1_recl L.LeanCodegen_CompCert_V318_Concrete_Value_recl
      L.LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_recl]; scalar_red.
  all: lazymatch goal with
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord32 _ _ _ _) = _ =>
        first [exact (H32 Signed _ _) | exact (H32 Unsigned _ _)]
    | |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Scalar_evaluateWord64 _ _ _ _) = _ =>
        first [exact (H64 Signed _ _) | exact (H64 Unsigned _ _)]
    | |- _ => reflexivity
    end.
Qed.

Theorem binary_division_match c ce s m op (v1 v2 : LValue) t1 t2 :
  mem_match s m -> word_division op = true -> binarith_word (classify_binarith t1 t2) ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce op (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W B. destruct op; try discriminate W; cbn [sem_binary_operation];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; cbn [binary_operation_to_lean]; scalar_red.
  - unfold sem_div. apply (binaryArithmetic_callbacks_match c s m Odiv _ _ _ _ v1 v2 t1 t2 M B);
      intros [|] a b; [exact (word32_divs_match a b) | exact (word32_divu_match a b)
                       | exact (word64_divs_match a b) | exact (word64_divu_match a b)].
  - unfold sem_mod. apply (binaryArithmetic_callbacks_match c s m Omod _ _ _ _ v1 v2 t1 t2 M B);
      intros [|] a b; [exact (word32_mods_match a b) | exact (word32_modu_match a b)
                       | exact (word64_mods_match a b) | exact (word64_modu_match a b)].
Qed.
