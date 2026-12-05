(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's Clight expressions ([Clight.expr]),
    with their operators and constants, and the imported Lean model
    [LeanCodegen.CompCert.V318.Clight.Expr] (the overview is in README.md,
    "What it checks").

    Integer constants correspond through their unsigned value
    ([Int.unsigned] against the [Fin] value of Lean's [UInt32]), float
    constants through their bits ([Float.to_bits] and [Float32.to_bits]),
    as in the exporter's [to_expr] (audit/compcert/LeanClightRepresentation.v).
    No proof computes a Lean numeral above 64: the bounds [2 ^ 32] and
    [2 ^ 64] of [UInt32] and [UInt64] are related to [N] by the equations
    of the imported [Nat.add], [Nat.mul] and [Nat.pow]. *)
From Stdlib Require Import ZArith NArith Lia.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types.

Local Abbreviation LUInt32 := Bridge.ImportStep.UInt32.
Local Abbreviation LUInt64 := Bridge.ImportStep.UInt64.
Local Abbreviation LUnaryOperation := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation.
Local Abbreviation LBinaryOperation := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation.
Local Abbreviation LExpr := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr.

(** * Lean's [Nat] arithmetic against [N] *)

Lemma N_of_Nat_succ (n : Lean.Nat) : Lean.N_of_Nat (Lean.Nat_succ n) = N.succ (Lean.N_of_Nat n).
Proof. unfold Lean.N_of_Nat. cbn [Lean.nat_of_Nat]. apply Nat2N.inj_succ. Qed.

Lemma N_of_Nat_add (a b : Lean.Nat) :
  Lean.N_of_Nat (Bridge.ImportStep.Nat_add a b) = (Lean.N_of_Nat a + Lean.N_of_Nat b)%N.
Proof.
  induction b as [|b IH].
  - change (Bridge.ImportStep.Nat_add a Lean.Nat_zero) with a.
    change (Lean.N_of_Nat Lean.Nat_zero) with 0%N. lia.
  - change (Bridge.ImportStep.Nat_add a (Lean.Nat_succ b))
      with (Lean.Nat_succ (Bridge.ImportStep.Nat_add a b)).
    rewrite !N_of_Nat_succ, IH. lia.
Qed.

Lemma N_of_Nat_mul (a b : Lean.Nat) :
  Lean.N_of_Nat (Bridge.ImportStep.Nat_mul a b) = (Lean.N_of_Nat a * Lean.N_of_Nat b)%N.
Proof.
  induction b as [|b IH].
  - change (Bridge.ImportStep.Nat_mul a Lean.Nat_zero) with Lean.Nat_zero.
    change (Lean.N_of_Nat Lean.Nat_zero) with 0%N. lia.
  - change (Bridge.ImportStep.Nat_mul a (Lean.Nat_succ b))
      with (Bridge.ImportStep.Nat_add (Bridge.ImportStep.Nat_mul a b) a).
    rewrite N_of_Nat_add, IH, N_of_Nat_succ, N.mul_succ_r. reflexivity.
Qed.

Lemma N_of_Nat_pow (a b : Lean.Nat) :
  Lean.N_of_Nat (Bridge.ImportStep.Nat_pow a b) = (Lean.N_of_Nat a ^ Lean.N_of_Nat b)%N.
Proof.
  induction b as [|b IH].
  - change (Bridge.ImportStep.Nat_pow a Lean.Nat_zero) with (Lean.Nat_succ Lean.Nat_zero). reflexivity.
  - change (Bridge.ImportStep.Nat_pow a (Lean.Nat_succ b))
      with (Bridge.ImportStep.Nat_mul (Bridge.ImportStep.Nat_pow a b) a).
    rewrite N_of_Nat_mul, IH, N_of_Nat_succ, N.pow_succ_r'. apply N.mul_comm.
Qed.

(** * [UInt32] and [UInt64] *)

(** The bound [2 ^ n] of the [Fin] of Lean's [BitVec n]. *)
Definition bitvec_modulus (n : Lean.Nat) : Lean.Nat :=
  Bridge.ImportStep.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat
    (Bridge.ImportStep.instHPow_inst3 Lean.Nat Lean.Nat
       (Bridge.ImportStep.instPowNat_inst1 Lean.Nat Bridge.ImportStep.instNatPowNat))
    (Bridge.ImportStep.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
       (Bridge.ImportStep.instOfNatNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))))
    n.

Lemma N_of_Nat_bitvec_modulus (n : Lean.Nat) :
  Lean.N_of_Nat (bitvec_modulus n) = (2 ^ Lean.N_of_Nat n)%N.
Proof.
  change (bitvec_modulus n)
    with (Bridge.ImportStep.Nat_pow (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)) n).
  rewrite N_of_Nat_pow. reflexivity.
Qed.

Lemma bitvec_lt (n v : Lean.Nat) :
  (Lean.N_of_Nat v < 2 ^ Lean.N_of_Nat n)%N -> Lean.Nat_le (Lean.Nat_succ v) (bitvec_modulus n).
Proof.
  intros h.
  assert (E : bitvec_modulus n = Lean.Nat_of_N (2 ^ Lean.N_of_Nat n)).
  { rewrite <- N_of_Nat_bitvec_modulus. symmetry. apply Nat_of_N_of_Nat. }
  rewrite E. apply Lean.Nat_lt_to_N_l. apply N.ltb_lt. exact h.
Qed.

Lemma bitvec_lt_inv (n v : Lean.Nat) :
  Lean.Nat_le (Lean.Nat_succ v) (bitvec_modulus n) -> (Lean.N_of_Nat v < 2 ^ Lean.N_of_Nat n)%N.
Proof.
  intros h. apply Lean.Nat_le_nat_le' in h.
  rewrite <- N_of_Nat_bitvec_modulus. unfold Lean.N_of_Nat.
  change (Lean.nat_of_Nat (Lean.Nat_succ v)) with (S (Lean.nat_of_Nat v)) in h.
  lia.
Qed.

Lemma fin_ext (n v w : Lean.Nat) (p : Lean.Nat_le (Lean.Nat_succ v) n)
  (q : Lean.Nat_le (Lean.Nat_succ w) n) : v = w -> Lean.Fin_mk n v p = Lean.Fin_mk n w q.
Proof. intros ->. reflexivity. Qed.

Lemma unsigned_lt (z : Z) (k : N) (w : Lean.Nat) :
  Lean.N_of_Nat w = k -> (0 <= z < 2 ^ Z.of_N k)%Z ->
  (Lean.N_of_Nat (Lean.Nat_of_N (Z.to_N z)) < 2 ^ Lean.N_of_Nat w)%N.
Proof.
  intros -> [h0 h1]. rewrite N_of_Nat_of_N. apply N2Z.inj_lt.
  rewrite Z2N.id by exact h0. rewrite N2Z.inj_pow. exact h1.
Qed.

Lemma int_range (i : int) : (0 <= Int.unsigned i < 2 ^ Z.of_N 32)%Z.
Proof. exact (Int.unsigned_range i). Qed.
Lemma int64_range (i : int64) : (0 <= Int64.unsigned i < 2 ^ Z.of_N 64)%Z.
Proof. exact (Int64.unsigned_range i). Qed.

(** The widths 32 and 64 of [UInt32] and [UInt64], as the numerals of their types. *)
Definition uint32_width : Lean.Nat :=
  Bridge.ImportStep.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_of_N 32)
    (Bridge.ImportStep.instOfNatNat (Lean.Nat_of_N 32)).
Definition uint64_width : Lean.Nat :=
  Bridge.ImportStep.OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_of_N 64)
    (Bridge.ImportStep.instOfNatNat (Lean.Nat_of_N 64)).

(** Unfold these first in conversions: otherwise the unifier may unfold
    [Nat.pow] and compute [2 ^ 32] in unary. *)
Strategy expand [bitvec_modulus uint32_width uint64_width].

(** [UInt32] versus [int]: the unsigned value. *)
Definition uint32_to_lean (i : int) : LUInt32 :=
  Bridge.ImportStep.UInt32_ofBitVec (Bridge.ImportStep.BitVec_ofFin _
    (Lean.Fin_mk _ (Lean.Nat_of_N (Z.to_N (Int.unsigned i)))
       (bitvec_lt uint32_width _ (unsigned_lt _ 32 uint32_width eq_refl (int_range i))))).
Definition uint32_of_lean (u : LUInt32) : int :=
  Int.repr (Z.of_N (Lean.N_of_Nat (Lean.val _ (Bridge.ImportStep.toFin _ (Bridge.ImportStep.toBitVec u))))).

(** [UInt64] versus [int64]: the unsigned value. *)
Definition uint64_to_lean (i : int64) : LUInt64 :=
  Bridge.ImportStep.UInt64_ofBitVec (Bridge.ImportStep.BitVec_ofFin _
    (Lean.Fin_mk _ (Lean.Nat_of_N (Z.to_N (Int64.unsigned i)))
       (bitvec_lt uint64_width _ (unsigned_lt _ 64 uint64_width eq_refl (int64_range i))))).
Definition uint64_of_lean (u : LUInt64) : int64 :=
  Int64.repr (Z.of_N (Lean.N_of_Nat (Lean.val _ (Bridge.ImportStep.toFin _ (Bridge.ImportStep.toBitVec0 u))))).

Lemma uint32_of_to (i : int) : uint32_of_lean (uint32_to_lean i) = i.
Proof.
  unfold uint32_of_lean, uint32_to_lean. cbn [Lean.val Bridge.ImportStep.toFin Bridge.ImportStep.toBitVec].
  rewrite N_of_Nat_of_N, Z2N.id by apply (Int.unsigned_range i). apply Int.repr_unsigned.
Qed.

Lemma uint64_of_to (i : int64) : uint64_of_lean (uint64_to_lean i) = i.
Proof.
  unfold uint64_of_lean, uint64_to_lean. cbn [Lean.val Bridge.ImportStep.toFin Bridge.ImportStep.toBitVec0].
  rewrite N_of_Nat_of_N, Z2N.id by apply (Int64.unsigned_range i). apply Int64.repr_unsigned.
Qed.

Lemma uint32_to_of (u : LUInt32) : uint32_to_lean (uint32_of_lean u) = u.
Proof.
  destruct u as [[[v h]]]. unfold uint32_of_lean, uint32_to_lean.
  cbn [Lean.val Bridge.ImportStep.toFin Bridge.ImportStep.toBitVec].
  f_equal. f_equal. apply fin_ext.
  pose proof (bitvec_lt_inv _ _ h) as b.
  change (Lean.N_of_Nat _) with 32%N in b at 2.
  rewrite Int.unsigned_repr, N2Z.id by (change Int.max_unsigned with (2 ^ 32 - 1)%Z; lia).
  apply Nat_of_N_of_Nat.
Qed.

Lemma uint64_to_of (u : LUInt64) : uint64_to_lean (uint64_of_lean u) = u.
Proof.
  destruct u as [[[v h]]]. unfold uint64_of_lean, uint64_to_lean.
  cbn [Lean.val Bridge.ImportStep.toFin Bridge.ImportStep.toBitVec0].
  f_equal. f_equal. apply fin_ext.
  pose proof (bitvec_lt_inv _ _ h) as b.
  change (Lean.N_of_Nat _) with 64%N in b at 2.
  rewrite Int64.unsigned_repr, N2Z.id by (change Int64.max_unsigned with (2 ^ 64 - 1)%Z; lia).
  apply Nat_of_N_of_Nat.
Qed.

(** * Operators *)

Definition unary_operation_to_lean (op : unary_operation) : LUnaryOperation :=
  match op with
  | Onotbool => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_notBool
  | Onotint => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_notInt
  | Oneg => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_neg
  | Oabsfloat => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_absFloat
  end.
Definition unary_operation_of_lean (op : LUnaryOperation) : unary_operation :=
  match op with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_notBool => Onotbool
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_notInt => Onotint
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_neg => Oneg
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_UnaryOperation_absFloat => Oabsfloat
  end.

Lemma unary_operation_of_to op : unary_operation_of_lean (unary_operation_to_lean op) = op.
Proof. destruct op; reflexivity. Qed.
Lemma unary_operation_to_of op : unary_operation_to_lean (unary_operation_of_lean op) = op.
Proof. destruct op; reflexivity. Qed.

Definition binary_operation_to_lean (op : binary_operation) : LBinaryOperation :=
  match op with
  | Oadd => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_add
  | Osub => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_sub
  | Omul => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_mul
  | Odiv => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_div
  | Omod => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_mod
  | Oand => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_and
  | Oor => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_or
  | Oxor => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_xor
  | Oshl => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_shiftLeft
  | Oshr => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_shiftRight
  | Oeq => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_equal
  | One => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_notEqual
  | Olt => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_less
  | Ogt => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_greater
  | Ole => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_lessEqual
  | Oge => Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_greaterEqual
  end.
Definition binary_operation_of_lean (op : LBinaryOperation) : binary_operation :=
  match op with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_add => Oadd
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_sub => Osub
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_mul => Omul
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_div => Odiv
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_mod => Omod
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_and => Oand
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_or => Oor
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_xor => Oxor
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_shiftLeft => Oshl
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_shiftRight => Oshr
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_equal => Oeq
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_notEqual => One
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_less => Olt
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_greater => Ogt
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_lessEqual => Ole
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_BinaryOperation_greaterEqual => Oge
  end.

Lemma binary_operation_of_to op : binary_operation_of_lean (binary_operation_to_lean op) = op.
Proof. destruct op; reflexivity. Qed.
Lemma binary_operation_to_of op : binary_operation_to_lean (binary_operation_of_lean op) = op.
Proof. destruct op; reflexivity. Qed.

(** * Expressions *)

Fixpoint expr_to_lean (e : expr) : LExpr :=
  match e with
  | Econst_int i t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constInt (uint32_to_lean i) (type_to_lean t)
  | Econst_float f t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constFloat
        (uint64_to_lean (Float.to_bits f)) (type_to_lean t)
  | Econst_single f t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constSingle
        (uint32_to_lean (Float32.to_bits f)) (type_to_lean t)
  | Econst_long i t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constLong (uint64_to_lean i) (type_to_lean t)
  | Evar x t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_variable (positive_to_lean x) (type_to_lean t)
  | Etempvar x t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_tempVariable (positive_to_lean x) (type_to_lean t)
  | Ederef a t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_dereference (expr_to_lean a) (type_to_lean t)
  | Eaddrof a t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_addressOf (expr_to_lean a) (type_to_lean t)
  | Eunop op a t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_unary
        (unary_operation_to_lean op) (expr_to_lean a) (type_to_lean t)
  | Ebinop op a b t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_binary
        (binary_operation_to_lean op) (expr_to_lean a) (expr_to_lean b) (type_to_lean t)
  | Ecast a t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_cast (expr_to_lean a) (type_to_lean t)
  | Efield a x t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_field
        (expr_to_lean a) (positive_to_lean x) (type_to_lean t)
  | Esizeof t' t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_sizeOf (type_to_lean t') (type_to_lean t)
  | Ealignof t' t =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_alignOf (type_to_lean t') (type_to_lean t)
  end.

Fixpoint expr_of_lean (e : LExpr) : expr :=
  match e with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constInt i t =>
      Econst_int (uint32_of_lean i) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constFloat b t =>
      Econst_float (Float.of_bits (uint64_of_lean b)) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constSingle b t =>
      Econst_single (Float32.of_bits (uint32_of_lean b)) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_constLong i t =>
      Econst_long (uint64_of_lean i) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_variable x t =>
      Evar (positive_of_lean x) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_tempVariable x t =>
      Etempvar (positive_of_lean x) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_dereference a t =>
      Ederef (expr_of_lean a) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_addressOf a t =>
      Eaddrof (expr_of_lean a) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_unary op a t =>
      Eunop (unary_operation_of_lean op) (expr_of_lean a) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_binary op a b t =>
      Ebinop (binary_operation_of_lean op) (expr_of_lean a) (expr_of_lean b) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_cast a t =>
      Ecast (expr_of_lean a) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_field a x t =>
      Efield (expr_of_lean a) (positive_of_lean x) (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_sizeOf t' t =>
      Esizeof (type_of_lean t') (type_of_lean t)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr_alignOf t' t =>
      Ealignof (type_of_lean t') (type_of_lean t)
  end.

Lemma expr_of_to (e : expr) : expr_of_lean (expr_to_lean e) = e.
Proof.
  induction e; cbn [expr_to_lean expr_of_lean];
    rewrite ?uint32_of_to, ?uint64_of_to, ?Float.of_to_bits, ?Float32.of_to_bits,
      ?positive_of_to, ?type_of_to, ?unary_operation_of_to, ?binary_operation_of_to;
    congruence.
Qed.

Lemma expr_to_of (e : LExpr) : expr_to_lean (expr_of_lean e) = e.
Proof.
  induction e; cbn [expr_to_lean expr_of_lean];
    rewrite ?Float.to_of_bits, ?Float32.to_of_bits, ?uint32_to_of, ?uint64_to_of,
      ?positive_to_of, ?type_to_of, ?unary_operation_to_of, ?binary_operation_to_of;
    congruence.
Qed.

(** [expr_to_lean] is a bijection. *)
Lemma expr_to_lean_injective e1 e2 : expr_to_lean e1 = expr_to_lean e2 -> e1 = e2.
Proof. intro h. rewrite <- (expr_of_to e1), <- (expr_of_to e2), h. reflexivity. Qed.
Lemma expr_to_lean_surjective e : exists u, expr_to_lean u = e.
Proof. exists (expr_of_lean e). apply expr_to_of. Qed.
