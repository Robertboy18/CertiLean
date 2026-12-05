(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's Clight types ([Ctypes.type]) and the
    imported Lean model [LeanCodegen.CompCert.V318.Clight.CType]. *)
From Stdlib Require Import ZArith NArith Lia.
From compcert Require Import Coqlib AST Ctypes.
From LeanImport Require Lean.
Require Import Bridge.ImportStep.

Local Abbreviation LBool := Bridge.ImportStep.Bool.
Local Abbreviation LNat := Lean.Nat.
Local Abbreviation LInt := Bridge.ImportStep.Int.
Local Abbreviation LOption := Option_inst1.
Local Abbreviation LList := List_inst1.
Local Abbreviation LPositive := LeanCodegen_CompCert_V318_Clight_Positive.
Local Abbreviation LIntSize := LeanCodegen_CompCert_V318_Clight_IntSize.
Local Abbreviation LSignedness := LeanCodegen_CompCert_V318_Clight_Signedness.
Local Abbreviation LFloatSize := LeanCodegen_CompCert_V318_Clight_FloatSize.
Local Abbreviation LAttr := LeanCodegen_CompCert_V318_Clight_Attr.
Local Abbreviation LCC := LeanCodegen_CompCert_V318_Clight_CallingConvention.
Local Abbreviation LCType := LeanCodegen_CompCert_V318_Clight_CType.

(** * Base types *)

Definition bool_to_lean (b : bool) : LBool := if b then Bool_true else Bool_false.
Definition bool_of_lean (b : LBool) : bool :=
  match b with Bool_true => true | Bool_false => false end.

Lemma bool_of_to (b : bool) : bool_of_lean (bool_to_lean b) = b.
Proof. destruct b; reflexivity. Qed.
Lemma bool_to_of (b : LBool) : bool_to_lean (bool_of_lean b) = b.
Proof. destruct b; reflexivity. Qed.

Definition option_to_lean {A B} (f : A -> B) (o : option A) : LOption B :=
  match o with Some a => Option_some_inst1 _ (f a) | None => Option_none_inst1 _ end.
Definition option_of_lean {A B} (f : A -> B) (o : LOption A) : option B :=
  match o with Option_some_inst1 _ a => Some (f a) | Option_none_inst1 _ => None end.

Lemma option_of_to {A B} (f : A -> B) (g : B -> A) (h : forall a, g (f a) = a) o :
  option_of_lean g (option_to_lean f o) = o.
Proof. destruct o; cbn; rewrite ?h; reflexivity. Qed.
Lemma option_to_of {A B} (f : A -> B) (g : B -> A) (h : forall b, f (g b) = b) o :
  option_to_lean f (option_of_lean g o) = o.
Proof. destruct o; cbn; rewrite ?h; reflexivity. Qed.

Lemma N_of_Nat_of_N (n : N) : Lean.N_of_Nat (Lean.Nat_of_N n) = n.
Proof. unfold Lean.N_of_Nat, Lean.Nat_of_N. rewrite Lean.nat2Natid. apply N2Nat.id. Qed.
Lemma Nat_of_N_of_Nat (n : LNat) : Lean.Nat_of_N (Lean.N_of_Nat n) = n.
Proof. unfold Lean.N_of_Nat, Lean.Nat_of_N. rewrite Nat2N.id. apply Lean.Nat2natid. Qed.

(** [Z] versus Lean's [Int] ([ofNat n] is [n], [negSucc n] is [-(n+1)]). *)
Definition Z_to_lean (z : Z) : LInt :=
  match z with
  | Z0 => Int_ofNat Lean.Nat_zero
  | Zpos p => Int_ofNat (Lean.Nat_of_N (Npos p))
  | Zneg p => Int_negSucc (Lean.Nat_of_N (Pos.pred_N p))
  end.
Definition Z_of_lean (i : LInt) : Z :=
  match i with
  | Int_ofNat n => Z.of_N (Lean.N_of_Nat n)
  | Int_negSucc n => Z.opp (Z.succ (Z.of_N (Lean.N_of_Nat n)))
  end.

Lemma Z_of_to (z : Z) : Z_of_lean (Z_to_lean z) = z.
Proof.
  destruct z as [|p|p]; cbn [Z_to_lean Z_of_lean].
  - reflexivity.
  - rewrite N_of_Nat_of_N. reflexivity.
  - rewrite N_of_Nat_of_N. destruct (Pos.succ_pred_or p) as [->|<-].
    + reflexivity.
    + rewrite Pos.pred_N_succ. lia.
Qed.

Lemma Z_to_of (i : LInt) : Z_to_lean (Z_of_lean i) = i.
Proof.
  destruct i as [n|n]; cbn [Z_of_lean].
  - rewrite <- (Nat_of_N_of_Nat n) at 2.
    destruct (Lean.N_of_Nat n) as [|p]; reflexivity.
  - rewrite <- (Nat_of_N_of_Nat n) at 2.
    destruct (Lean.N_of_Nat n) as [|p]; cbn [Z.of_N Z.succ Z.opp Z.add Z_to_lean].
    + reflexivity.
    + rewrite Pos.add_1_r, Pos.pred_N_succ. reflexivity.
Qed.

(** [positive] versus the Lean model's [Positive] (same binary shape). *)
Fixpoint positive_to_lean (p : positive) : LPositive :=
  match p with
  | xH => LeanCodegen_CompCert_V318_Clight_Positive_one
  | xO q => LeanCodegen_CompCert_V318_Clight_Positive_bit0 (positive_to_lean q)
  | xI q => LeanCodegen_CompCert_V318_Clight_Positive_bit1 (positive_to_lean q)
  end.
Fixpoint positive_of_lean (p : LPositive) : positive :=
  match p with
  | LeanCodegen_CompCert_V318_Clight_Positive_one => xH
  | LeanCodegen_CompCert_V318_Clight_Positive_bit0 q => xO (positive_of_lean q)
  | LeanCodegen_CompCert_V318_Clight_Positive_bit1 q => xI (positive_of_lean q)
  end.
Lemma positive_of_to p : positive_of_lean (positive_to_lean p) = p.
Proof. induction p; cbn; congruence. Qed.
Lemma positive_to_of p : positive_to_lean (positive_of_lean p) = p.
Proof. induction p; cbn; congruence. Qed.

(** * Type components *)

Definition intsize_to_lean (s : intsize) : LIntSize :=
  match s with
  | I8 => LeanCodegen_CompCert_V318_Clight_IntSize_i8
  | I16 => LeanCodegen_CompCert_V318_Clight_IntSize_i16
  | I32 => LeanCodegen_CompCert_V318_Clight_IntSize_i32
  | IBool => LeanCodegen_CompCert_V318_Clight_IntSize_ibool
  end.
Definition intsize_of_lean (s : LIntSize) : intsize :=
  match s with
  | LeanCodegen_CompCert_V318_Clight_IntSize_i8 => I8
  | LeanCodegen_CompCert_V318_Clight_IntSize_i16 => I16
  | LeanCodegen_CompCert_V318_Clight_IntSize_i32 => I32
  | LeanCodegen_CompCert_V318_Clight_IntSize_ibool => IBool
  end.
Lemma intsize_of_to s : intsize_of_lean (intsize_to_lean s) = s.
Proof. destruct s; reflexivity. Qed.
Lemma intsize_to_of s : intsize_to_lean (intsize_of_lean s) = s.
Proof. destruct s; reflexivity. Qed.

Definition signedness_to_lean (s : signedness) : LSignedness :=
  match s with
  | Signed => LeanCodegen_CompCert_V318_Clight_Signedness_signed
  | Unsigned => LeanCodegen_CompCert_V318_Clight_Signedness_unsigned
  end.
Definition signedness_of_lean (s : LSignedness) : signedness :=
  match s with
  | LeanCodegen_CompCert_V318_Clight_Signedness_signed => Signed
  | LeanCodegen_CompCert_V318_Clight_Signedness_unsigned => Unsigned
  end.
Lemma signedness_of_to s : signedness_of_lean (signedness_to_lean s) = s.
Proof. destruct s; reflexivity. Qed.
Lemma signedness_to_of s : signedness_to_lean (signedness_of_lean s) = s.
Proof. destruct s; reflexivity. Qed.

Definition floatsize_to_lean (s : floatsize) : LFloatSize :=
  match s with
  | F32 => LeanCodegen_CompCert_V318_Clight_FloatSize_f32
  | F64 => LeanCodegen_CompCert_V318_Clight_FloatSize_f64
  end.
Definition floatsize_of_lean (s : LFloatSize) : floatsize :=
  match s with
  | LeanCodegen_CompCert_V318_Clight_FloatSize_f32 => F32
  | LeanCodegen_CompCert_V318_Clight_FloatSize_f64 => F64
  end.
Lemma floatsize_of_to s : floatsize_of_lean (floatsize_to_lean s) = s.
Proof. destruct s; reflexivity. Qed.
Lemma floatsize_to_of s : floatsize_to_lean (floatsize_of_lean s) = s.
Proof. destruct s; reflexivity. Qed.

Definition attr_to_lean (a : Ctypes.attr) : LAttr :=
  LeanCodegen_CompCert_V318_Clight_Attr_mk (bool_to_lean (attr_volatile a))
    (option_to_lean Lean.Nat_of_N (attr_alignas a)).
Definition attr_of_lean (a : LAttr) : Ctypes.attr :=
  mk_attr (bool_of_lean (volatile a)) (option_of_lean Lean.N_of_Nat (alignAs a)).
Lemma attr_of_to a : attr_of_lean (attr_to_lean a) = a.
Proof.
  destruct a; unfold attr_of_lean, attr_to_lean; cbn.
  rewrite bool_of_to, (option_of_to _ _ N_of_Nat_of_N). reflexivity.
Qed.
Lemma attr_to_of a : attr_to_lean (attr_of_lean a) = a.
Proof.
  unfold attr_of_lean, attr_to_lean; cbn.
  rewrite bool_to_of, (option_to_of _ _ Nat_of_N_of_Nat). reflexivity.
Qed.

Definition cc_to_lean (c : calling_convention) : LCC :=
  LeanCodegen_CompCert_V318_Clight_CallingConvention_mk
    (option_to_lean Z_to_lean (cc_vararg c)) (bool_to_lean (cc_unproto c))
    (bool_to_lean (cc_structret c)).
Definition cc_of_lean (c : LCC) : calling_convention :=
  mkcallconv (option_of_lean Z_of_lean (varArg c)) (bool_of_lean (unprototyped c))
    (bool_of_lean (structReturn c)).
Lemma cc_of_to c : cc_of_lean (cc_to_lean c) = c.
Proof.
  destruct c; unfold cc_of_lean, cc_to_lean; cbn.
  rewrite !bool_of_to, (option_of_to _ _ Z_of_to). reflexivity.
Qed.
Lemma cc_to_of c : cc_to_lean (cc_of_lean c) = c.
Proof.
  unfold cc_of_lean, cc_to_lean; cbn.
  rewrite !bool_to_of, (option_to_of _ _ Z_to_of). reflexivity.
Qed.

(** * Types

    Both sides are nested inductives: CompCert 3.18's [Tfunction] takes a
    [list type], the Lean model's [CType.function] a [List CType].  Each
    translation uses an inner fixpoint over the list, which Rocq's guard
    checker accepts. *)

Fixpoint type_to_lean (t : type) : LCType :=
  match t with
  | Tvoid => LeanCodegen_CompCert_V318_Clight_CType_void
  | Tint sz sg a => LeanCodegen_CompCert_V318_Clight_CType_int (intsize_to_lean sz)
      (signedness_to_lean sg) (attr_to_lean a)
  | Tlong sg a => LeanCodegen_CompCert_V318_Clight_CType_long (signedness_to_lean sg)
      (attr_to_lean a)
  | Tfloat sz a => LeanCodegen_CompCert_V318_Clight_CType_float (floatsize_to_lean sz)
      (attr_to_lean a)
  | Tpointer e a => LeanCodegen_CompCert_V318_Clight_CType_pointer (type_to_lean e)
      (attr_to_lean a)
  | Tarray e n a => LeanCodegen_CompCert_V318_Clight_CType_array (type_to_lean e)
      (Z_to_lean n) (attr_to_lean a)
  | Tfunction args res cc => LeanCodegen_CompCert_V318_Clight_CType_function
      ((fix go (l : list type) : LList LCType :=
          match l with
          | nil => List_nil_inst1 _
          | cons x xs => List_cons_inst1 _ (type_to_lean x) (go xs)
          end) args)
      (type_to_lean res) (cc_to_lean cc)
  | Tstruct id a => LeanCodegen_CompCert_V318_Clight_CType_struct (positive_to_lean id)
      (attr_to_lean a)
  | Tunion id a => LeanCodegen_CompCert_V318_Clight_CType_union (positive_to_lean id)
      (attr_to_lean a)
  end.

Fixpoint typelist_to_lean (l : list type) : LList LCType :=
  match l with
  | nil => List_nil_inst1 _
  | cons x xs => List_cons_inst1 _ (type_to_lean x) (typelist_to_lean xs)
  end.

Lemma type_to_lean_function args res cc :
  type_to_lean (Tfunction args res cc) =
  LeanCodegen_CompCert_V318_Clight_CType_function (typelist_to_lean args)
    (type_to_lean res) (cc_to_lean cc).
Proof. reflexivity. Qed.

Fixpoint type_of_lean (t : LCType) : type :=
  match t with
  | LeanCodegen_CompCert_V318_Clight_CType_void => Tvoid
  | LeanCodegen_CompCert_V318_Clight_CType_int sz sg a =>
      Tint (intsize_of_lean sz) (signedness_of_lean sg) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_long sg a =>
      Tlong (signedness_of_lean sg) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_float sz a =>
      Tfloat (floatsize_of_lean sz) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_pointer e a =>
      Tpointer (type_of_lean e) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_array e n a =>
      Tarray (type_of_lean e) (Z_of_lean n) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_function args res cc =>
      Tfunction
        ((fix go (l : LList LCType) : list type :=
            match l with
            | List_nil_inst1 _ => nil
            | List_cons_inst1 _ x xs => cons (type_of_lean x) (go xs)
            end) args)
        (type_of_lean res) (cc_of_lean cc)
  | LeanCodegen_CompCert_V318_Clight_CType_struct id a =>
      Tstruct (positive_of_lean id) (attr_of_lean a)
  | LeanCodegen_CompCert_V318_Clight_CType_union id a =>
      Tunion (positive_of_lean id) (attr_of_lean a)
  end.

Fixpoint typelist_of_lean (l : LList LCType) : list type :=
  match l with
  | List_nil_inst1 _ => nil
  | List_cons_inst1 _ x xs => cons (type_of_lean x) (typelist_of_lean xs)
  end.

Lemma type_of_lean_function args res cc :
  type_of_lean (LeanCodegen_CompCert_V318_Clight_CType_function args res cc) =
  Tfunction (typelist_of_lean args) (type_of_lean res) (cc_of_lean cc).
Proof. reflexivity. Qed.

(** [type_of_lean] is a left inverse of [type_to_lean] (nested induction on
    CompCert's [type], written as a fixpoint with an inner list induction). *)
Fixpoint type_of_to (t : type) : type_of_lean (type_to_lean t) = t.
Proof.
  destruct t as [| | | | | |args res cc| |];
    try (rewrite type_to_lean_function, type_of_lean_function);
    cbn [type_to_lean type_of_lean];
    rewrite ?intsize_of_to, ?signedness_of_to, ?floatsize_of_to, ?attr_of_to,
      ?Z_of_to, ?positive_of_to, ?cc_of_to; try reflexivity;
    try (f_equal; apply type_of_to).
  f_equal; [| apply type_of_to].
  induction args as [|x xs IH]; [reflexivity|].
  cbn [typelist_to_lean typelist_of_lean]. rewrite type_of_to, IH. reflexivity.
Qed.

(** [type_of_lean] is a right inverse of [type_to_lean] (nested induction on the
    imported Lean [CType]). *)
Fixpoint type_to_of (t : LCType) : type_to_lean (type_of_lean t) = t.
Proof.
  destruct t as [| | | | | |args res cc| |];
    try (rewrite type_of_lean_function, type_to_lean_function);
    cbn [type_to_lean type_of_lean];
    rewrite ?intsize_to_of, ?signedness_to_of, ?floatsize_to_of, ?attr_to_of,
      ?Z_to_of, ?positive_to_of, ?cc_to_of; try reflexivity;
    try (f_equal; apply type_to_of).
  f_equal; [| apply type_to_of].
  induction args as [|x xs IH]; [reflexivity|].
  cbn [typelist_to_lean typelist_of_lean]. rewrite type_to_of, IH. reflexivity.
Qed.

Lemma typelist_of_to (l : list type) : typelist_of_lean (typelist_to_lean l) = l.
Proof. induction l; cbn; rewrite ?type_of_to; congruence. Qed.
Lemma typelist_to_of (l : LList LCType) : typelist_to_lean (typelist_of_lean l) = l.
Proof. induction l; cbn; rewrite ?type_to_of; congruence. Qed.

(** [type_to_lean] is a bijection. *)
Lemma type_to_lean_injective t1 t2 : type_to_lean t1 = type_to_lean t2 -> t1 = t2.
Proof. intro h. rewrite <- (type_of_to t1), <- (type_of_to t2), h. reflexivity. Qed.
Lemma type_to_lean_surjective t : exists u, type_to_lean u = t.
Proof. exists (type_of_lean t). apply type_to_of. Qed.
