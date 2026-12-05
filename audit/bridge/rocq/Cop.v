(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The Cop classification functions of the Lean model, re-checked by Rocq's
   kernel (ImportStep.v), are equal to CompCert 3.18's on every input: for
   each function [f] of cfrontend/Cop.v and its Lean counterpart [F],

     F (type_to_lean t1) ... = case_to_lean (f t1 ...),

   where [type_to_lean] is the bijection of Types.v and [case_to_lean] the
   bijection between CompCert's case type and the Lean one defined here (each
   with its two round-trip lemmas).  The section "Case types" gives them
   for every case type but classify_bool_cases, which comes first. *)
From Stdlib Require Import ZArith NArith.
From compcert Require Import Coqlib AST Ctypes Cop.
From LeanImport Require Lean.
Require Import Bridge.ImportStep Bridge.Types.

(** * classify_bool *)

Local Abbreviation LBoolCase := LeanCodegen_CompCert_V318_Concrete_BoolCase.

Definition bool_case_to_lean (c : classify_bool_cases) : LBoolCase :=
  match c with
  | bool_case_i => LeanCodegen_CompCert_V318_Concrete_BoolCase_int
  | bool_case_l => LeanCodegen_CompCert_V318_Concrete_BoolCase_long
  | bool_case_f => LeanCodegen_CompCert_V318_Concrete_BoolCase_float
  | bool_case_s => LeanCodegen_CompCert_V318_Concrete_BoolCase_single
  | bool_default => LeanCodegen_CompCert_V318_Concrete_BoolCase_default
  end.
Definition bool_case_of_lean (c : LBoolCase) : classify_bool_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_BoolCase_int => bool_case_i
  | LeanCodegen_CompCert_V318_Concrete_BoolCase_long => bool_case_l
  | LeanCodegen_CompCert_V318_Concrete_BoolCase_float => bool_case_f
  | LeanCodegen_CompCert_V318_Concrete_BoolCase_single => bool_case_s
  | LeanCodegen_CompCert_V318_Concrete_BoolCase_default => bool_default
  end.
Lemma bool_case_of_to c : bool_case_of_lean (bool_case_to_lean c) = c.
Proof. destruct c; reflexivity. Qed.
Lemma bool_case_to_of c : bool_case_to_lean (bool_case_of_lean c) = c.
Proof. destruct c; reflexivity. Qed.

Lemma noattr_to_lean : attr_to_lean noattr = LeanCodegen_CompCert_V318_Clight_noAttr.
Proof. reflexivity. Qed.

Theorem removeAttributes_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_removeAttributes (type_to_lean t) =
  type_to_lean (remove_attributes t).
Proof. destruct t; reflexivity. Qed.

Theorem typeConversion_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_typeConversion (type_to_lean t) =
  type_to_lean (typeconv t).
Proof. destruct t as [|[]| | | | | | |]; reflexivity. Qed.

Theorem classifyBool_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyBool (type_to_lean t) =
  bool_case_to_lean (classify_bool t).
Proof. destruct t as [|[]| |[]| | | | |]; reflexivity. Qed.

(** * Case types *)

Local Transparent intsize_eq signedness_eq floatsize_eq.

(** [classify_cast_cases] and Lean [CastCase]. *)
Definition cast_case_to_lean (c : classify_cast_cases) : LeanCodegen_CompCert_V318_Concrete_CastCase :=
  match c with
  | cast_case_pointer => LeanCodegen_CompCert_V318_Concrete_CastCase_pointer
  | cast_case_i2i x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_intToInt (intsize_to_lean x0) (signedness_to_lean x1)
  | cast_case_f2f => LeanCodegen_CompCert_V318_Concrete_CastCase_floatToFloat
  | cast_case_s2s => LeanCodegen_CompCert_V318_Concrete_CastCase_singleToSingle
  | cast_case_f2s => LeanCodegen_CompCert_V318_Concrete_CastCase_floatToSingle
  | cast_case_s2f => LeanCodegen_CompCert_V318_Concrete_CastCase_singleToFloat
  | cast_case_i2f x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_intToFloat (signedness_to_lean x0)
  | cast_case_i2s x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_intToSingle (signedness_to_lean x0)
  | cast_case_f2i x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_floatToInt (intsize_to_lean x0) (signedness_to_lean x1)
  | cast_case_s2i x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_singleToInt (intsize_to_lean x0) (signedness_to_lean x1)
  | cast_case_l2l => LeanCodegen_CompCert_V318_Concrete_CastCase_longToLong
  | cast_case_i2l x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_intToLong (signedness_to_lean x0)
  | cast_case_l2i x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_longToInt (intsize_to_lean x0) (signedness_to_lean x1)
  | cast_case_l2f x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_longToFloat (signedness_to_lean x0)
  | cast_case_l2s x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_longToSingle (signedness_to_lean x0)
  | cast_case_f2l x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_floatToLong (signedness_to_lean x0)
  | cast_case_s2l x0 => LeanCodegen_CompCert_V318_Concrete_CastCase_singleToLong (signedness_to_lean x0)
  | cast_case_i2bool => LeanCodegen_CompCert_V318_Concrete_CastCase_intToBool
  | cast_case_l2bool => LeanCodegen_CompCert_V318_Concrete_CastCase_longToBool
  | cast_case_f2bool => LeanCodegen_CompCert_V318_Concrete_CastCase_floatToBool
  | cast_case_s2bool => LeanCodegen_CompCert_V318_Concrete_CastCase_singleToBool
  | cast_case_struct x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_struct (positive_to_lean x0) (positive_to_lean x1)
  | cast_case_union x0 x1 => LeanCodegen_CompCert_V318_Concrete_CastCase_union (positive_to_lean x0) (positive_to_lean x1)
  | cast_case_void => LeanCodegen_CompCert_V318_Concrete_CastCase_void
  | cast_case_default => LeanCodegen_CompCert_V318_Concrete_CastCase_default
  end.
Definition cast_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_CastCase) : classify_cast_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_CastCase_pointer => cast_case_pointer
  | LeanCodegen_CompCert_V318_Concrete_CastCase_intToInt x0 x1 => cast_case_i2i (intsize_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_floatToFloat => cast_case_f2f
  | LeanCodegen_CompCert_V318_Concrete_CastCase_singleToSingle => cast_case_s2s
  | LeanCodegen_CompCert_V318_Concrete_CastCase_floatToSingle => cast_case_f2s
  | LeanCodegen_CompCert_V318_Concrete_CastCase_singleToFloat => cast_case_s2f
  | LeanCodegen_CompCert_V318_Concrete_CastCase_intToFloat x0 => cast_case_i2f (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_intToSingle x0 => cast_case_i2s (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_floatToInt x0 x1 => cast_case_f2i (intsize_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_singleToInt x0 x1 => cast_case_s2i (intsize_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_longToLong => cast_case_l2l
  | LeanCodegen_CompCert_V318_Concrete_CastCase_intToLong x0 => cast_case_i2l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_longToInt x0 x1 => cast_case_l2i (intsize_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_longToFloat x0 => cast_case_l2f (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_longToSingle x0 => cast_case_l2s (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_floatToLong x0 => cast_case_f2l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_singleToLong x0 => cast_case_s2l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_intToBool => cast_case_i2bool
  | LeanCodegen_CompCert_V318_Concrete_CastCase_longToBool => cast_case_l2bool
  | LeanCodegen_CompCert_V318_Concrete_CastCase_floatToBool => cast_case_f2bool
  | LeanCodegen_CompCert_V318_Concrete_CastCase_singleToBool => cast_case_s2bool
  | LeanCodegen_CompCert_V318_Concrete_CastCase_struct x0 x1 => cast_case_struct (positive_of_lean x0) (positive_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_union x0 x1 => cast_case_union (positive_of_lean x0) (positive_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_CastCase_void => cast_case_void
  | LeanCodegen_CompCert_V318_Concrete_CastCase_default => cast_case_default
  end.
Lemma cast_case_of_to c : cast_case_of_lean (cast_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?positive_of_to, ?signedness_of_to, ?intsize_of_to; reflexivity. Qed.
Lemma cast_case_to_of c : cast_case_to_lean (cast_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?positive_to_of, ?signedness_to_of, ?intsize_to_of; reflexivity. Qed.

(** [classify_neg_cases] and Lean [NegativeCase]. *)
Definition neg_case_to_lean (c : classify_neg_cases) : LeanCodegen_CompCert_V318_Concrete_NegativeCase :=
  match c with
  | neg_case_i x0 => LeanCodegen_CompCert_V318_Concrete_NegativeCase_int (signedness_to_lean x0)
  | neg_case_f => LeanCodegen_CompCert_V318_Concrete_NegativeCase_float
  | neg_case_s => LeanCodegen_CompCert_V318_Concrete_NegativeCase_single
  | neg_case_l x0 => LeanCodegen_CompCert_V318_Concrete_NegativeCase_long (signedness_to_lean x0)
  | neg_default => LeanCodegen_CompCert_V318_Concrete_NegativeCase_default
  end.
Definition neg_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_NegativeCase) : classify_neg_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_NegativeCase_int x0 => neg_case_i (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_NegativeCase_float => neg_case_f
  | LeanCodegen_CompCert_V318_Concrete_NegativeCase_single => neg_case_s
  | LeanCodegen_CompCert_V318_Concrete_NegativeCase_long x0 => neg_case_l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_NegativeCase_default => neg_default
  end.
Lemma neg_case_of_to c : neg_case_of_lean (neg_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to; reflexivity. Qed.
Lemma neg_case_to_of c : neg_case_to_lean (neg_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of; reflexivity. Qed.

(** [classify_notint_cases] and Lean [NotIntCase]. *)
Definition notint_case_to_lean (c : classify_notint_cases) : LeanCodegen_CompCert_V318_Concrete_NotIntCase :=
  match c with
  | notint_case_i x0 => LeanCodegen_CompCert_V318_Concrete_NotIntCase_int (signedness_to_lean x0)
  | notint_case_l x0 => LeanCodegen_CompCert_V318_Concrete_NotIntCase_long (signedness_to_lean x0)
  | notint_default => LeanCodegen_CompCert_V318_Concrete_NotIntCase_default
  end.
Definition notint_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_NotIntCase) : classify_notint_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_NotIntCase_int x0 => notint_case_i (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_NotIntCase_long x0 => notint_case_l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_NotIntCase_default => notint_default
  end.
Lemma notint_case_of_to c : notint_case_of_lean (notint_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to; reflexivity. Qed.
Lemma notint_case_to_of c : notint_case_to_lean (notint_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of; reflexivity. Qed.

(** [binarith_cases] and Lean [BinaryArithmeticCase]. *)
Definition binarith_case_to_lean (c : binarith_cases) : LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase :=
  match c with
  | bin_case_i x0 => LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_int (signedness_to_lean x0)
  | bin_case_l x0 => LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_long (signedness_to_lean x0)
  | bin_case_f => LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_float
  | bin_case_s => LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_single
  | bin_default => LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_default
  end.
Definition binarith_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase) : binarith_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_int x0 => bin_case_i (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_long x0 => bin_case_l (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_float => bin_case_f
  | LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_single => bin_case_s
  | LeanCodegen_CompCert_V318_Concrete_BinaryArithmeticCase_default => bin_default
  end.
Lemma binarith_case_of_to c : binarith_case_of_lean (binarith_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to; reflexivity. Qed.
Lemma binarith_case_to_of c : binarith_case_to_lean (binarith_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of; reflexivity. Qed.

(** [classify_add_cases] and Lean [AddCase]. *)
Definition add_case_to_lean (c : classify_add_cases) : LeanCodegen_CompCert_V318_Concrete_AddCase :=
  match c with
  | add_case_pi x0 x1 => LeanCodegen_CompCert_V318_Concrete_AddCase_pointerInt (type_to_lean x0) (signedness_to_lean x1)
  | add_case_pl x0 => LeanCodegen_CompCert_V318_Concrete_AddCase_pointerLong (type_to_lean x0)
  | add_case_ip x0 x1 => LeanCodegen_CompCert_V318_Concrete_AddCase_intPointer (signedness_to_lean x0) (type_to_lean x1)
  | add_case_lp x0 => LeanCodegen_CompCert_V318_Concrete_AddCase_longPointer (type_to_lean x0)
  | add_default => LeanCodegen_CompCert_V318_Concrete_AddCase_default
  end.
Definition add_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_AddCase) : classify_add_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_AddCase_pointerInt x0 x1 => add_case_pi (type_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_AddCase_pointerLong x0 => add_case_pl (type_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_AddCase_intPointer x0 x1 => add_case_ip (signedness_of_lean x0) (type_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_AddCase_longPointer x0 => add_case_lp (type_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_AddCase_default => add_default
  end.
Lemma add_case_of_to c : add_case_of_lean (add_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to, ?type_of_to; reflexivity. Qed.
Lemma add_case_to_of c : add_case_to_lean (add_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of, ?type_to_of; reflexivity. Qed.

(** [classify_sub_cases] and Lean [SubtractCase]. *)
Definition sub_case_to_lean (c : classify_sub_cases) : LeanCodegen_CompCert_V318_Concrete_SubtractCase :=
  match c with
  | sub_case_pi x0 x1 => LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerInt (type_to_lean x0) (signedness_to_lean x1)
  | sub_case_pp x0 => LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerPointer (type_to_lean x0)
  | sub_case_pl x0 => LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerLong (type_to_lean x0)
  | sub_default => LeanCodegen_CompCert_V318_Concrete_SubtractCase_default
  end.
Definition sub_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_SubtractCase) : classify_sub_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerInt x0 x1 => sub_case_pi (type_of_lean x0) (signedness_of_lean x1)
  | LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerPointer x0 => sub_case_pp (type_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_SubtractCase_pointerLong x0 => sub_case_pl (type_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_SubtractCase_default => sub_default
  end.
Lemma sub_case_of_to c : sub_case_of_lean (sub_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to, ?type_of_to; reflexivity. Qed.
Lemma sub_case_to_of c : sub_case_to_lean (sub_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of, ?type_to_of; reflexivity. Qed.

(** [classify_shift_cases] and Lean [ShiftCase]. *)
Definition shift_case_to_lean (c : classify_shift_cases) : LeanCodegen_CompCert_V318_Concrete_ShiftCase :=
  match c with
  | shift_case_ii x0 => LeanCodegen_CompCert_V318_Concrete_ShiftCase_intInt (signedness_to_lean x0)
  | shift_case_ll x0 => LeanCodegen_CompCert_V318_Concrete_ShiftCase_longLong (signedness_to_lean x0)
  | shift_case_il x0 => LeanCodegen_CompCert_V318_Concrete_ShiftCase_intLong (signedness_to_lean x0)
  | shift_case_li x0 => LeanCodegen_CompCert_V318_Concrete_ShiftCase_longInt (signedness_to_lean x0)
  | shift_default => LeanCodegen_CompCert_V318_Concrete_ShiftCase_default
  end.
Definition shift_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_ShiftCase) : classify_shift_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_ShiftCase_intInt x0 => shift_case_ii (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_ShiftCase_longLong x0 => shift_case_ll (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_ShiftCase_intLong x0 => shift_case_il (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_ShiftCase_longInt x0 => shift_case_li (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_ShiftCase_default => shift_default
  end.
Lemma shift_case_of_to c : shift_case_of_lean (shift_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to; reflexivity. Qed.
Lemma shift_case_to_of c : shift_case_to_lean (shift_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of; reflexivity. Qed.

(** [classify_cmp_cases] and Lean [CompareCase]. *)
Definition cmp_case_to_lean (c : classify_cmp_cases) : LeanCodegen_CompCert_V318_Concrete_CompareCase :=
  match c with
  | cmp_case_pp => LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerPointer
  | cmp_case_pi x0 => LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerInt (signedness_to_lean x0)
  | cmp_case_ip x0 => LeanCodegen_CompCert_V318_Concrete_CompareCase_intPointer (signedness_to_lean x0)
  | cmp_case_pl => LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerLong
  | cmp_case_lp => LeanCodegen_CompCert_V318_Concrete_CompareCase_longPointer
  | cmp_default => LeanCodegen_CompCert_V318_Concrete_CompareCase_default
  end.
Definition cmp_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_CompareCase) : classify_cmp_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerPointer => cmp_case_pp
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerInt x0 => cmp_case_pi (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_intPointer x0 => cmp_case_ip (signedness_of_lean x0)
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_pointerLong => cmp_case_pl
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_longPointer => cmp_case_lp
  | LeanCodegen_CompCert_V318_Concrete_CompareCase_default => cmp_default
  end.
Lemma cmp_case_of_to c : cmp_case_of_lean (cmp_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_of_to; reflexivity. Qed.
Lemma cmp_case_to_of c : cmp_case_to_lean (cmp_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?signedness_to_of; reflexivity. Qed.

(** [classify_fun_cases] and Lean [FunctionCase]. *)
Definition fun_case_to_lean (c : classify_fun_cases) : LeanCodegen_CompCert_V318_Concrete_FunctionCase :=
  match c with
  | fun_case_f x0 x1 x2 => LeanCodegen_CompCert_V318_Concrete_FunctionCase_function (typelist_to_lean x0) (type_to_lean x1) (cc_to_lean x2)
  | fun_default => LeanCodegen_CompCert_V318_Concrete_FunctionCase_default
  end.
Definition fun_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_FunctionCase) : classify_fun_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_FunctionCase_function x0 x1 x2 => fun_case_f (typelist_of_lean x0) (type_of_lean x1) (cc_of_lean x2)
  | LeanCodegen_CompCert_V318_Concrete_FunctionCase_default => fun_default
  end.
Lemma fun_case_of_to c : fun_case_of_lean (fun_case_to_lean c) = c.
Proof. destruct c; cbn; rewrite ?cc_of_to, ?typelist_of_to, ?type_of_to; reflexivity. Qed.
Lemma fun_case_to_of c : fun_case_to_lean (fun_case_of_lean c) = c.
Proof. destruct c; cbn; rewrite ?cc_to_of, ?typelist_to_of, ?type_to_of; reflexivity. Qed.

(** [classify_switch_cases] and Lean [SwitchCase]. *)
Definition switch_case_to_lean (c : classify_switch_cases) : LeanCodegen_CompCert_V318_Concrete_SwitchCase :=
  match c with
  | switch_case_i => LeanCodegen_CompCert_V318_Concrete_SwitchCase_int
  | switch_case_l => LeanCodegen_CompCert_V318_Concrete_SwitchCase_long
  | switch_default => LeanCodegen_CompCert_V318_Concrete_SwitchCase_default
  end.
Definition switch_case_of_lean (c : LeanCodegen_CompCert_V318_Concrete_SwitchCase) : classify_switch_cases :=
  match c with
  | LeanCodegen_CompCert_V318_Concrete_SwitchCase_int => switch_case_i
  | LeanCodegen_CompCert_V318_Concrete_SwitchCase_long => switch_case_l
  | LeanCodegen_CompCert_V318_Concrete_SwitchCase_default => switch_default
  end.
Lemma switch_case_of_to c : switch_case_of_lean (switch_case_to_lean c) = c.
Proof. destruct c; cbn; reflexivity. Qed.
Lemma switch_case_to_of c : switch_case_to_lean (switch_case_of_lean c) = c.
Proof. destruct c; cbn; reflexivity. Qed.

(** * The equalities *)

Ltac split_types :=
  repeat match goal with
  | s : intsize |- _ => destruct s
  | s : signedness |- _ => destruct s
  | s : floatsize |- _ => destruct s
  end.

Theorem classifyCast_eq (tfrom tto : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyCast (type_to_lean tfrom) (type_to_lean tto)
  = cast_case_to_lean (classify_cast tfrom tto).
Proof. destruct tfrom, tto; split_types; reflexivity. Qed.

Theorem classifyNegative_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyNegative (type_to_lean t)
  = neg_case_to_lean (classify_neg t).
Proof. destruct t; split_types; reflexivity. Qed.

Theorem classifyNotInt_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyNotInt (type_to_lean t)
  = notint_case_to_lean (classify_notint t).
Proof. destruct t; split_types; reflexivity. Qed.

Theorem classifyBinaryArithmetic_eq (t1 t2 : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyBinaryArithmetic (type_to_lean t1) (type_to_lean t2)
  = binarith_case_to_lean (classify_binarith t1 t2).
Proof. destruct t1, t2; split_types; reflexivity. Qed.

Theorem binaryArithmeticType_eq (c : binarith_cases) :
  LeanCodegen_CompCert_V318_Concrete_binaryArithmeticType (binarith_case_to_lean c)
  = type_to_lean (binarith_type c).
Proof. destruct c; try destruct s; reflexivity. Qed.

Theorem classifyAdd_eq (t1 t2 : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyAdd (type_to_lean t1) (type_to_lean t2)
  = add_case_to_lean (classify_add t1 t2).
Proof. destruct t1, t2; split_types; reflexivity. Qed.

Theorem classifySubtract_eq (t1 t2 : type) :
  LeanCodegen_CompCert_V318_Concrete_classifySubtract (type_to_lean t1) (type_to_lean t2)
  = sub_case_to_lean (classify_sub t1 t2).
Proof. destruct t1, t2; split_types; reflexivity. Qed.

Theorem classifyShift_eq (t1 t2 : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyShift (type_to_lean t1) (type_to_lean t2)
  = shift_case_to_lean (classify_shift t1 t2).
Proof. destruct t1, t2; split_types; reflexivity. Qed.

Theorem classifyCompare_eq (t1 t2 : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyCompare (type_to_lean t1) (type_to_lean t2)
  = cmp_case_to_lean (classify_cmp t1 t2).
Proof. destruct t1, t2; split_types; reflexivity. Qed.

Theorem classifyFunction_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_classifyFunction (type_to_lean t)
  = fun_case_to_lean (classify_fun t).
Proof.
  destruct t; try match goal with t' : type |- _ => destruct t' end; split_types; reflexivity.
Qed.

Theorem classifySwitch_eq (t : type) :
  LeanCodegen_CompCert_V318_Concrete_classifySwitch (type_to_lean t)
  = switch_case_to_lean (classify_switch t).
Proof. destruct t; split_types; reflexivity. Qed.
