(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* A checked replacement for Lean's [Char.ofNatAux] (patch 0009), loaded by
   ImportStep.v and ImportValues.v between the part of the export before
   Char.ofNatAux and the rest.

   Lean defines
     Char.ofNatAux n h = { val := ⟨BitVec.ofNatLT n (isValidChar_UInt32 h)⟩, valid := h }
   where [isValidChar_UInt32 h : n < UInt32.size] and [BitVec.ofNatLT] expects
   [n < 2 ^ 32].  The Lean kernel accepts this by comparing the literal
   UInt32.size = 4294967296 with 2 ^ 32 (GMP arithmetic).  Lean's Nat is
   unary in Rocq, so the same conversion does not finish (Lean Line Timeout).

   [Char_ofNatAux_checked] has the same type and the same body, except that
   the proof of [n < 2 ^ 32] is [lt_pow32], proved here without computing
   2 ^ 32: [2 ^ k = double^k 1] by induction on k, and a bound on the binary
   literal 0x110000 (resp. 0xd800) of Nat.isValidChar read off its
   double/succ structure.  The plugin accepts the replacement only if the
   exported type and body are convertible to its type and value; the two
   bodies differ only in an SProp argument, which conversion ignores. *)

Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation S := Nat_succ.

Fixpoint iterD (k : nat) (x : Nat) : Nat :=
  match k with O => x | Datatypes.S k => D (iterD k x) end.

Lemma le_trans' a b c : Nat_le a b -> Nat_le b c -> Nat_le a c.
Proof. intros Hab Hbc; induction Hbc; [ exact Hab | constructor; assumption ]. Qed.

Lemma le_succ' a b : Nat_le a b -> Nat_le (S a) (S b).
Proof. induction 1; constructor; assumption. Qed.

Lemma le_weak' a b : Nat_le (S a) b -> Nat_le a b.
Proof. intro H; apply (le_trans' a (S a) b); [ do 2 constructor | exact H ]. Qed.

Lemma le_double' a b : Nat_le a b -> Nat_le (D a) (D b).
Proof. induction 1; [ constructor | cbn; do 2 constructor; assumption ]. Qed.

Lemma lt_double_0 x y : Nat_le (S x) y -> Nat_le (S (D x)) (D y).
Proof. intro H; apply le_weak'; exact (le_double' (S x) y H). Qed.

Lemma lt_double_1 x y : Nat_le (S x) y -> Nat_le (S (S (D x))) (D y).
Proof. intro H; exact (le_double' (S x) y H). Qed.

Lemma le_x_double x : Nat_le x (D x).
Proof.
  induction x as [|x IH]; cbn; [ constructor | ].
  constructor; apply le_succ'; exact IH.
Qed.

Lemma one_le_iterD k : Nat_le (S Nat_zero) (iterD k (S Nat_zero)).
Proof.
  induction k as [|k IH]; cbn; [ constructor | ].
  exact (le_trans' _ _ _ IH (le_x_double _)).
Qed.

Lemma add_succ' a b : Nat_add a (S b) = S (Nat_add a b).
Proof. reflexivity. Qed.
Lemma add_zero' a : Nat_add a Nat_zero = a.
Proof. reflexivity. Qed.
Lemma zero_add' a : Nat_add Nat_zero a = a.
Proof. induction a as [|a IH]; [ reflexivity | rewrite add_succ', IH; reflexivity ]. Qed.
Lemma succ_add' a b : Nat_add (S a) b = S (Nat_add a b).
Proof. induction b as [|b IH]; [ reflexivity | rewrite !add_succ', IH; reflexivity ]. Qed.
Lemma add_self' a : Nat_add a a = D a.
Proof. induction a as [|a IH]; [ reflexivity | rewrite add_succ', succ_add', IH; reflexivity ]. Qed.
Lemma pow2_succ' k : Nat_pow (S (S Nat_zero)) (S k) = D (Nat_pow (S (S Nat_zero)) k).
Proof.
  change (Nat_mul (Nat_pow (S (S Nat_zero)) k) (S (S Nat_zero)) = D (Nat_pow (S (S Nat_zero)) k)).
  change (Nat_add (Nat_add (Nat_mul (Nat_pow (S (S Nat_zero)) k) Nat_zero) (Nat_pow (S (S Nat_zero)) k)) (Nat_pow (S (S Nat_zero)) k) = D (Nat_pow (S (S Nat_zero)) k)).
  change (Nat_mul (Nat_pow (S (S Nat_zero)) k) Nat_zero) with Nat_zero.
  rewrite zero_add'; apply add_self'.
Qed.
Fixpoint Nat_of_nat' (k : nat) : Nat := match k with O => Nat_zero | Datatypes.S k => S (Nat_of_nat' k) end.
Lemma pow2_iterD (k : nat) : Nat_pow (S (S Nat_zero)) (Nat_of_nat' k) = iterD k (S Nat_zero).
Proof. induction k as [|k IH]; [ reflexivity | cbn [Nat_of_nat' iterD]; rewrite pow2_succ', IH; reflexivity ]. Qed.

Lemma to_target (n : Nat) :
  Nat_le (S n) (iterD 32 (S Nat_zero)) ->
  LT_lt_inst1 Nat instLTNat n
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) 32).
Proof.
  intro H.
  change (Nat_le (S n) (Nat_pow 2 32)).
  pose proof (pow2_iterD 32) as E; cbn [Nat_of_nat'] in E; rewrite E.
  exact H.
Qed.

Lemma lt_iterD_0 x k : Nat_le (S x) (iterD k (S Nat_zero)) ->
  Nat_le (S (D x)) (iterD (Datatypes.S k) (S Nat_zero)).
Proof. exact (lt_double_0 x (iterD k (S Nat_zero))). Qed.

Lemma lt_iterD_1 x k : Nat_le (S x) (iterD k (S Nat_zero)) ->
  Nat_le (S (S (D x))) (iterD (Datatypes.S k) (S Nat_zero)).
Proof. exact (lt_double_1 x (iterD k (S Nat_zero))). Qed.

Ltac bound :=
  lazymatch goal with
  | |- Nat_le (S (S (D ?x))) (iterD (Datatypes.S ?k) _) => apply (lt_iterD_1 x k); bound
  | |- Nat_le (S (D ?x)) (iterD (Datatypes.S ?k) _) => apply (lt_iterD_0 x k); bound
  | |- Nat_le (S Nat_zero) (iterD ?k _) => apply one_le_iterD
  end.

Lemma lt_pow32 (n : Nat) (h : Nat_isValidChar n) :
  LT_lt_inst1 Nat instLTNat n
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) 32).
Proof.
  apply to_target.
  unfold Nat_isValidChar in h.
  destruct h as [h | [_ h]];
  lazymatch type of h with
  | LT_lt_inst1 _ _ _ (OfNat_ofNat_inst1 _ ?L _) =>
     change (Nat_le (S n) L) in h; apply (le_trans' _ _ _ h); apply le_weak'; bound
  end.
Qed.

Definition Char_ofNatAux_checked (n : Nat) (h : Nat_isValidChar n) : Char :=
  Char_mk (UInt32_ofBitVec (BitVec_ofNatLT 32 n (lt_pow32 n h))) h.
Register Char_ofNatAux_checked as lean.Char_ofNatAux.checked.

