(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacements (patch 0009) for seven constants of Lean 4.35.0's
   Init that the unary Nat of rocq-lean-import does not check:
   UInt32.ofNatLT (this file), USize.size_eq
   (USizeSizeEq.v), USize.le_size (USizeLeSize.v), UInt64.toFin
   (UInt64ToFin.v), USize.size_le (USizeSizeLe.v), USize.ofNat32._proof_1
   (USizeOfNat32.v) and UInt64.toNat_lt (UInt64ToNatLt.v).  run.sh loads
   each file just before the line of its constant (split.py), after the
   constants it names.  Lean checks each by comparing a literal with 2 ^ 32
   or 2 ^ 64: UInt32.ofNatLT passes [h : n < UInt32.size] (UInt32.size =
   4294967296) where [n < 2 ^ 32] is expected; the USize theorems decide
   2 ^ 32 = 4294967296, 2 ^ 64 = 18446744073709551616 and compare them with
   2 ^ System.Platform.numBits; UInt64.toFin returns a [Fin (2 ^ 64)] as a
   [Fin UInt64.size] and UInt64.toNat_lt the converse bound.  The
   import writes a large literal as a chain of
   doublings and 2 ^ k unfolds through Nat.pow, Nat.mul and Nat.add to unary
   additions, so these checks do not finish.  Each replacement has the type
   of the Lean constant and proves the comparison by rewriting 2 ^ k to k
   doublings of 1 ([pow2_succ'] and [pow2_iterD], by induction), which the
   kernel compares with the literal's chain of doublings without unfolding
   it.  UInt32_ofNatLT_checked differs from Lean's body only in an SProp
   argument, UInt64_toFin_checked is the eta-expansion of Lean's body with
   another proof of the bound, and the other five are proofs of SProps,
   so the plugin finds type and body
   convertible.  The lemmas of the module repeat those of
   ../rocq/CharOfNatAux.v under the prefix UIntBounds, so that both files
   can be loaded in one import. *)
Module UIntBounds.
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


Lemma le_iterD_add (x : Nat) (m k : nat) : Nat_le (iterD k x) (iterD (m + k) x).
Proof.
  induction m as [|m IH]; cbn; [ constructor | ].
  exact (le_trans' _ _ _ IH (le_x_double _)).
Qed.

End UIntBounds.

Lemma UInt32_ofNatLT_bound (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt32_size) :
  LT_lt_inst1 Nat instLTNat n
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))).
Proof.
  change (Nat_le (Nat_succ n) (Nat_pow 2 32)).
  rewrite !UIntBounds.pow2_succ'.
  exact h.
Qed.

Definition UInt32_ofNatLT_checked (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt32_size) : UInt32 :=
  UInt32_ofBitVec (BitVec_ofNatLT (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) n (UInt32_ofNatLT_bound n h)).
Register UInt32_ofNatLT_checked as lean.UInt32_ofNatLT.checked.
