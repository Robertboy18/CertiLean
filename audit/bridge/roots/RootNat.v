(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) in this directory, loaded
   once, before the first of them (split.py, "@first").  They need only the
   import's Nat, Nat.add, Nat.mul, Nat.pow and their instances, which come
   long before the replaced theorems.

   The replaced theorems are bounds that Lean proves by omega or decide on
   literals such as 1114112 or 2 ^ 64.  The import writes a literal of 5000
   or more as a chain of doublings ([LeanImport.Lean.double]), so the
   kernel's unary arithmetic does not finish them.  These proofs map each
   bound to Rocq's [nat] with [nat_of_Nat] (Lean.v), rewrite every doubling
   [nat_of_Nat (double x)] to [2 * nat_of_Nat x], and close the goal with
   lia, which computes in binary; the literal is never unfolded. *)
From Stdlib Require Import Arith NArith Lia.
Module RootNat.
Local Abbreviation D := LeanImport.Lean.double.
Abbreviation nAdd := (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat)).
Abbreviation nMul := (HMul_hMul_inst7 Nat Nat Nat (instHMul_inst1 Nat instMulNat)).
Abbreviation nPow :=
  (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))).
Abbreviation nMod := (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod)).

(* The terms of the import for the Lean literals of 5000 or more that the
   replacements name (lean.ml, nat_int_binary: 0 is Nat_zero, 2n is
   [double n], 2n+1 is [Nat_succ (double n)]).  They are abbreviations, so
   a replacement states its type with the exported term itself. *)
Abbreviation L55296 := (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D (Nat_succ (D (D (Nat_succ (D (Nat_succ (D Nat_zero)))))))))))))))))))).
Abbreviation L57343 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (D (Nat_succ (D (Nat_succ (D Nat_zero))))))))))))))))))))))))))))))).
Abbreviation L65536 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))).
Abbreviation L1114111 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))))))).
Abbreviation L1114112 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D (D (D (D (Nat_succ (D Nat_zero))))))))))))))))))))))).
Abbreviation L2097152 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero))))))))))))))))))))))).
Abbreviation L4294967296 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))).
Abbreviation L18446744073709551616 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Lemma of_le a b : Nat_le a b -> (nat_of_Nat a <= nat_of_Nat b)%nat.
Proof. exact (Nat_le_nat_le' a b). Qed.
Lemma to_le a b : (nat_of_Nat a <= nat_of_Nat b)%nat -> Nat_le a b.
Proof. exact (nat_le_Nat_le a b). Qed.
Lemma of_double x : nat_of_Nat (D x) = (2 * nat_of_Nat x)%nat.
Proof.
  induction x as [|x IH]; [ reflexivity | ].
  change (nat_of_Nat (D (Nat_succ x))) with (Datatypes.S (Datatypes.S (nat_of_Nat (D x)))).
  rewrite IH; cbn [nat_of_Nat]; lia.
Qed.
Lemma ofnat_nat x : OfNat_ofNat_inst1 Nat x (instOfNatNat x) = x.
Proof. reflexivity. Qed.

Lemma add_0 a : nAdd a Nat_zero = a.
Proof. reflexivity. Qed.
Lemma add_S a b : nAdd a (Nat_succ b) = Nat_succ (nAdd a b).
Proof. reflexivity. Qed.
Lemma mul_0 a : nMul a Nat_zero = Nat_zero.
Proof. reflexivity. Qed.
Lemma mul_S a b : nMul a (Nat_succ b) = nAdd (nMul a b) a.
Proof. reflexivity. Qed.
Lemma pow_0 a : nPow a Nat_zero = Nat_succ Nat_zero.
Proof. reflexivity. Qed.
Lemma pow_S a b : nPow a (Nat_succ b) = nMul (nPow a b) a.
Proof. reflexivity. Qed.

Lemma of_add a b : nat_of_Nat (nAdd a b) = (nat_of_Nat a + nat_of_Nat b)%nat.
Proof.
  induction b as [|b IH].
  - rewrite add_0; cbn [nat_of_Nat]; lia.
  - rewrite add_S; cbn [nat_of_Nat]; rewrite IH; lia.
Qed.
Lemma of_mul a b : nat_of_Nat (nMul a b) = (nat_of_Nat a * nat_of_Nat b)%nat.
Proof.
  induction b as [|b IH].
  - rewrite mul_0; cbn [nat_of_Nat]; lia.
  - rewrite mul_S, of_add, IH; cbn [nat_of_Nat]; lia.
Qed.
Lemma of_pow a b : nat_of_Nat (nPow a b) = Nat.pow (nat_of_Nat a) (nat_of_Nat b).
Proof.
  induction b as [|b IH].
  - rewrite pow_0; reflexivity.
  - rewrite pow_S, of_mul, IH; cbn [nat_of_Nat]; rewrite Nat.pow_succ_r'; lia.
Qed.

Lemma ble_true x y : Nat_ble x y = Bool_true -> (nat_of_Nat x <= nat_of_Nat y)%nat.
Proof.
  revert y; induction x as [|x IH]; intros [|y] E; cbn [nat_of_Nat].
  - lia.
  - lia.
  - discriminate E.
  - apply le_n_S, IH, E.
Qed.
Lemma ite_false (A : Type) (c : SProp) (d : Decidable c) (t e : A) :
  Decidable_decide c d = Bool_false -> ite A c d t e = e.
Proof. destruct d as [b r]. cbn. intros E. subst b. reflexivity. Qed.
(* [a % m = a] for [a < m]: the [else] branch of Nat.mod, without Nat.modCore. *)
Lemma mod_small a m : (nat_of_Nat a < nat_of_Nat m)%nat -> nMod a m = a.
Proof.
  intros h. destruct a as [|a]; [ reflexivity | ].
  cbn -[Nat_decLe Nat_modCore].
  apply ite_false. change (Nat_ble m (Nat_succ a) = Bool_false).
  destruct (Nat_ble m (Nat_succ a)) eqn:E; [ reflexivity | exfalso ].
  apply ble_true in E. cbn [nat_of_Nat] in h, E. lia.
Qed.

(* [a % m < b] from [a < m] and [a < b], stated for variables so that the
   kernel never compares [a % m] with a reduct of it. *)
Lemma lt_mod_small a m b :
  (nat_of_Nat a < nat_of_Nat m)%nat -> (Datatypes.S (nat_of_Nat a) <= nat_of_Nat b)%nat ->
  LT_lt_inst1 Nat instLTNat (nMod a m) b.
Proof. intros h1 h2. rewrite (mod_small a m h1). apply (to_le (Nat_succ a) b h2). Qed.

Lemma of_nle a b : Not (LE_le_inst1 Nat instLENat a b) -> ~ (nat_of_Nat a <= nat_of_Nat b)%nat.
Proof. intros H h. exact (match H (to_le a b h) return Logic.False with end). Qed.
Lemma of_nlt a b : Not (LT_lt_inst1 Nat instLTNat a b) -> ~ (nat_of_Nat (Nat_succ a) <= nat_of_Nat b)%nat.
Proof. intros H h. exact (match H (to_le (Nat_succ a) b h) return Logic.False with end). Qed.

(* [norm] rewrites the Lean arithmetic of a goal [nat_of_Nat _ <= nat_of_Nat _]
   to nat; [natify] maps each Lean [<] and [<=] hypothesis to such a nat
   inequality and normalises it. *)
Ltac norm_in H :=
  repeat first [ rewrite ofnat_nat in H | rewrite of_add in H | rewrite of_mul in H
               | rewrite of_pow in H | rewrite of_double in H | progress cbn [nat_of_Nat] in H ];
  cbn [Nat.pow] in H.
Ltac norm :=
  repeat first [ rewrite ofnat_nat | rewrite of_add | rewrite of_mul
               | rewrite of_pow | rewrite of_double | progress cbn [nat_of_Nat] ];
  cbn [Nat.pow].
Ltac natify :=
  repeat match goal with
  | H : LT_lt_inst1 Nat instLTNat _ _ |- _ => apply of_le in H; norm_in H
  | H : LE_le_inst1 Nat instLENat _ _ |- _ => apply of_le in H; norm_in H
  | H : Not (LT_lt_inst1 Nat instLTNat _ _) |- _ => apply of_nlt in H; norm_in H
  | H : Not (LE_le_inst1 Nat instLENat _ _) |- _ => apply of_nle in H; norm_in H
  end.
(* A Lean bound [a < b] or [a <= b] proved in nat. *)
Ltac bound := apply to_le; norm; natify; lia.
(* A Lean [False] from contradictory bounds. *)
Ltac absurd := cut Logic.False; [ intros [] | natify; lia ].
End RootNat.
