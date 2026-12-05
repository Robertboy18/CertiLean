(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toUInt32_toUInt8 (Init/Data/UInt/Lemmas.lean:825, the same text at Lean
   4.35 and 4.36): n.toUInt8.toUInt32 = n.toUInt32 % 256 for every n : UInt64.  Lean's proof is UInt32.toNat.inj
   (by simp); its simp proof decides 256 divides 2 ^ 32 by Nat.dvd_eq_true_of_mod_eq_zero over eagerReduce, which makes the
   kernel compute 4294967296 % 256 in the import's unary Nat: the import of its closure over CertBox.S002
   stops on this theorem with "Stack overflow.".
   This proof takes the same steps without computing a power: both sides as Nat values (UInt32.toNat.inj),
   UInt8.toNat_toUInt32, UInt64.toNat_toUInt8, UInt32.toNat_mod, UInt64.toNat_toUInt32 and UInt32.toNat_ofNat'
   give n.toNat % 2 ^ 8 = n.toNat % 2 ^ 32 % (256 % 2 ^ 32); 256 % 2 ^ 32 = 256 is RootNat.mod_small at
   256 < 2 ^ 32, which is Nat.pow_lt_pow_right at 1 < 2 and 8 < 32; and n.toNat % 2 ^ 32 % 256 = n.toNat % 256 is
   Nat.mod_mod_of_dvd at 2 ^ 8 divides 2 ^ 32 (Nat.pow_dvd_pow at 8 <= 32).  The kernel compares 2 ^ 8 with 256 (small,
   unary) and 2 ^ 32 only with itself.  The small bounds are proved in Rocq's nat (RootNat.to_le, lia).  Every Lean
   lemma named here precedes CertBox.S002's end, so the file needs no other replacement.  No premise is added. *)
Definition UInt64ToUInt32ToUInt8_checked :
  (forall (v_n : UInt64), (@LeanImport.Lean.eq UInt32 (@UInt8_toUInt32 (@UInt64_toUInt8 v_n))
    (@HMod_hMod_inst7 UInt32 UInt32 UInt32 (@instHMod_inst1 UInt32 instModUInt32) (@UInt64_toUInt32 v_n)
      (@OfNat_ofNat_inst1 UInt32 256%Nat (@UInt32_instOfNat 256%Nat))))).
Proof.
  intros n.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  (* 1 < 2, 8 < 32 and 8 <= 32 as Lean's Nat.lt and Nat.le, in nat *)
  assert (h12 : LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat))
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))).
  { apply (RootNat.to_le (Nat_succ (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)))
      (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))).
    rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  assert (h832 : LT_lt_inst1 Nat instLTNat (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
  { apply (RootNat.to_le (Nat_succ (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat)))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
    rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
  { apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  (* 256 < 2 ^ 32: Nat.pow_lt_pow_right states 2 ^ 8 < 2 ^ 32, and 2 ^ 8 is 256 by computation *)
  assert (hlt : LT_lt_inst1 Nat instLTNat 256%Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)))).
  { exact (Nat_pow_lt_pow_right (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat)) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)) h12 h832). }
  assert (hlt' : (nat_of_Nat 256%Nat < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))))%nat).
  { exact (RootNat.of_le (Nat_succ 256%Nat) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) hlt). }
  (* 256 divides 2 ^ 32: Nat.pow_dvd_pow states 2 ^ 8 divides 2 ^ 32 *)
  assert (hdvd : Dvd_dvd_inst1 Nat Nat_instDvd 256%Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)))).
  { exact (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)) (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) hle). }
  apply (UInt32_toNat_inj (UInt8_toUInt32 (UInt64_toUInt8 n))
    (HMod_hMod_inst7 UInt32 UInt32 UInt32 (instHMod_inst1 UInt32 instModUInt32) (UInt64_toUInt32 n)
      (OfNat_ofNat_inst1 UInt32 256%Nat (UInt32_instOfNat 256%Nat)))).
  rewrite (to_eq _ _ _ (UInt8_toNat_toUInt32 (UInt64_toUInt8 n))), (to_eq _ _ _ (UInt64_toNat_toUInt8 n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_mod (UInt64_toUInt32 n) (OfNat_ofNat_inst1 UInt32 256%Nat
    (UInt32_instOfNat 256%Nat)))).
  rewrite (to_eq _ _ _ (UInt64_toNat_toUInt32 n)).
  (* (256 : UInt32) is UInt32.ofNat 256 by the instance UInt32.instOfNat *)
  change (UInt32_toNat (OfNat_ofNat_inst1 UInt32 256%Nat (UInt32_instOfNat 256%Nat)))
    with (UInt32_toNat (UInt32_ofNat 256%Nat)).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' 256%Nat)).
  rewrite (RootNat.mod_small 256%Nat _ hlt').
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd 256%Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
    (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) (UInt64_toNat n) hdvd)).
  (* n.toNat % 2 ^ 8 = n.toNat % 256: 2 ^ 8 and 256 are the same small number *)
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt64ToUInt32ToUInt8_checked as lean.UInt64_toUInt32_toUInt8.checked.
