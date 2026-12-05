(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.toUInt32_toUInt8 (Init/Data/UInt/Lemmas.lean, next to
   UInt64.toUInt32_toUInt8): n.toUInt8.toUInt32 = n.toUInt32 % 256 for every n : USize.  Lean's proof is
   UInt32.toNat.inj (by simp), whose simp proof makes the kernel compute 4294967296 % 256 in the import's unary Nat:
   the import of its closure over CertBox.S002 stops on this
   theorem with "Stack overflow.".  The proof is UInt64ToUInt32ToUInt8.v's
   with USize for UInt64: USize.toNat_toUInt8 and USize.toNat_toUInt32 (n.toNat % 2 ^ 8, n.toNat % 2 ^ 32) for the
   UInt64 lemmas, RootNat.mod_small at 256 < 2 ^ 32 and Nat.mod_mod_of_dvd at 2 ^ 8 divides 2 ^ 32; 2 ^ 32 is never
   computed.  No premise is added. *)
Definition USizeToUInt32ToUInt8_checked :
  (forall (v_n : USize), (@LeanImport.Lean.eq UInt32 (@UInt8_toUInt32 (@USize_toUInt8 v_n))
    (@HMod_hMod_inst7 UInt32 UInt32 UInt32 (@instHMod_inst1 UInt32 instModUInt32) (@USize_toUInt32 v_n)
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
  apply (UInt32_toNat_inj (UInt8_toUInt32 (USize_toUInt8 n))
    (HMod_hMod_inst7 UInt32 UInt32 UInt32 (instHMod_inst1 UInt32 instModUInt32) (USize_toUInt32 n)
      (OfNat_ofNat_inst1 UInt32 256%Nat (UInt32_instOfNat 256%Nat)))).
  rewrite (to_eq _ _ _ (UInt8_toNat_toUInt32 (USize_toUInt8 n))), (to_eq _ _ _ (USize_toNat_toUInt8 n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_mod (USize_toUInt32 n) (OfNat_ofNat_inst1 UInt32 256%Nat
    (UInt32_instOfNat 256%Nat)))).
  rewrite (to_eq _ _ _ (USize_toNat_toUInt32 n)).
  (* (256 : UInt32) is UInt32.ofNat 256 by the instance UInt32.instOfNat *)
  change (UInt32_toNat (OfNat_ofNat_inst1 UInt32 256%Nat (UInt32_instOfNat 256%Nat)))
    with (UInt32_toNat (UInt32_ofNat 256%Nat)).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' 256%Nat)).
  rewrite (RootNat.mod_small 256%Nat _ hlt').
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd 256%Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
    (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) (USize_toNat n) hdvd)).
  (* n.toNat % 2 ^ 8 = n.toNat % 256: 2 ^ 8 and 256 are the same small number *)
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register USizeToUInt32ToUInt8_checked as lean.USize_toUInt32_toUInt8.checked.
