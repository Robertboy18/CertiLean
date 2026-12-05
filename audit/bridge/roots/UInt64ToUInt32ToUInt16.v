(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toUInt32_toUInt16 (Init/Data/UInt/Lemmas.lean, next to
   UInt64.toUInt32_toUInt8): n.toUInt16.toUInt32 = n.toUInt32 % 65536 for every n : UInt64.  Lean's proof is
   UInt32.toNat.inj (by simp), whose simp proof makes the kernel compute 4294967296 % 65536 in the import's unary Nat:
   the import of its closure over CertBox.S002 stops on
   this theorem with "Stack overflow.".  The proof is
   UInt64ToUInt32ToUInt8.v's with 16 for 8: both sides as Nat values (UInt32.toNat.inj), UInt16.toNat_toUInt32,
   UInt64.toNat_toUInt16, UInt32.toNat_mod, UInt64.toNat_toUInt32 and UInt32.toNat_ofNat' give
   n.toNat % 2 ^ 16 = n.toNat % 2 ^ 32 % (65536 % 2 ^ 32); 65536 % 2 ^ 32 = 65536 is RootNat.mod_small (the bound in
   nat, with Nat.pow 2 32 written as a product of twos for lia, as RootU32.v does); n.toNat % 2 ^ 32 % 65536 is
   n.toNat % 65536 by Nat.mod_mod_of_dvd at 2 ^ 16 divides 2 ^ 32 (Nat.pow_dvd_pow at 16 <= 32).  The import writes
   65536 as sixteen doublings of 1 (RootNat.L65536); 2 ^ 16 = 65536 is UIntBounds.pow2_succ' sixteen times, so the
   kernel compares two chains of sixteen doublings and computes no power.  No premise is added. *)
Definition UInt64ToUInt32ToUInt16_checked :
  (forall (v_n : UInt64), (@LeanImport.Lean.eq UInt32 (@UInt16_toUInt32 (@UInt64_toUInt16 v_n))
    (@HMod_hMod_inst7 UInt32 UInt32 UInt32 (@instHMod_inst1 UInt32 instModUInt32) (@UInt64_toUInt32 v_n)
      (@OfNat_ofNat_inst1 UInt32 RootNat.L65536 (@UInt32_instOfNat RootNat.L65536))))).
Proof.
  intros n.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  (* 16 <= 32 as Lean's Nat.le, in nat *)
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
  { apply RootNat.to_le. rewrite !RootNat.ofnat_nat. cbn [nat_of_Nat]. lia. }
  (* 2 ^ 16 is the import's 65536: sixteen doublings of 1 *)
  assert (h16 : RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat)) = RootNat.L65536).
  { change (Nat_pow 2%Nat 16%Nat = RootNat.L65536). rewrite !UIntBounds.pow2_succ'. reflexivity. }
  (* 65536 < 2 ^ 32 in nat *)
  assert (hlt' : (nat_of_Nat RootNat.L65536 < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))))%nat).
  { repeat first [ rewrite RootNat.of_pow | rewrite RootNat.ofnat_nat | rewrite RootNat.of_double
                 | progress cbn [nat_of_Nat] ].
    repeat rewrite Nat.pow_succ_r'. rewrite Nat.pow_0_r. lia. }
  (* 65536 divides 2 ^ 32: Nat.pow_dvd_pow states 2 ^ 16 divides 2 ^ 32 *)
  assert (hdvd : Dvd_dvd_inst1 Nat Nat_instDvd RootNat.L65536 (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat
      (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)))).
  { pose proof (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)) (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) hle) as H.
    rewrite h16 in H. exact H. }
  apply (UInt32_toNat_inj (UInt16_toUInt32 (UInt64_toUInt16 n))
    (HMod_hMod_inst7 UInt32 UInt32 UInt32 (instHMod_inst1 UInt32 instModUInt32) (UInt64_toUInt32 n)
      (OfNat_ofNat_inst1 UInt32 RootNat.L65536 (UInt32_instOfNat RootNat.L65536)))).
  rewrite (to_eq _ _ _ (UInt16_toNat_toUInt32 (UInt64_toUInt16 n))), (to_eq _ _ _ (UInt64_toNat_toUInt16 n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_mod (UInt64_toUInt32 n) (OfNat_ofNat_inst1 UInt32 RootNat.L65536
    (UInt32_instOfNat RootNat.L65536)))).
  rewrite (to_eq _ _ _ (UInt64_toNat_toUInt32 n)).
  (* (65536 : UInt32) is UInt32.ofNat 65536 by the instance UInt32.instOfNat *)
  change (UInt32_toNat (OfNat_ofNat_inst1 UInt32 RootNat.L65536 (UInt32_instOfNat RootNat.L65536)))
    with (UInt32_toNat (UInt32_ofNat RootNat.L65536)).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' RootNat.L65536)).
  rewrite (RootNat.mod_small RootNat.L65536 _ hlt').
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd RootNat.L65536 (RootNat.nPow (OfNat_ofNat_inst1 Nat 2%Nat
    (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) (UInt64_toNat n) hdvd)).
  (* n.toNat % 2 ^ 16 = n.toNat % 65536 *)
  rewrite h16.
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt64ToUInt32ToUInt16_checked as lean.UInt64_toUInt32_toUInt16.checked.
