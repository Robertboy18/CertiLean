(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toUInt8_ofNat' (Init/Data/UInt/Lemmas.lean):
   (UInt32.ofNat n).toUInt8 = UInt8.ofNat n for every n.  Lean's proof is UInt8.toNat.inj (by simp), whose simp
   proof decides 256 divides 2 ^ 32 on the literals; the import's unary Nat does not: the import of its closure stops on this theorem with "Stack overflow.".  This proof takes
   the same steps without computing a power: both sides as Nat values (UInt8.toNat.inj), UInt32.toNat_toUInt8
   and UInt32.toNat_ofNat' give n % 2 ^ 32 % 2 ^ 8; that is n % 2 ^ 8 by Nat.mod_mod_of_dvd at 2 ^ 8 divides
   2 ^ 32 (Nat.pow_dvd_pow at 8 <= 32, UIntBounds.le_iterD_add on doublings of 1; UIntBounds.v, which run.sh loads
   first), which is UInt8.toNat_ofNat'.  No power is compared with a literal.  No premise is added. *)
Definition UInt32_toUInt8_ofNat'_checked :
  forall (v_n : Nat), LeanImport.Lean.eq (UInt32_toUInt8 (UInt32_ofNat v_n)) (UInt8_ofNat v_n).
Proof.
  intros n.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
  { first
      [ exact (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 2 3)
      | (change (Nat_le (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
           (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))); repeat constructor) ]. }
  apply (UInt8_toNat_inj (UInt32_toUInt8 (UInt32_ofNat n)) (UInt8_ofNat n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_toUInt8 (UInt32_ofNat n))).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' n)).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat)))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)))
    n
    (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))
       (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)) (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) hle))).
  rewrite (to_eq _ _ _ (UInt8_toNat_ofNat' n)).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt32_toUInt8_ofNat'_checked as lean.UInt32_toUInt8_ofNat'.checked.
