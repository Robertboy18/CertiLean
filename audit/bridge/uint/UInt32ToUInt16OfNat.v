(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toUInt16_ofNat' (Init/Data/UInt/Lemmas.lean):
   (UInt32.ofNat n).toUInt16 = UInt16.ofNat n for every n.  Lean's proof is UInt16.toNat.inj (by simp), whose simp
   proof decides 65536 divides 2 ^ 32 on the literals; the import's unary Nat does not: the import of its closure stops on this theorem with "Stack overflow.".  This proof takes
   the same steps without computing a power: both sides as Nat values (UInt16.toNat.inj), UInt32.toNat_toUInt16
   and UInt32.toNat_ofNat' give n % 2 ^ 32 % 2 ^ 16; that is n % 2 ^ 16 by Nat.mod_mod_of_dvd at 2 ^ 16 divides
   2 ^ 32 (Nat.pow_dvd_pow at 16 <= 32, UIntBounds.le_iterD_add on doublings of 1; UIntBounds.v, which run.sh loads
   first), which is UInt16.toNat_ofNat'.  No power is compared with a literal.  No premise is added. *)
Definition UInt32_toUInt16_ofNat'_checked :
  forall (v_n : Nat), LeanImport.Lean.eq (UInt32_toUInt16 (UInt32_ofNat v_n)) (UInt16_ofNat v_n).
Proof.
  intros n.
  assert (to_eq : forall (T : Type) (x y : T), @LeanImport.Lean.eq T x y -> x = y).
  { intros T x y e. destruct e. reflexivity. }
  assert (hle : LE_le_inst1 Nat instLENat (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))
      (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))).
  { first
      [ exact (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 1 4)
      | (change (Nat_le (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))
           (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))); repeat constructor) ]. }
  apply (UInt16_toNat_inj (UInt32_toUInt16 (UInt32_ofNat n)) (UInt16_ofNat n)).
  rewrite (to_eq _ _ _ (UInt32_toNat_toUInt16 (UInt32_ofNat n))).
  rewrite (to_eq _ _ _ (UInt32_toNat_ofNat' n)).
  rewrite (to_eq _ _ _ (Nat_mod_mod_of_dvd
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat)))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)))
    n
    (Nat_pow_dvd_pow (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))
       (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat)) (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) hle))).
  rewrite (to_eq _ _ _ (UInt16_toNat_ofNat' n)).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt32_toUInt16_ofNat'_checked as lean.UInt32_toUInt16_ofNat'.checked.
