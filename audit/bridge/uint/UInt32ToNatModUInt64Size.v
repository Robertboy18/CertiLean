(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toNat_mod_uInt64Size (Init/Data/UInt/Lemmas.lean, the same text at
   Lean 4.35 and 4.36): n.toNat % UInt64.size = n.toNat for every n : UInt32.  Lean's proof is
   Nat.mod_eq_of_lt (Nat.lt_trans n.toNat_lt (by decide)), whose decide evaluates Nat.decLt on 2 ^ 32 and the
   literal UInt64.size; the import's unary Nat does not do that in time: the import of check_sound's closure stops on this theorem with "Timed out (Lean Line
   Timeout)".  This proof is Lean's with the decide replaced by a bound that computes no power: 2 ^ 32 is rewritten
   to 32 doublings of 1, which are less than 33 and at most 64 doublings (UIntBounds.v, which run.sh loads first),
   and the kernel compares 2 ^ 64, rewritten to 64 doublings, with UInt64.size's chain of doublings.  n.toNat < 2 ^ 32
   is the bound of the Fin of n's BitVec 32, as in UInt64ToNatLtSize.v.  No premise is added. *)
Lemma UInt32_toNat_mod_uInt64Size_lt_iterD_succ (k : nat) :
  Nat_le (Nat_succ (UIntBounds.iterD k (Nat_succ Nat_zero)))
    (UIntBounds.iterD (Datatypes.S k) (Nat_succ Nat_zero)).
Proof.
  induction k as [|k IH]; cbn [UIntBounds.iterD].
  - cbn. constructor.
  - exact (UIntBounds.lt_double_0 _ _ IH).
Qed.

Lemma UInt32_toNat_mod_uInt64Size_bound :
  LT_lt_inst1 Nat instLTNat
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    UInt64_size.
Proof.
  assert (h : Nat_le (Nat_succ (Nat_pow 2 (UIntBounds.Nat_of_nat' 32))) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64))).
  { rewrite (UIntBounds.pow2_iterD 32), (UIntBounds.pow2_iterD 64).
    exact (UIntBounds.le_trans' _ _ _ (UInt32_toNat_mod_uInt64Size_lt_iterD_succ 32)
      (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 31 33)). }
  change (Nat_le (Nat_succ (Nat_pow 2 (UIntBounds.Nat_of_nat' 32))) (Nat_pow 2 64)) in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.

Definition UInt32_toNat_mod_uInt64Size_checked :
  forall n : UInt32,
    LeanImport.Lean.eq (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt32_toNat n) UInt64_size)
      (UInt32_toNat n) :=
  fun n => Nat_mod_eq_of_lt (UInt32_toNat n) UInt64_size
    (Nat_lt_trans (UInt32_toNat n)
       (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
          (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
       UInt64_size (LeanImport.Lean.isLt _ (BitVec_toFin _ (UInt32_toBitVec n))) UInt32_toNat_mod_uInt64Size_bound).
Register UInt32_toNat_mod_uInt64Size_checked as lean.UInt32_toNat_mod_uInt64Size.checked.
