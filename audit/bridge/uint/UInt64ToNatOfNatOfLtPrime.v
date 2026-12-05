(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt64.toNat_ofNat_of_lt' (Init/Data/UInt/Lemmas.lean, in the theorems that
   declare_uint_theorems states for each UIntN, the same text at Lean 4.35 and 4.36): (UInt64.ofNat n).toNat = n for
   every n : Nat with n < UInt64.size.  Lean's proof is UInt32ToNatOfNatOfLtPrime.v's with 64 for 32: it rewrites with
   toNat, toBitVec_ofNat', BitVec.toNat_ofNat and Nat.mod_eq_of_lt h, so its last step meets n % 2 ^ 64 where h gives
   Nat.mod_eq_of_lt at n % UInt64.size, and the kernel compares 2 ^ 64 with the literal UInt64.size, which the
   import's unary Nat does not do in time: the import of check_sound's closure stops on
   this theorem with "Timed out (Lean Line Timeout)".  This proof is the same chain of rewrites with h turned into
   n < 2 ^ 64 first by UInt64_toNat_ofNat_of_lt'_bound, which compares 2 ^ 64, rewritten to 64 doublings of 1 by
   UIntBounds.pow2_succ' (UIntBounds.v, which run.sh loads first), with UInt64.size's chain of doublings: the proof of
   UInt64OfNatLT.v's UInt64_ofNatLT_bound, stated here again since UInt64OfNatLT.v is loaded only before
   UInt64.ofNatLT, which can come after this theorem in the export.  No premise is added. *)
Lemma UInt64_toNat_ofNat_of_lt'_bound (n : Nat) (h : LT_lt_inst1 Nat instLTNat n UInt64_size) :
  LT_lt_inst1 Nat instLTNat n
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))).
Proof.
  change (Nat_le (Nat_succ n) (Nat_pow 2 64)).
  rewrite !UIntBounds.pow2_succ'.
  exact h.
Qed.

Definition UInt64_toNat_ofNat_of_lt'_checked :
  forall n : Nat, LT_lt_inst1 Nat instLTNat n UInt64_size -> LeanImport.Lean.eq (UInt64_toNat (UInt64_ofNat n)) n :=
  fun n h => Eq_trans Nat (UInt64_toNat (UInt64_ofNat n))
    (BitVec_toNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) (UInt64_toBitVec (UInt64_ofNat n))) n
    (UInt64_toNat_eq_1 (UInt64_ofNat n))
    (Eq_trans Nat (BitVec_toNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) (UInt64_toBitVec (UInt64_ofNat n)))
       (BitVec_toNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))
          (BitVec_ofNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) n)) n
       (congrArg (BitVec (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) Nat (UInt64_toBitVec (UInt64_ofNat n))
          (BitVec_ofNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) n)
          (BitVec_toNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) (UInt64_toBitVec_ofNat' n))
       (Eq_trans Nat (BitVec_toNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))
             (BitVec_ofNat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) n))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) n
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) n
          (BitVec_toNat_ofNat n (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
          (Nat_mod_eq_of_lt n
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
             (UInt64_toNat_ofNat_of_lt'_bound n h)))).
Register UInt64_toNat_ofNat_of_lt'_checked as lean.UInt64_toNat_ofNat_of_lt'.checked.
