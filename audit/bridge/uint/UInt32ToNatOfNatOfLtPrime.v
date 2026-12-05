(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toNat_ofNat_of_lt' (Init/Data/UInt/Lemmas.lean, in the theorems that
   declare_uint_theorems states for each UIntN, the same text at Lean 4.35 and 4.36): (UInt32.ofNat n).toNat = n for
   every n : Nat with n < UInt32.size.  Lean's proof rewrites with toNat, toBitVec_ofNat', BitVec.toNat_ofNat and
   Nat.mod_eq_of_lt h, so its last step meets n % 2 ^ 32 where h gives Nat.mod_eq_of_lt at n % UInt32.size, and the
   kernel compares 2 ^ 32 with the literal UInt32.size, which the import's unary Nat does not do: the import of
   check_sound's closure stops on this theorem with
   "Stack overflow."  This proof is the same chain of rewrites with h turned into n < 2 ^ 32 first by
   UInt32_ofNatLT_bound (UIntBounds.v, which run.sh loads first), which compares 2 ^ 32, rewritten to 32 doublings of
   1, with UInt32.size's chain of doublings.  No premise is added. *)
Definition UInt32_toNat_ofNat_of_lt'_checked :
  forall n : Nat, LT_lt_inst1 Nat instLTNat n UInt32_size -> LeanImport.Lean.eq (UInt32_toNat (UInt32_ofNat n)) n :=
  fun n h => Eq_trans Nat (UInt32_toNat (UInt32_ofNat n))
    (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) (UInt32_toBitVec (UInt32_ofNat n))) n
    (UInt32_toNat_eq_1 (UInt32_ofNat n))
    (Eq_trans Nat (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) (UInt32_toBitVec (UInt32_ofNat n)))
       (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))
          (BitVec_ofNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) n)) n
       (congrArg (BitVec (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))) Nat (UInt32_toBitVec (UInt32_ofNat n))
          (BitVec_ofNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) n)
          (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))) (UInt32_toBitVec_ofNat' n))
       (Eq_trans Nat (BitVec_toNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))
             (BitVec_ofNat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) n))
          (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) n
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) n
          (BitVec_toNat_ofNat n (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
          (Nat_mod_eq_of_lt n
             (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
                (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
             (UInt32_ofNatLT_bound n h)))).
Register UInt32_toNat_ofNat_of_lt'_checked as lean.UInt32_toNat_ofNat_of_lt'.checked.
