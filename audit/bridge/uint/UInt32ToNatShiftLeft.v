(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toNat_shiftLeft
   ((a <<< b).toNat = a.toNat <<< (b.toNat % 32) % 2 ^ 32).  Lean's proof
   computes (32#32).toNat = 32 % 2 ^ 32 = 32 and compares 2 ^ 32 with the
   literal 4294967296; this one proves 32 < 2 ^ 32 by rewriting 2 ^ 32 to 32
   doublings of 1 (UIntBounds.v, which run.sh loads first) and otherwise
   follows Lean's proof through BitVec.toNat_shiftLeft. *)
Lemma UInt32_shl_eq_trans (x y z : Nat) :
  LeanImport.Lean.eq x y -> LeanImport.Lean.eq y z -> LeanImport.Lean.eq x z.
Proof. intros e1 e2. destruct e2. exact e1. Qed.

Lemma UInt32_shl_congr (f : Nat -> Nat) (x y : Nat) :
  LeanImport.Lean.eq x y -> LeanImport.Lean.eq (f x) (f y).
Proof. intros e. destruct e. exact (LeanImport.Lean.eq_refl _). Qed.

Lemma UInt32_shl_lt_64 : Nat_le 33 (UIntBounds.iterD 6 (Nat_succ Nat_zero)).
Proof. apply LeanImport.Lean.nat_le_Nat_le. apply PeanoNat.Nat.leb_le. reflexivity. Qed.

Lemma UInt32_shl_lt_32 : Nat_le 33 (Nat_pow 2 32).
Proof.
  change (Nat_le 33 (Nat_pow 2 (UIntBounds.Nat_of_nat' 32))).
  rewrite (UIntBounds.pow2_iterD 32).
  exact (UIntBounds.le_trans' _ _ _ UInt32_shl_lt_64 (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 26 6)).
Qed.

Lemma UInt32_shl_toNat_32 :
  LeanImport.Lean.eq (BitVec_toNat 32 (OfNat_ofNat_inst1 (BitVec 32) 32 (BitVec_instOfNat 32 32))) 32.
Proof.
  exact (UInt32_shl_eq_trans _ _ _ (BitVec_toNat_ofNat 32 32) (Nat_mod_eq_of_lt 32 _ UInt32_shl_lt_32)).
Qed.

Lemma UInt32_toNat_shiftLeft_proof (a b : UInt32) :
  LeanImport.Lean.eq
  (UInt32_toNat (HShiftLeft_hShiftLeft_inst7 UInt32 UInt32 UInt32 (instHShiftLeftOfShiftLeft_inst1 UInt32 instShiftLeftUInt32) a b))
  (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod)
    (HShiftLeft_hShiftLeft_inst7 Nat Nat Nat (instHShiftLeftOfShiftLeft_inst1 Nat Nat_instShiftLeft) (UInt32_toNat a)
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt32_toNat b) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))).
Proof.
  refine (UInt32_shl_eq_trans _ _ _
    (BitVec_toNat_shiftLeft 32
       (BitVec_toNat 32 (HMod_hMod_inst7 (BitVec 32) (BitVec 32) (BitVec 32) (instHMod_inst1 (BitVec 32) (BitVec_instMod 32))
          (UInt32_toBitVec b) (OfNat_ofNat_inst1 (BitVec 32) 32 (BitVec_instOfNat 32 32))))
       (UInt32_toBitVec a)) _).
  exact (UInt32_shl_congr (fun k =>
    HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod)
      (HShiftLeft_hShiftLeft_inst7 Nat Nat Nat (instHShiftLeftOfShiftLeft_inst1 Nat Nat_instShiftLeft) (UInt32_toNat a)
         (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt32_toNat b) k))
      (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
         (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
    _ _ UInt32_shl_toNat_32).
Qed.

Definition UInt32_toNat_shiftLeft_checked :
  forall a b : UInt32,
  LeanImport.Lean.eq
  (UInt32_toNat (HShiftLeft_hShiftLeft_inst7 UInt32 UInt32 UInt32 (instHShiftLeftOfShiftLeft_inst1 UInt32 instShiftLeftUInt32) a b))
  (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod)
    (HShiftLeft_hShiftLeft_inst7 Nat Nat Nat (instHShiftLeftOfShiftLeft_inst1 Nat Nat_instShiftLeft) (UInt32_toNat a)
       (HMod_hMod_inst7 Nat Nat Nat (instHMod_inst1 Nat Nat_instMod) (UInt32_toNat b) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))
    (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
       (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))) :=
  UInt32_toNat_shiftLeft_proof.
Register UInt32_toNat_shiftLeft_checked as lean.UInt32_toNat_shiftLeft.checked.
