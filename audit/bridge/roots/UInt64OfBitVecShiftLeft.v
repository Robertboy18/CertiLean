(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofBitVec_shiftLeft (Init/Data/UInt/Bitwise.lean:568, the same text at Lean
   4.35 and 4.36): UInt64.ofBitVec (a <<< b) = UInt64.ofBitVec a <<< UInt64.ofNat b for every a : BitVec 64 and b < 64.
   The import of check_sound's closure reaches it, and Lean's proof (by simp) converts [2 ^ 64] (as UInt64.ofNat_toNat,
   UInt64OfNatToNat.v). This proof applies UInt64.toBitVec_inj; the toBitVec of the UInt64 shift is, by definition,
   a <<< ((b % 2 ^ 64) % (64 % 2 ^ 64)) (UInt64.shiftLeft, UInt64.mod, BitVec.umod, BitVec.ofNat), and RootNat.mod_small
   removes the three [%] with b < 64 < 2 ^ 64; [2 ^ 64] stays a power and is never computed (64 < 2 ^ 64 is
   Nat.pow_gt_lin_r in Rocq's nat). *)
Definition UInt64OfBitVecShiftLeft_checked :
  (forall (v_a : (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))), (forall (v_b : Nat), (forall (v_hb :
      (@LT_lt_inst1 Nat instLTNat v_b (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))), (@LeanImport.Lean.eq
      UInt64 (@UInt64_ofBitVec (@HShiftLeft_hShiftLeft_inst7 (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat
      64%Nat))) Nat (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@BitVec_instHShiftLeftNat
      (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) v_a v_b)) (@HShiftLeft_hShiftLeft_inst7 UInt64 UInt64
      UInt64 (@instHShiftLeftOfShiftLeft_inst1 UInt64 instShiftLeftUInt64) (@UInt64_ofBitVec v_a) (@UInt64_ofNat
      v_b)))))).
Proof.
  intros a b hb.
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (UInt64_toBitVec_inj x y) as [f _]; apply f end.
  change (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
    (BitVec_shiftLeft (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) a b)
    (BitVec_shiftLeft (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) a
       (RootNat.nMod (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64
           (instOfNatNat 64)))) (RootNat.nMod (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) (RootNat.nPow
           (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))))).
  assert (hp : (nat_of_Nat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1
      Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))%nat).
  { rewrite RootNat.of_pow, !RootNat.ofnat_nat. cbn [nat_of_Nat]. apply Nat.pow_gt_lin_r. lia. }
  assert (h64 : (nat_of_Nat b < nat_of_Nat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))%nat).
  { apply RootNat.of_le in hb. exact hb. }
  assert (hbp : (nat_of_Nat b < nat_of_Nat (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1
      Nat 64 (instOfNatNat 64))))%nat) by lia.
  rewrite (RootNat.mod_small b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64
      (instOfNatNat 64))) hbp).
  rewrite (RootNat.mod_small (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2
      (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) hp).
  rewrite (RootNat.mod_small b (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) h64).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt64OfBitVecShiftLeft_checked as lean.UInt64_ofBitVec_shiftLeft.checked.
