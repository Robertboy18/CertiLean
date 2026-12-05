(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofBitVec_shiftRight (Init/Data/UInt/Bitwise.lean:663, the same text at Lean
   4.35 and 4.36): UInt64.ofBitVec (a >>> b) = UInt64.ofBitVec a >>> UInt64.ofNat b for every a : BitVec 64 and b < 64.
   A theorem of check_sound's closure whose
   Lean proof (by simp [Nat.mod_eq_of_lt hb]) converts 64 % 2 ^ 64 (as UInt64.ofBitVec_shiftLeft,
   UInt64OfBitVecShiftLeft.v).  This proof applies UInt64.toBitVec_inj; the toBitVec of the UInt64 shift is, by
   definition, a >>> ((b % 2 ^ 64) % (64 % 2 ^ 64)) (UInt64.shiftRight, UInt64.mod, BitVec.umod, BitVec.ofNat), and
   ShiftAmount.mod_width (ShiftAmount.v, for every width) rewrites the amount to b with b < 64; 2 ^ 64 stays a power
   and is never computed.  No premise is added. *)
Definition UInt64OfBitVecShiftRight_checked :
  (forall (v_a : (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))), (forall (v_b : Nat), (forall (v_hb :
      (@LT_lt_inst1 Nat instLTNat v_b (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))), (@LeanImport.Lean.eq
      UInt64 (@UInt64_ofBitVec (@HShiftRight_hShiftRight_inst7 (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat
      64%Nat))) Nat (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@BitVec_instHShiftRightNat
      (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) v_a v_b)) (@HShiftRight_hShiftRight_inst7 UInt64 UInt64
      UInt64 (@instHShiftRightOfShiftRight_inst1 UInt64 instShiftRightUInt64) (@UInt64_ofBitVec v_a) (@UInt64_ofNat
      v_b)))))).
Proof.
  intros a b hb.
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (UInt64_toBitVec_inj x y) as [f _]; apply f end.
  change (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))
    (BitVec_ushiftRight (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) a b)
    (BitVec_ushiftRight (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) a
       (RootNat.nMod (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64
           (instOfNatNat 64)))) (RootNat.nMod (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) (RootNat.nPow
           (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))))).
  assert (hw : (nat_of_Nat b < nat_of_Nat (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))%nat).
  { apply RootNat.of_le in hb. exact hb. }
  rewrite (ShiftAmount.mod_width b (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)) hw).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt64OfBitVecShiftRight_checked as lean.UInt64_ofBitVec_shiftRight.checked.
