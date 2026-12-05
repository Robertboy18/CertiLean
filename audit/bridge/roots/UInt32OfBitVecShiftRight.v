(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt32.ofBitVec_shiftRight (Init/Data/UInt/Bitwise.lean:661, the same text at Lean
   4.35 and 4.36): UInt32.ofBitVec (a >>> b) = UInt32.ofBitVec a >>> UInt32.ofNat b for every a : BitVec 32 and b < 32.
   A theorem of check_sound's closure whose
   Lean proof (by simp [Nat.mod_eq_of_lt hb]) converts 32 % 2 ^ 32 (as UInt64.ofBitVec_shiftLeft,
   UInt64OfBitVecShiftLeft.v).  This proof applies UInt32.toBitVec_inj; the toBitVec of the UInt32 shift is, by
   definition, a >>> ((b % 2 ^ 32) % (32 % 2 ^ 32)) (UInt32.shiftRight, UInt32.mod, BitVec.umod, BitVec.ofNat), and
   ShiftAmount.mod_width (ShiftAmount.v, for every width) rewrites the amount to b with b < 32; 2 ^ 32 stays a power
   and is never computed.  No premise is added. *)
Definition UInt32OfBitVecShiftRight_checked :
  (forall (v_a : (@BitVec (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat)))), (forall (v_b : Nat), (forall (v_hb :
      (@LT_lt_inst1 Nat instLTNat v_b (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat)))), (@LeanImport.Lean.eq
      UInt32 (@UInt32_ofBitVec (@HShiftRight_hShiftRight_inst7 (@BitVec (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat
      32%Nat))) Nat (@BitVec (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@BitVec_instHShiftRightNat
      (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) v_a v_b)) (@HShiftRight_hShiftRight_inst7 UInt32 UInt32
      UInt32 (@instHShiftRightOfShiftRight_inst1 UInt32 instShiftRightUInt32) (@UInt32_ofBitVec v_a) (@UInt32_ofNat
      v_b)))))).
Proof.
  intros a b hb.
  match goal with |- @LeanImport.Lean.eq _ ?x ?y => destruct (UInt32_toBitVec_inj x y) as [f _]; apply f end.
  change (@LeanImport.Lean.eq (BitVec (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))
    (BitVec_ushiftRight (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) a b)
    (BitVec_ushiftRight (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) a
       (RootNat.nMod (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32
           (instOfNatNat 32)))) (RootNat.nMod (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) (RootNat.nPow
           (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32))))))).
  assert (hw : (nat_of_Nat b < nat_of_Nat (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)))%nat).
  { apply RootNat.of_le in hb. exact hb. }
  rewrite (ShiftAmount.mod_width b (OfNat_ofNat_inst1 Nat 32 (instOfNatNat 32)) hw).
  exact (LeanImport.Lean.eq_refl _).
Qed.
Register UInt32OfBitVecShiftRight_checked as lean.UInt32_ofBitVec_shiftRight.checked.
