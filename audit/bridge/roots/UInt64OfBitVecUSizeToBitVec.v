(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofBitVec_uSizeToBitVec (Init/Data/UInt/Lemmas.lean:598, Lean 4.35):
   UInt64.ofBitVec (n.toBitVec.setWidth 64) = n.toUInt64 for every n : USize, on both platforms.  A
   theorem of check_sound's closure whose import times out
   (Lean Line Timeout): its Lean proof (UInt64.toNat.inj (by simp)) uses USize.toNat_mod_uInt64Size at [2 ^ 64],
   whose statement has UInt64.size, the literal 18446744073709551616.  This proof applies
   UInt64.toNat.inj with Lean's UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, USize.toNat_toBitVec and
   USize.toNat_toUInt64, and transports USize.toNat_mod_uInt64Size from UInt64.size to [2 ^ 64] once, along pow64
   (nat_of_Nat and lia, which compute in binary), by a match: no rewrite with a closed equation and no conversion of
   a closed term.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64OfBitVecUSizeToBitVecM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation P64 := (RootNat.nPow (N 2%Nat) (N 64%Nat)).
Abbreviation of_eq' := RootEq.nat_inj.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 64%Nat)) with 64%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
(* [2 ^ 64] as Lean's UInt64.size (the UInt64ToUSizeAdd.v lemma) *)
Lemma pow64 : @Logic.eq Nat P64 UInt64_size.
Proof. apply of_eq'. rewrite RootNat.of_pow. unfold UInt64_size. lits. lia. Qed.
Abbreviation lean_eq := RootEq.of_eq.
(* n.toNat % 2 ^ 64 = n.toNat, from USize.toNat_mod_uInt64Size (its checked replacement) along pow64 *)
Lemma mod64 (n : USize) : @LeanImport.Lean.eq Nat (RootNat.nMod (USize_toNat n) P64) (USize_toNat n).
Proof.
  exact (match lean_eq _ _ _ pow64 in LeanImport.Lean.eq _ z return
           (@LeanImport.Lean.eq Nat (RootNat.nMod (USize_toNat n) z) (USize_toNat n) ->
            @LeanImport.Lean.eq Nat (RootNat.nMod (USize_toNat n) P64) (USize_toNat n))
         with LeanImport.Lean.eq_refl _ => fun h => h end
    (USize_toNat_mod_uInt64Size_checked n)).
Qed.
Definition UInt64OfBitVecUSizeToBitVec_checked :
  (forall (v_n : USize), (@LeanImport.Lean.eq UInt64
    (@UInt64_ofBitVec (@BitVec_setWidth System_Platform_numBits (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))
      (@USize_toBitVec v_n)))
    (@USize_toUInt64 v_n))).
Proof.
  intros n.
  (* (ofBitVec (n.toBitVec.setWidth 64)).toNat = (n.toBitVec.setWidth 64).toNat = n.toBitVec.toNat % 2 ^ 64
     = n.toNat % 2 ^ 64 = n.toNat = n.toUInt64.toNat *)
  assert (H : @LeanImport.Lean.eq Nat
    (UInt64_toNat (UInt64_ofBitVec (BitVec_setWidth System_Platform_numBits (N 64%Nat) (USize_toBitVec n))))
    (UInt64_toNat (USize_toUInt64 n))).
  { exact (Eq_trans _ _ _ _ (UInt64_toNat_ofBitVec (BitVec_setWidth System_Platform_numBits (N 64%Nat) (USize_toBitVec n)))
      (Eq_trans _ _ _ _ (BitVec_toNat_setWidth System_Platform_numBits (N 64%Nat) (USize_toBitVec n))
        (Eq_trans _ _ _ _ (congrArg _ _ _ _ (fun z => RootNat.nMod z P64) (USize_toNat_toBitVec n))
          (Eq_trans _ _ _ _ (mod64 n) (Eq_symm _ _ _ (USize_toNat_toUInt64 n)))))). }
  (* UInt64_toNat_inj is Lean's UInt64.toNat.inj (an implication) or, in a later file of a split import,
     UInt64.toNat_inj (an Iff) under the same name *)
  first [ exact (UInt64_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) H) ].
Qed.
End UInt64OfBitVecUSizeToBitVecM.
Register UInt64OfBitVecUSizeToBitVecM.UInt64OfBitVecUSizeToBitVec_checked as lean.UInt64_ofBitVec_uSizeToBitVec.checked.
