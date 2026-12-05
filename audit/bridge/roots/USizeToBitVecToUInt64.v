(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's USize.toBitVec_toUInt64 (Init/Data/UInt/Lemmas.lean:480, Lean 4.35):
   n.toUInt64.toBitVec = n.toBitVec.setWidth 64 for every n : USize, on both platforms.  It is a theorem
   of check_sound's closure whose import times out at the Lean Line Timeout: its Lean proof (BitVec.eq_of_toNat_eq
   (by simp)) uses USize.toNat_mod_uInt64Size at [2 ^ 64], whose statement has UInt64.size, the literal
   18446744073709551616, so the kernel compares the two in the import's unary arithmetic.
   This proof uses the same Lean lemmas (BitVec.eq_of_toNat_eq, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
   USize.toNat_toUInt64, USize.toNat_toBitVec, USize.toNat_mod_uInt64Size) and transports [2 ^ 64] to UInt64.size
   once, along pow64 (nat_of_Nat and lia, which compute in binary), by a match: no rewrite with a closed equation
   and no conversion of a closed term.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module USizeToBitVecToUInt64M.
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
Definition USizeToBitVecToUInt64_checked :
  (forall (v_n : USize), (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))
    (@UInt64_toBitVec (@USize_toUInt64 v_n))
    (@BitVec_setWidth System_Platform_numBits (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)) (@USize_toBitVec v_n)))).
Proof.
  intros n.
  apply BitVec_eq_of_toNat_eq.
  (* toNat of the left: n.toUInt64.toBitVec.toNat = n.toUInt64.toNat = n.toNat; of the right:
     (n.toBitVec.setWidth 64).toNat = n.toBitVec.toNat % 2 ^ 64 = n.toNat % 2 ^ 64 *)
  exact (Eq_trans _ _ _ _ (UInt64_toNat_toBitVec (USize_toUInt64 n))
    (Eq_trans _ _ _ _ (USize_toNat_toUInt64 n)
      (Eq_trans _ _ _ _ (Eq_symm _ _ _ (mod64 n))
        (Eq_symm _ _ _ (Eq_trans _ _ _ _
          (BitVec_toNat_setWidth System_Platform_numBits (N 64%Nat) (USize_toBitVec n))
          (congrArg _ _ _ _ (fun z => RootNat.nMod z P64) (USize_toNat_toBitVec n))))))).
Qed.
End USizeToBitVecToUInt64M.
Register USizeToBitVecToUInt64M.USizeToBitVecToUInt64_checked as lean.USize_toBitVec_toUInt64.checked.
