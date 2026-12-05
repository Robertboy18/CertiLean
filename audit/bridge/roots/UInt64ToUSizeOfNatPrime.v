(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.toUSize_ofNat' (Init/Data/UInt/Lemmas.lean:1147, Lean 4.35):
   (UInt64.ofNat n).toUSize = USize.ofNat n for every n : Nat, on both platforms.  It is a theorem of
   check_sound's closure whose import times out at the Lean Line Timeout: its Lean proof (USize.toNat.inj (by simp)) uses mod_uInt64Size_uSizeSize, whose statement has
   UInt64.size, the literal 18446744073709551616, against the [2 ^ 64] of UInt64.toNat_ofNat'.
   This proof applies USize.toNat.inj with Lean's UInt64.toNat_toUSize, UInt64.toNat_ofNat', mod_uInt64Size_uSizeSize
   and USize.toNat_ofNat', and transports mod_uInt64Size_uSizeSize from UInt64.size to [2 ^ 64] once, along pow64
   (nat_of_Nat and lia, which compute in binary), by a match: no rewrite with a closed equation.  USize.size is
   Lean's abbreviation of [2 ^ System.Platform.numBits], which stays a variable.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt64ToUSizeOfNatPrimeM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation P64 := (RootNat.nPow (N 2%Nat) (N 64%Nat)).
Local Abbreviation PN := (RootNat.nPow (N 2%Nat) System_Platform_numBits).
Abbreviation of_eq' := RootEq.nat_inj.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 64%Nat)) with 64%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
(* [2 ^ 64] as Lean's UInt64.size (the UInt64ToUSizeAdd.v lemma) *)
Lemma pow64 : @Logic.eq Nat P64 UInt64_size.
Proof. apply of_eq'. rewrite RootNat.of_pow. unfold UInt64_size. lits. lia. Qed.
Abbreviation lean_eq := RootEq.of_eq.
(* n % 2 ^ 64 % 2 ^ numBits = n % 2 ^ numBits, Lean's mod_uInt64Size_uSizeSize along pow64 *)
Lemma mod_mod64 (n : Nat) :
  @LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nMod n P64) PN) (RootNat.nMod n PN).
Proof.
  exact (match lean_eq _ _ _ pow64 in LeanImport.Lean.eq _ z return
           (@LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nMod n z) PN) (RootNat.nMod n PN) ->
            @LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nMod n P64) PN) (RootNat.nMod n PN))
         with LeanImport.Lean.eq_refl _ => fun h => h end
    (mod_uInt64Size_uSizeSize n)).
Qed.
Definition UInt64ToUSizeOfNatPrime_checked :
  (forall (v_n : Nat), (@LeanImport.Lean.eq USize (@UInt64_toUSize (@UInt64_ofNat v_n)) (@USize_ofNat v_n))).
Proof.
  intros n.
  (* (UInt64.ofNat n).toUSize.toNat = (UInt64.ofNat n).toNat % 2 ^ numBits = n % 2 ^ 64 % 2 ^ numBits
     = n % 2 ^ numBits = (USize.ofNat n).toNat *)
  assert (H : @LeanImport.Lean.eq Nat (USize_toNat (UInt64_toUSize (UInt64_ofNat n))) (USize_toNat (USize_ofNat n))).
  { exact (Eq_trans _ _ _ _ (UInt64_toNat_toUSize (UInt64_ofNat n))
      (Eq_trans _ _ _ _ (congrArg _ _ _ _ (fun z => RootNat.nMod z PN) (UInt64_toNat_ofNat' n))
        (Eq_trans _ _ _ _ (mod_mod64 n) (Eq_symm _ _ _ (USize_toNat_ofNat' n))))). }
  (* USize_toNat_inj is Lean's USize.toNat.inj (an implication) or, in a later file of a split import,
     USize.toNat_inj (an Iff) under the same name *)
  first [ exact (USize_toNat_inj _ _ H) | exact (Iff_mp _ _ (USize_toNat_inj _ _) H) ].
Qed.
End UInt64ToUSizeOfNatPrimeM.
Register UInt64ToUSizeOfNatPrimeM.UInt64ToUSizeOfNatPrime_checked as lean.UInt64_toUSize_ofNat'.checked.
