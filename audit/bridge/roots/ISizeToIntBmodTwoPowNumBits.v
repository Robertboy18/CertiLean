(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's ISize.toInt_bmod_two_pow_numBits (Init/Data/SInt/Lemmas.lean:573, Lean 4.35):
   x.toInt.bmod (2 ^ System.Platform.numBits) = x.toInt for every x : ISize, on both platforms.  A
   theorem of check_sound's closure whose import times out at 30 s.  Lean's proof
   (Int.bmod_eq_of_le with cases System.Platform.numBits_eq and simp_all) computes both platforms' powers.
   ISize.toInt x is by definition x.toBitVec.toInt, so the statement is Lean's BitVec.toInt_bmod_cancel at the width
   System.Platform.numBits, which stays a variable: no case on the platform, no power is computed, no closed equation
   is rewritten.  No premise is added. *)
Module ISizeToIntBmodTwoPowNumBitsM.
Definition ISizeToIntBmodTwoPowNumBits_checked :
  (forall (v_x : ISize), (@LeanImport.Lean.eq Int (@Int_bmod (@ISize_toInt v_x) (@HPow_hPow_inst7 Nat Nat Nat
    (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat))
    System_Platform_numBits)) (@ISize_toInt v_x))) :=
  fun v_x => BitVec_toInt_bmod_cancel System_Platform_numBits (ISize_toBitVec v_x).
End ISizeToIntBmodTwoPowNumBitsM.
Register ISizeToIntBmodTwoPowNumBitsM.ISizeToIntBmodTwoPowNumBits_checked as lean.ISize_toInt_bmod_two_pow_numBits.checked.
