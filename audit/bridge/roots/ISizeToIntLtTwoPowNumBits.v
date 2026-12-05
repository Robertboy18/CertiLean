(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's ISize.toInt_lt_two_pow_numBits (Init/Data/SInt/Lemmas.lean, Lean 4.35):
   x.toInt < 2 ^ (System.Platform.numBits - 1) for every x : ISize, on both platforms.  A
   theorem of check_sound's closure whose import times out at 30 s.  ISize.toInt x is by definition x.toBitVec.toInt, so the statement is
   Lean's BitVec.toInt_lt at the width System.Platform.numBits, which stays a variable: no case on the platform, no
   power is computed, no closed equation is rewritten.  No premise is added. *)
Module ISizeToIntLtTwoPowNumBitsM.
Definition ISizeToIntLtTwoPowNumBits_checked :
  (forall (v_x : ISize), (@LT_lt_inst1 Int Int_instLTInt (@ISize_toInt v_x) (@HPow_hPow_inst7 Int Nat Int
    (@instHPow_inst3 Int Nat (@instPowNat_inst1 Int Int_instNatPow)) (@OfNat_ofNat_inst1 Int 2%Nat (@instOfNat 2%Nat))
    (@HSub_hSub_inst7 Nat Nat Nat (@instHSub_inst1 Nat instSubNat) System_Platform_numBits
      (@OfNat_ofNat_inst1 Nat 1%Nat (@instOfNatNat 1%Nat)))))) :=
  fun v_x => BitVec_toInt_lt System_Platform_numBits (ISize_toBitVec v_x).
End ISizeToIntLtTwoPowNumBitsM.
Register ISizeToIntLtTwoPowNumBitsM.ISizeToIntLtTwoPowNumBits_checked as lean.ISize_toInt_lt_two_pow_numBits.checked.
