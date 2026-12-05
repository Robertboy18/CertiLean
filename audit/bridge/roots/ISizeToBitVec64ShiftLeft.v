(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's ISize.toBitVec64_shiftLeft (Init/Data/SInt/IntToBitVec.lean:445, Lean 4.35):
   (a <<< b).toBitVec64 h = a.toBitVec64 h <<< ((b.toBitVec64 h).smod 64) for every a b : ISize and every
   h : System.Platform.numBits = 64.  A theorem of check_sound's closure whose import times out:
   its Lean proof
   (simp only [...]; generalize 64 = x at *; subst h; rfl) converts the literal 64 : BitVec 64, BitVec.ofNat 64 64,
   whose value is 64 % 2 ^ 64.  This proof states the shift at two variable widths n and m:
   cast_shl moves x <<< (y.smod n) along h : n = m by a match on h (destruct), where n is a variable, so neither
   [2 ^ 64] nor [64 % 2 ^ 64] is ever computed; then both sides are the same BitVec (toNat of a cast is toNat, proofs
   of Prop are SProp).  The theorem is cast_shl at n = System.Platform.numBits, m = 64: ISize's shift is, by
   definition (ISize.shiftLeft, BitVec.instHShiftLeft, BitVec.instNatCast), the shift of the toBitVecs by
   b.toBitVec.smod (BitVec.ofNat numBits numBits).  No rewrite with a closed equation; no premise is added. *)
Module ISizeToBitVec64ShiftLeftM.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
(* the shift by the smod width, moved along a width equation h : n = m *)
Lemma cast_shl (n m : Nat) (h : @LeanImport.Lean.eq Nat n m) (x y : @BitVec n) :
  @LeanImport.Lean.eq (@BitVec m)
    (@BitVec_cast n m h (@HShiftLeft_hShiftLeft_inst7 (@BitVec n) (@BitVec n) (@BitVec n)
      (@BitVec_instHShiftLeft n n) x (@BitVec_smod n y (@BitVec_ofNat n n))))
    (@HShiftLeft_hShiftLeft_inst7 (@BitVec m) (@BitVec m) (@BitVec m) (@BitVec_instHShiftLeft m m)
      (@BitVec_cast n m h x) (@BitVec_smod m (@BitVec_cast n m h y) (@BitVec_ofNat m m))).
Proof.
  destruct h. destruct x as [[vx px]]. destruct y as [[vy py]]. exact (LeanImport.Lean.eq_refl _).
Qed.
Definition ISizeToBitVec64ShiftLeft_checked :
  (forall (v_a : ISize), (forall (v_b : ISize), (forall (v_h : (@LeanImport.Lean.eq Nat System_Platform_numBits
    (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))), (@LeanImport.Lean.eq (@BitVec (@OfNat_ofNat_inst1 Nat
    64%Nat (@instOfNatNat 64%Nat))) (@ISize_toBitVec64 (@HShiftLeft_hShiftLeft_inst7 ISize ISize ISize
    (@instHShiftLeftOfShiftLeft_inst1 ISize instShiftLeftISize) v_a v_b) v_h) (@HShiftLeft_hShiftLeft_inst7 (@BitVec
    (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat
    64%Nat))) (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@BitVec_instHShiftLeft
    (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))
    (@ISize_toBitVec64 v_a v_h) (@BitVec_smod (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))
    (@ISize_toBitVec64 v_b v_h) (@OfNat_ofNat_inst1 (@BitVec (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))
    64%Nat (@BitVec_instOfNat (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)) 64%Nat)))))))).
Proof.
  intros a b h.
  exact (cast_shl System_Platform_numBits (N 64%Nat) h (ISize_toBitVec a) (ISize_toBitVec b)).
Qed.
End ISizeToBitVec64ShiftLeftM.
Register ISizeToBitVec64ShiftLeftM.ISizeToBitVec64ShiftLeft_checked as lean.ISize_toBitVec64_shiftLeft.checked.
