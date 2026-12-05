(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt32.ofNat_mul (Init/Data/UInt/Lemmas.lean, Lean 4.35):
   UInt32.ofNat (a * b) = UInt32.ofNat a * UInt32.ofNat b for every a b : Nat, by Lean's Nat.mul_mod.  A
   theorem of check_sound's closure whose
   import times out at 30 s over CertBox.S002.  The proof is UInt64OfNatMul.v's at 32 bits: Lean's proof (by simp) states 2 ^ 32 as the
   literal UInt32.size and so converts it.  This proof applies UInt32.toNat.inj; the toNat of a
   UInt32.ofNat or a UInt32 product is, by definition, the Nat value % 2 ^ 32 (UInt32.ofNat, BitVec.ofNat,
   Fin.Internal.ofNat, UInt32.mul, BitVec.mul); 2 ^ 32 stays a power and is never computed.  No premise is added. *)
Module UInt32OfNatMulM.
Local Abbreviation P32 := (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 32
  (instOfNatNat 32))).
Definition UInt32OfNatMul_checked :
  (forall (v_a : Nat), (forall (v_b : Nat), (@LeanImport.Lean.eq UInt32 (@UInt32_ofNat (@HMul_hMul_inst7 Nat Nat Nat
      (@instHMul_inst1 Nat instMulNat) v_a v_b)) (@HMul_hMul_inst7 UInt32 UInt32 UInt32 (@instHMul_inst1 UInt32
      instMulUInt32) (@UInt32_ofNat v_a) (@UInt32_ofNat v_b))))).
Proof.
  intros a b.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (UInt32_toNat x) (UInt32_toNat y)) end.
  { change (@LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nMul a b) P32)
      (RootNat.nMod (RootNat.nMul (RootNat.nMod a P32) (RootNat.nMod b P32)) P32)).
    exact (Nat_mul_mod a b P32). }
  (* UInt32_toNat_inj is Lean's UInt32.toNat.inj, an implication, where the import declares it first; a later file
     of a split import declares UInt32.toNat_inj, an Iff, under that name *)
  first [ exact (UInt32_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt32_toNat_inj _ _) H) ].
Qed.
End UInt32OfNatMulM.
Register UInt32OfNatMulM.UInt32OfNatMul_checked as lean.UInt32_ofNat_mul.checked.
