(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt64.ofNat_mul (Init/Data/UInt/Lemmas.lean, Lean 4.35; the same statement and
   proof at Lean 4.36): UInt64.ofNat (a * b) = UInt64.ofNat a * UInt64.ofNat b for every a b : Nat, by Lean's
   Nat.mul_mod. A theorem of
   check_sound's closure whose Lean proof (by simp) states [2 ^ 64] as the literal
   18446744073709551616 and so converts it (as UInt64.ofNat_toNat, UInt64OfNatToNat.v). The proof
   below applies UInt64.toNat.inj; the toNat of a UInt64.ofNat, a UInt64 sum or product is, by definition, the Nat value
   [% 2 ^ 64] (UInt64.ofNat, BitVec.ofNat, Fin.Internal.ofNat, UInt64.add, UInt64.mul, BitVec.add, BitVec.mul); [2 ^ 64]
   stays a power and is never computed. *)
Definition UInt64OfNatMul_checked :
  (forall (v_a : Nat), (forall (v_b : Nat), (@LeanImport.Lean.eq UInt64 (@UInt64_ofNat (@HMul_hMul_inst7 Nat Nat Nat
      (@instHMul_inst1 Nat instMulNat) v_a v_b)) (@HMul_hMul_inst7 UInt64 UInt64 UInt64 (@instHMul_inst1 UInt64
      instMulUInt64) (@UInt64_ofNat v_a) (@UInt64_ofNat v_b))))).
Proof.
  intros a b.
  lazymatch goal with |- @LeanImport.Lean.eq _ ?x ?y =>
    assert (H : @LeanImport.Lean.eq Nat (UInt64_toNat x) (UInt64_toNat y)) end.
  {
  change (@LeanImport.Lean.eq Nat (RootNat.nMod (RootNat.nMul a b) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat
      2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))
    (RootNat.nMod (RootNat.nMul (RootNat.nMod a (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
        (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) (RootNat.nMod b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2
        (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))) (RootNat.nPow (OfNat_ofNat_inst1 Nat 2
        (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))))).
  exact (Nat_mul_mod a b (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64
      (instOfNatNat 64)))). }
  (* UInt64_toNat_inj is Lean's UInt64.toNat.inj, an implication, where the import declares it first, as in one
     import of the export; a later file of a split import declares UInt64.toNat_inj, an Iff, under that name. *)
  first [ exact (UInt64_toNat_inj _ _ H) | exact (Iff_mp _ _ (UInt64_toNat_inj _ _) H) ].
Qed.
Register UInt64OfNatMul_checked as lean.UInt64_ofNat_mul.checked.
