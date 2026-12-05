(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Lemmas for the checked replacements (patch 0009) of the three roots
   LeanCodegen.CompCert.V318.Concrete.Memory.aligned_eq_false_of_modulus_lt._proof_1_15,
   _1_16 and _1_17 (AlignedProof15.v to AlignedProof17.v), loaded once before the
   first of them (split.py "@first").  They read an Int remainder of two Nat casts
   as a Nat remainder and apply Lean's Nat.div_add_mod, an imported (and checked)
   theorem of the closure, so that the bounds reach lia (RootNat.v). *)
Module RootInt.
Local Abbreviation iMod := (HMod_hMod_inst7 Int Int Int (instHMod_inst1 Int Int_instMod)).
Local Abbreviation iCast := (Nat_cast_inst1 Int instNatCastInt).
Local Abbreviation nDiv := (HDiv_hDiv_inst7 Nat Nat Nat (instHDiv_inst1 Nat Nat_instDiv)).

Abbreviation lean_eq_nat := RootEq.nat_eq.

Lemma ofNat_eq (x y : Nat) :
  LeanImport.Lean.eq (Int_ofNat x) (Int_ofNat y) -> nat_of_Nat x = nat_of_Nat y.
Proof.
  intros e.
  exact (match e in LeanImport.Lean.eq _ z
           return nat_of_Nat x = nat_of_Nat (match z with Int_ofNat m => m | Int_negSucc _ => Nat_zero end)
         with LeanImport.Lean.eq_refl _ => Logic.eq_refl end).
Qed.

(* (a : Int) % (b : Int) = 0 gives a = b * q in nat *)
Lemma emod_zero (a b : Nat) :
  LeanImport.Lean.eq (iMod (iCast a) (iCast b)) (OfNat_ofNat_inst1 Int 0 (instOfNat 0)) ->
  nat_of_Nat a = Nat.mul (nat_of_Nat b) (nat_of_Nat (nDiv a b)).
Proof.
  intros H.
  assert (E1 : nat_of_Nat (RootNat.nMod a b) = 0%nat) by exact (ofNat_eq _ Nat_zero H).
  pose proof (lean_eq_nat _ _ (Nat_div_add_mod a b)) as E2.
  rewrite RootNat.of_add, RootNat.of_mul, E1, Nat.add_0_r in E2.
  symmetry. exact E2.
Qed.
End RootInt.
