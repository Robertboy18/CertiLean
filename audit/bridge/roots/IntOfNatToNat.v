(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.CompCert.V318.Concrete.Offset.intOfNat_toNat_ofInt._proof_1_2:
   0 <= v, v < 2 ^ 64 and not (v.toNat < 2 ^ 64) is False, for v : Int.
   The import does not check Lean's proof, which computes with literals of
   5000 or more; the import writes them as chains of doublings.  This proof applies Lean's Int.ofNat_lt (an imported
   theorem of the closure) at v = Int.ofNat m and refutes 0 <= Int.negSucc m
   by the constructor of Int.NonNeg. *)
Definition IntOfNatToNat_checked :
  forall value : Int, LE_le_inst1 Int Int_instLEInt (OfNat_ofNat_inst1 Int 0 (instOfNat 0)) value -> LT_lt_inst1 Int Int_instLTInt value (HPow_hPow_inst7 Int Nat Int (instHPow_inst3 Int Nat (instPowNat_inst1 Int Int_instNatPow)) (OfNat_ofNat_inst1 Int 2 (instOfNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64))) -> Not (LT_lt_inst1 Nat instLTNat (Int_toNat value) (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat)) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) -> False.
Proof. intros value H1 H2 H3. destruct value as [m | m].
- apply H3. exact (Iff_mp _ _ (@Int_ofNat_lt m (RootNat.nPow (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2))
    (OfNat_ofNat_inst1 Nat 64 (instOfNatNat 64)))) H2).
- change (Int_NonNeg (Int_negSucc m)) in H1.
  exact (match H1 in Int_NonNeg z return match z with Int_ofNat _ => True | Int_negSucc _ => False end
         with Int_NonNeg_mk _ => True_intro end).
 Qed.
Register IntOfNatToNat_checked as lean.LeanCodegen_CompCert_V318_Concrete_Offset_intOfNat_toNat_ofInt__proof_1_2.checked.
