(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.Tactic.Header.UInt8.two_pow_8_eq (LeanCodegen/Tactic/Header/Word.lean):
   2 ^ 8 = 256, the only fact about the 8-bit literal that UIntType.toNat_add_one (Tactic/Header/Log2.lean) uses.
   Lean proves it by rfl, which the import's unary arithmetic does not finish quickly; this proof maps each side to
   nat with nat_of_Nat (RootNat.v, loaded in S000), the doublings of the literal to 2 * _, and closes the equation
   with lia, which computes in binary (the TwoPow32Eq.v form). *)
Module TwoPow8EqM.
Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation L256 := (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))).
Abbreviation of_eq := RootEq.of_nat.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 8%Nat)) with 8%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
Definition TwoPow8Eq_checked :
  @LeanImport.Lean.eq Nat (RootNat.nPow (N 2%Nat) (N 8%Nat)) (N L256).
Proof.
  apply of_eq. rewrite RootNat.of_pow. lits. lia.
Qed.
End TwoPow8EqM.
Register TwoPow8EqM.TwoPow8Eq_checked as lean.LeanCodegen_Tactic_Header_UInt8_two_pow_8_eq.checked.
