(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.Runtime.Header.Inline.UIntWidth.two_pow_32_eq (LeanCodegen/Runtime/Header/Inline/Width.lean):
   2 ^ 32 = 4294967296, the only fact about a 32-bit literal that the UIntWidth lemmas of the widths promoted to
   int use.  Lean proves it by rfl, which the import's unary arithmetic does not finish; this proof maps each side
   to nat with nat_of_Nat (RootNat.v, loaded in S000), the doublings of the literal to 2 * _, and closes the
   equation with lia, which computes in binary (the Int64Literals.v form). *)
Module TwoPow32EqM.
Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation L4294967296 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))).
Abbreviation of_eq := RootEq.of_nat.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 32%Nat)) with 32%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
Definition TwoPow32Eq_checked :
  @LeanImport.Lean.eq Nat (RootNat.nPow (N 2%Nat) (N 32%Nat)) (N L4294967296).
Proof.
  apply of_eq. rewrite RootNat.of_pow. lits. lia.
Qed.
End TwoPow32EqM.
Register TwoPow32EqM.TwoPow32Eq_checked as lean.LeanCodegen_Runtime_Header_Inline_UIntWidth_two_pow_32_eq.checked.
