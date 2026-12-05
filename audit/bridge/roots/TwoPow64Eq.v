(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's
   LeanCodegen.Tactic.Header.UInt64.two_pow_64_eq (LeanCodegen/Tactic/Header/Word.lean): 2 ^ 64 = 18446744073709551616,
   the only fact about a 64-bit literal that the lemmas of UInt64 in Tactic/Header/Word.lean and Tactic/Header/Log2.lean
   use.  Lean proves it by rfl, which the import's unary arithmetic does not finish; this proof maps each side to nat
   with nat_of_Nat (RootNat.v, loaded in S000), the doublings of the literal to 2 * _, and closes the equation with lia,
   which computes in binary (the TwoPow32Eq.v and Int64Literals.v form). *)
Module TwoPow64EqM.
Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation L18446744073709551616 := ((D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Abbreviation of_eq := RootEq.of_nat.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 64%Nat)) with 64%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
Definition TwoPow64Eq_checked :
  @LeanImport.Lean.eq Nat (RootNat.nPow (N 2%Nat) (N 64%Nat)) (N L18446744073709551616).
Proof.
  apply of_eq. rewrite RootNat.of_pow. lits. lia.
Qed.
End TwoPow64EqM.
Register TwoPow64EqM.TwoPow64Eq_checked as lean.LeanCodegen_Tactic_Header_UInt64_two_pow_64_eq.checked.
