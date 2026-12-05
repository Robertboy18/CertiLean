(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.Tactic.Header.Division.int64_literals (LeanCodegen/Tactic/Header/SignedArithmetic.lean):
   2 ^ (64 - 1) - 1 = 9223372036854775807, 2 ^ (64 - 1) = 9223372036854775808 and 2 ^ 64 - 1 = 18446744073709551615,
   the only facts about 64-bit literals that Division.longMinimum_value, longMinusOne_value, minSigned_value and
   minusOne_value use.  Lean proves them by rfl, which the import's unary arithmetic does not finish; this proof maps
   each side to nat with nat_of_Nat (RootNat.v, loaded in S000), the doublings of the literals to 2 * _, and closes
   the equations with lia, which computes in binary. *)
Module Int64LiteralsM.
Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation nSub := (@HSub_hSub_inst7 Nat Nat Nat (@instHSub_inst1 Nat instSubNat)).
Local Abbreviation N n := (@OfNat_ofNat_inst1 Nat n (@instOfNatNat n)).
Local Abbreviation L9223372036854775807 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Local Abbreviation L9223372036854775808 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Local Abbreviation L18446744073709551615 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Lemma sub_0 a : @Logic.eq Nat (nSub a Nat_zero) a.
Proof. reflexivity. Qed.
Lemma sub_S a b : @Logic.eq Nat (nSub a (Nat_succ b)) (Nat_pred (nSub a b)).
Proof. reflexivity. Qed.
Lemma of_pred a : @Logic.eq nat (nat_of_Nat (Nat_pred a)) (Nat.pred (nat_of_Nat a)).
Proof. destruct a; reflexivity. Qed.
Lemma of_sub a b : @Logic.eq nat (nat_of_Nat (nSub a b)) (nat_of_Nat a - nat_of_Nat b)%nat.
Proof.
  induction b as [|b IH].
  - rewrite sub_0; cbn [nat_of_Nat]; lia.
  - rewrite sub_S, of_pred, IH; cbn [nat_of_Nat]; lia.
Qed.
Abbreviation of_eq := RootEq.of_nat.
Ltac lits :=
  try change (nat_of_Nat (N 2%Nat)) with 2%nat; try change (nat_of_Nat (N 1%Nat)) with 1%nat;
  try change (nat_of_Nat (N 64%Nat)) with 64%nat; try change (nat_of_Nat (nSub (N 64%Nat) (N 1%Nat))) with 63%nat;
  repeat first [ rewrite RootNat.ofnat_nat | rewrite RootNat.of_double | progress cbn [nat_of_Nat] ]; cbn [Nat.pow].
Definition Int64Literals_checked :
  LeanImport.Lean.And
    (@LeanImport.Lean.eq Nat (nSub (RootNat.nPow (N 2%Nat) (nSub (N 64%Nat) (N 1%Nat))) (N 1%Nat)) (N L9223372036854775807))
    (LeanImport.Lean.And
      (@LeanImport.Lean.eq Nat (RootNat.nPow (N 2%Nat) (nSub (N 64%Nat) (N 1%Nat))) (N L9223372036854775808))
      (@LeanImport.Lean.eq Nat (nSub (RootNat.nPow (N 2%Nat) (N 64%Nat)) (N 1%Nat)) (N L18446744073709551615))).
Proof.
  apply LeanImport.Lean.And_intro; [ | apply LeanImport.Lean.And_intro ]; apply of_eq.
  - rewrite of_sub, RootNat.of_pow. lits. lia.
  - rewrite RootNat.of_pow. lits. lia.
  - rewrite of_sub, RootNat.of_pow. lits. lia.
Qed.
End Int64LiteralsM.
Register Int64LiteralsM.Int64Literals_checked as lean.LeanCodegen_Tactic_Header_Division_int64_literals.checked.
