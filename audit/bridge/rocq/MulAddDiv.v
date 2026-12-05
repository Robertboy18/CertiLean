(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* A checked replacement for Lean's [Nat.mul_add_div._f] (patch 0009), loaded
   by ImportStep.v and ImportValues.v before that entry of the export.

   [Nat.mul_add_div] states [(m * x + y) / m = x + y / m] for [m > 0].  Lean
   proves it by structural recursion on x (the functional [_f], given to
   [Nat.brecOn]); the step case ends with [simp +arith], whose certificate
   [Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid ... (eagerReduce
   (Eq.refl true))] makes the kernel evaluate [Poly.cancel] on
   [hugeFuel = 1000000].  With unary numerals Rocq's kernel does not finish
   it (more than 1200 s).

   [mul_add_div_f_checked] has the same type.  Its proof is Rocq induction on
   x, with the same imported lemmas as Lean's proof ([Nat.mul_succ],
   [Nat.add_assoc], [Nat.add_div_right] in place of [Nat.div_eq_ite]) and
   [Nat.add_assoc]/[Nat.add_right_comm] in place of the certificate.  It
   ignores the [Nat.below] argument.  The type is an SProp, so the plugin
   checks only that the types are convertible. *)

Local Abbreviation addN a b := (HAdd_hAdd_inst7 Nat Nat Nat (instHAdd_inst1 Nat instAddNat) a b).
Local Abbreviation mulN a b := (HMul_hMul_inst7 Nat Nat Nat (instHMul_inst1 Nat instMulNat) a b).
Local Abbreviation divN a b := (HDiv_hDiv_inst7 Nat Nat Nat (instHDiv_inst1 Nat Nat_instDiv) a b).
Local Abbreviation zeroN := (OfNat_ofNat_inst1 Nat 0 (instOfNatNat 0)).
Local Abbreviation oneN := (OfNat_ofNat_inst1 Nat 1 (instOfNatNat 1)).

(* Lean's [@Eq Nat], with the universe instance of the import. *)
Definition eqN : Nat -> Nat -> SProp :=
  ltac:(let t := type of Nat_add_comm in
        lazymatch t with forall (_ : _) (_ : _), ?E _ _ => exact E end).

Lemma leqN (a b : Nat) : eqN a b -> a = b.
Proof. intros h; destruct h; reflexivity. Qed.

Lemma eqN_of (a b : Nat) : a = b -> eqN a b.
Proof. intros h; destruct h; constructor. Qed.

Lemma mul_add_div_eq (m : Nat) (hm : LT_lt_inst1 Nat instLTNat zeroN m) (x : Nat) :
  forall y : Nat, divN (addN (mulN m x) y) m = addN x (divN y m).
Proof.
  induction x as [|x IH]; intro y.
  - change (divN (addN (mulN m zeroN) y) m = addN zeroN (divN y m)).
    rewrite (leqN _ _ (Nat_mul_zero m)), (leqN _ _ (Nat_zero_add y)),
      (leqN _ _ (Nat_zero_add (divN y m))).
    reflexivity.
  - rewrite (leqN _ _ (Nat_mul_succ m x)), (leqN _ _ (Nat_add_assoc (mulN m x) m y)),
      (IH (addN m y)), (leqN _ _ (Nat_add_comm m y)), (leqN _ _ (Nat_add_div_right y m hm)).
    change (addN x (addN (divN y m) oneN) = addN (addN x oneN) (divN y m)).
    rewrite <- (leqN _ _ (Nat_add_assoc x (divN y m) oneN)),
      (leqN _ _ (Nat_add_right_comm x (divN y m) oneN)).
    reflexivity.
Qed.

Definition mul_add_div_f_checked :
  forall (m : Nat) (m_pos : GT_gt_inst1 Nat instLTNat m zeroN) (x : Nat)
    (f : Nat_below_inst1 (fun x => forall y : Nat, eqN (divN (addN (mulN m x) y) m) (addN x (divN y m))) x)
    (y : Nat), eqN (divN (addN (mulN m x) y) m) (addN x (divN y m)) :=
  fun m m_pos x _ y => eqN_of _ _ (mul_add_div_eq m m_pos x y).
Register mul_add_div_f_checked as lean.Nat_mul_add_div__f.checked.
