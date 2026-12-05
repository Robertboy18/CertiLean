(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* A checked replacement (patches/0009) for the Lean core theorem
   Nat.Internal.Linear.ExprCnstr.denote_toNormPoly:

     c.toNormPoly.denote ctx = c.denote ctx.

   Lean's proof unfolds Poly.cancel, which is structural recursion on
   hugeFuel = 1000000: Rocq's kernel then evaluates the recursion on a unary
   numeral and the entry times out (more than 1200 s).  The proof below uses
   the same imported lemmas as Lean's (Poly.denote_eq_cancel_eq,
   Poly.denote_le_cancel_eq, Poly.denote_norm_go, Expr.denote_toPoly), but
   abstracts the cancelled pair as a variable [X], so that no conversion
   evaluates Poly.cancel.  The plugin accepts it in place of the exported
   theorem only if the exported type is convertible to its type; both are
   proofs of an SProp, so their bodies are convertible.  This file is loaded
   (Load) between two parts of an import (ImportValues.v, ImportStep.v): it
   needs the constants imported before the entry of denote_toNormPoly. *)

Local Abbreviation Ctx := Nat_Internal_Linear_Context.
Local Abbreviation PDenote := Nat_Internal_Linear_Poly_denote.
Local Abbreviation EDenote := Nat_Internal_Linear_Expr_denote.
Local Abbreviation ToNorm := Nat_Internal_Linear_Expr_toNormPoly.
Local Abbreviation Cancel := Nat_Internal_Linear_Poly_cancel.
Local Abbreviation PPoly := (Prod_inst3 Nat_Internal_Linear_Poly Nat_Internal_Linear_Poly).

Polymorphic Lemma leq_to_eq@{u} {A : Type@{u}} (a b : A) : Lean.eq@{u} a b -> a = b.
Proof. intros h. destruct h. reflexivity. Qed.
Polymorphic Lemma eq_to_leq@{u} {A : Type@{u}} (a b : A) : a = b -> Lean.eq@{u} a b.
Proof. intros h. destruct h. constructor. Qed.

(* Lean's [@Eq Prop], at the universe level the plugin gives it (a level
   Rocq's syntax cannot name), taken from the type of an imported lemma. *)
Definition eqP : SProp -> SProp -> SProp :=
  ltac:(let t := type of Nat_Internal_Linear_Poly_denote_eq_cancel_eq in
        lazymatch t with forall (_ : _) (_ : _) (_ : _), ?E _ _ => exact E end).

Lemma denote_toNormPoly_expr (ctx : Ctx) (e : Nat_Internal_Linear_Expr) :
  PDenote ctx (ToNorm e) = EDenote ctx e.
Proof.
  pose proof (leq_to_eq _ _ (Nat_Internal_Linear_Poly_denote_norm_go ctx
    (Nat_Internal_Linear_Expr_toPoly e) (List_nil_inst1 (Prod_inst3 Nat Nat_Internal_Linear_Var)))) as H1.
  pose proof (leq_to_eq _ _ (Nat_Internal_Linear_Expr_denote_toPoly ctx e)) as H2.
  change (PDenote ctx (Nat_Internal_Linear_Poly_norm_go (Nat_Internal_Linear_Expr_toPoly e)
    (List_nil_inst1 (Prod_inst3 Nat Nat_Internal_Linear_Var))) = EDenote ctx e).
  rewrite H1, <- H2. reflexivity.
Qed.

Lemma toNormPoly_key (ctx : Ctx) (X : PPoly) (b : Bool) (P Q : Nat_Internal_Linear_Poly) (L R : Nat)
  (Heq : Nat_Internal_Linear_Poly_denote_eq ctx X =
         Nat_Internal_Linear_Poly_denote_eq ctx (Prod_mk_inst3 _ _ P Q))
  (Hle : Nat_Internal_Linear_Poly_denote_le ctx X =
         Nat_Internal_Linear_Poly_denote_le ctx (Prod_mk_inst3 _ _ P Q))
  (Hl : PDenote ctx P = L) (Hr : PDenote ctx Q = R) :
  Nat_Internal_Linear_PolyCnstr_denote ctx
    (Nat_Internal_Linear_PolyCnstr_norm_match_1 (fun _ => Nat_Internal_Linear_PolyCnstr) X
       (fun lhs rhs => Nat_Internal_Linear_PolyCnstr_mk b lhs rhs)) =
  cond SProp b (Lean.eq L R) (LE_le_inst1 Nat instLENat L R).
Proof.
  destruct b.
  - change (Nat_Internal_Linear_Poly_denote_le ctx X = LE_le_inst1 Nat instLENat L R).
    rewrite Hle.
    change (LE_le_inst1 Nat instLENat (PDenote ctx P) (PDenote ctx Q) = LE_le_inst1 Nat instLENat L R).
    rewrite Hl, Hr. reflexivity.
  - change (Nat_Internal_Linear_Poly_denote_eq ctx X = Lean.eq L R).
    rewrite Heq. change (Lean.eq (PDenote ctx P) (PDenote ctx Q) = Lean.eq L R).
    rewrite Hl, Hr. reflexivity.
Qed.

Lemma denote_toNormPoly_checked (ctx : Ctx) (c : Nat_Internal_Linear_ExprCnstr) :
  eqP (Nat_Internal_Linear_PolyCnstr_denote ctx (Nat_Internal_Linear_ExprCnstr_toNormPoly c))
      (Nat_Internal_Linear_ExprCnstr_denote ctx c).
Proof.
  unfold eqP. apply eq_to_leq.
  pose (l := Nat_Internal_Linear_ExprCnstr_lhs c). pose (r := Nat_Internal_Linear_ExprCnstr_rhs c).
  exact (toNormPoly_key ctx (Cancel (ToNorm l) (ToNorm r)) (Nat_Internal_Linear_ExprCnstr_eq c)
    (ToNorm l) (ToNorm r) (EDenote ctx l) (EDenote ctx r)
    (leq_to_eq _ _ (Nat_Internal_Linear_Poly_denote_eq_cancel_eq ctx (ToNorm l) (ToNorm r)))
    (leq_to_eq _ _ (Nat_Internal_Linear_Poly_denote_le_cancel_eq ctx (ToNorm l) (ToNorm r)))
    (denote_toNormPoly_expr ctx l) (denote_toNormPoly_expr ctx r)).
Qed.
Register denote_toNormPoly_checked as lean.Nat_Internal_Linear_ExprCnstr_denote_toNormPoly.checked.
