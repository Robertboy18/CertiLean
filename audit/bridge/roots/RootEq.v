(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The equality lemmas that the checked replacements (patch 0009) in this
   directory shared as local copies: transport and symmetry
   of the import's equality [LeanImport.Lean.eq] (Lean's Eq, in SProp), the
   two directions between it and Rocq's [Logic.eq], and the same on the
   import's Nat read through [nat_of_Nat] (Lean.v).  They name only Lean.v,
   so roots_pairs (lists.sh) loads this file first ("@first", split.py),
   before the first replacement of the export, and names it as a DEP of the
   "@alone" groups whose files use it.  A file keeps its local name as an
   [Abbreviation] of the lemma here (for example [Abbreviation tr :=
   RootEq.tr.]), so its proofs are unchanged.  The lemmas are universe
   polymorphic, so each use takes its own universe of [A], as the local
   copies did. *)
Module RootEq.
Polymorphic Lemma tr (A : Type) (P : A -> SProp) (x y : A) (e : @LeanImport.Lean.eq A x y) (h : P x) : P y.
Proof. exact (match e in LeanImport.Lean.eq _ z return P z with LeanImport.Lean.eq_refl _ => h end). Qed.
Polymorphic Lemma sym (A : Type) (x y : A) (e : @LeanImport.Lean.eq A x y) : @LeanImport.Lean.eq A y x.
Proof. exact (tr A (fun z => @LeanImport.Lean.eq A z x) x y e (LeanImport.Lean.eq_refl x)). Qed.
Polymorphic Lemma trans (A : Type) (x y z : A) (e1 : @LeanImport.Lean.eq A x y) (e2 : @LeanImport.Lean.eq A y z) :
  @LeanImport.Lean.eq A x z.
Proof. exact (tr A (fun u => @LeanImport.Lean.eq A x u) y z e2 e1). Qed.
Polymorphic Lemma to_eq (A : Type) (x y : A) : @LeanImport.Lean.eq A x y -> @Logic.eq A x y.
Proof.
  intros e. exact (match e in LeanImport.Lean.eq _ z return @Logic.eq A x z with LeanImport.Lean.eq_refl _ => Logic.eq_refl end).
Qed.
Polymorphic Lemma of_eq (A : Type) (x y : A) : @Logic.eq A x y -> @LeanImport.Lean.eq A x y.
Proof. intros e. destruct e. exact (LeanImport.Lean.eq_refl x). Qed.
Lemma nat_eq (x y : Nat) : @LeanImport.Lean.eq Nat x y -> @Logic.eq nat (nat_of_Nat x) (nat_of_Nat y).
Proof. intros e. exact (f_equal nat_of_Nat (to_eq Nat x y e)). Qed.
Lemma nat_inj (a b : Nat) : @Logic.eq nat (nat_of_Nat a) (nat_of_Nat b) -> @Logic.eq Nat a b.
Proof. intros h. apply (f_equal Nat_of_nat) in h. rewrite !Nat2natid in h. exact h. Qed.
Lemma of_nat (a b : Nat) : @Logic.eq nat (nat_of_Nat a) (nat_of_Nat b) -> @LeanImport.Lean.eq Nat a b.
Proof. intros h. exact (of_eq Nat a b (nat_inj a b h)). Qed.
End RootEq.
