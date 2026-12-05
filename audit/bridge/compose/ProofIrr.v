(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * CompCert's [Axioms.proof_irr] and Stdlib's [Eqdep.Eq_rect_eq.eq_rect_eq] from [Classical_Prop.classic]

    CompCert 3.18 declares proof irrelevance as an Axiom, [Axioms.proof_irr :
    ClassicalFacts.proof_irrelevance] (lib/Axioms.v:49).  A definition that
    [transf_clight_program] reads uses it, so frontend/compiler-statement.txt
    lists it.  [proof_irr_of_classic] proves the same statement from
    [Classical_Prop.classic], which compose/trusted-assumptions.txt accepts
    (Stdlib Logic/Classical_Prop.v:99).

    CompCert's Cminorgen proof uses [dependent induction]
    (cfrontend/Cminorgenproof.v:15 imports Program.Equality), which rests on
    Stdlib's Axiom [Eqdep.Eq_rect_eq.eq_rect_eq] (Logic/Eqdep.v:28), so every
    theorem that applies CompCert's pass proofs lists it
    (frontend/compiler-statement.txt, class "CompCert proof axiom").
    [eq_rect_eq_of_classic] proves its statement, at every [U], from
    [Classical_Prop.classic], as Stdlib's ProofIrrelevanceFacts.v:26-32 does
    from proof irrelevance.

    compose/run.sh checks in fail mode that the Print Assumptions of each of
    the two theorems is [classic] alone.  So neither Axiom adds logical
    strength to the accepted axioms.  Both stay Axioms in their sources, which
    are not changed here.  The [Check]s below confirm that each pair of
    statements is the same. *)
From Stdlib Require Import ClassicalFacts Classical_Prop.
From Stdlib Require Eqdep.
From compcert.lib Require Axioms.

Theorem proof_irr_of_classic : ClassicalFacts.proof_irrelevance.
Proof. exact Classical_Prop.proof_irrelevance. Qed.

Check (Axioms.proof_irr : ClassicalFacts.proof_irrelevance).
Check (proof_irr_of_classic : ClassicalFacts.proof_irrelevance).

Theorem eq_rect_eq_of_classic :
  forall (U : Type) (p : U) (Q : U -> Type) (x : Q p) (h : p = p), x = eq_rect p Q x p h.
Proof.
  intros U p Q x h. rewrite (Classical_Prop.proof_irrelevance _ h (eq_refl p)). reflexivity.
Qed.

Check ((fun U => @Eqdep.Eq_rect_eq.eq_rect_eq U) : forall U : Type, EqdepFacts.Eq_rect_eq U).
Check ((fun U => @eq_rect_eq_of_classic U) : forall U : Type, EqdepFacts.Eq_rect_eq U).
