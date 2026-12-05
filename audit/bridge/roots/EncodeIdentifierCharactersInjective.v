(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's theorem
   LeanCodegen.EmitC.LP64ClightContext.encodeIdentifierCharacters_injective (LeanCodegen/ToClight/LP64.lean):
   encodeIdentifierCharacters is injective, for every two character lists.  check_sound's import
   stops at it on its 120 s line timeout.  Lean's proof retypes its hypothesis
   from `encodeIdentifierCharacters (c :: cs)` to `appendIdentifierCharacter (encodeIdentifierCharacters cs) c`
   and to `appendIdentifierBits (20 + 1) ..`; Rocq's conversion, which unfolds the right-hand constant first
   when both have the same level, can unfold appendIdentifierBits there, and the 21 bits of a variable code
   point leave a stuck `ite` per bit whose two branches it compares.  Here each such step is a lemma whose
   proof is Lean's lemma itself (exact_no_check: the kernel checks it at Qed) with the
   appendIdentifierBits form inferred and the encodeIdentifierCharacters form declared, so the kernel unfolds
   encodeIdentifierCharacters (the right-hand side) down to appendIdentifierCharacter and compares the
   arguments: [ne_cons] (appendIdentifierBits_succ_ne_one 20) and [app_inj] (appendIdentifierCharacter_injective).
   [inj] is the injectivity by structural recursion on the left list, the right list by cases.  The proof
   covers every two character lists: it is the Lean statement, with no hypothesis added. *)
Module EncIdInjE.
Local Abbreviation P := LeanCodegen_CompCert_V318_Clight_Positive.
Local Abbreviation LC := (List_inst1 Char).
Local Abbreviation enc := LeanCodegen_EmitC_LP64ClightContext_encodeIdentifierCharacters.

Abbreviation sym := (RootEq.sym P).

Lemma ne_cons (d : Char) (ds : LC) :
  @Ne P (enc (List_cons_inst1 Char d ds)) (enc (List_nil_inst1 Char)).
Proof.
  exact_no_check (LeanCodegen_EmitC_LP64ClightContext_appendIdentifierBits_succ_ne_one
    (OfNat_ofNat_inst1 Nat 20%Nat (instOfNatNat 20%Nat)) (Char_toNat d) (enc ds)).
Qed.

Lemma app_inj (c d : Char) (cs ds : LC) :
  @LeanImport.Lean.eq P (enc (List_cons_inst1 Char c cs)) (enc (List_cons_inst1 Char d ds)) ->
  @And (@LeanImport.Lean.eq Char c d) (@LeanImport.Lean.eq P (enc cs) (enc ds)).
Proof.
  exact_no_check (LeanCodegen_EmitC_LP64ClightContext_appendIdentifierCharacter_injective c d (enc cs) (enc ds)).
Qed.

Lemma inj : forall l r : LC, @LeanImport.Lean.eq P (enc l) (enc r) -> @LeanImport.Lean.eq LC l r.
Proof.
  fix IH 1. intros l r E.
  destruct l as [|c cs]; destruct r as [|d ds].
  - exact (@LeanImport.Lean.eq_refl LC (List_nil_inst1 Char)).
  - destruct (ne_cons d ds (sym _ _ E)).
  - destruct (ne_cons c cs E).
  - pose proof (app_inj c d cs ds E) as H. clear E. destruct H as [h1 h2].
    pose proof (IH cs ds h2) as h3. clear h2.
    destruct h1. destruct h3. exact (@LeanImport.Lean.eq_refl LC (List_cons_inst1 Char c cs)).
Qed.
End EncIdInjE.

Definition EncodeIdentifierCharactersInjective_checked :
  (@Function_Injective (@List_inst1 Char) LeanCodegen_CompCert_V318_Clight_Positive LeanCodegen_EmitC_LP64ClightContext_encodeIdentifierCharacters).
Proof. exact_no_check EncIdInjE.inj. Qed.
Register EncodeIdentifierCharactersInjective_checked as lean.LeanCodegen_EmitC_LP64ClightContext_encodeIdentifierCharacters_injective.checked.
