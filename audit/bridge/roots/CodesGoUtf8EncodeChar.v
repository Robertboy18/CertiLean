(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacements (patch 0009) of the fourteen omega lemmas of
   LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar (LeanCodegen/EmitC/Utf8.lean), loaded
   once (split.py "@alone", after RootNat.v) before the first of them.  check_sound's import
   stops at the first, codes.go_utf8EncodeChar._proof_1_1 (the [bound] step,
   [character.val.toNat < 0x110000] from [Char.valid]), on a Rocq stack overflow after 144 s: each of the
   fourteen is an omega certificate, checked by reflection ([Lean.Omega.Constraint.not_sat'_of_isImpossible]
   on [decide]) over Int coefficients such as 55296, 1114112 and 262144, which the import writes as unary
   numerals and chains of doublings.  The other thirteen are the byte bounds and the
   decoding equations of the four branches of String.utf8EncodeChar, with [/] and [%] by 64, 4096, 262144,
   [2 ^ 8] and smaller literals.

   These proofs map every hypothesis to Rocq's [nat] with [nat_of_Nat] (RootNat.v), [/] and [%] with
   [of_div] and [of_mod] (from Lean's Nat.div_add_mod, Nat.mod_lt, Nat.div_zero and Nat.mod_zero, by
   Nat.div_unique and Nat.mod_unique), replace each [a / b] and [a mod b] by a variable with
   [a = b * (a / b) + a mod b] and [a mod b < b] (innermost first), and close [False] with lia, which
   computes in binary; no literal is unfolded and no omega certificate is checked.  Every constant they
   name is in Bridge.ImportStep (the certify step), so the file loads before any of the fourteen. *)
From Stdlib Require Import Arith NArith Lia.
Module CodesGoM.
Import RootNat.
Abbreviation nDiv := (HDiv_hDiv_inst7 Nat Nat Nat (instHDiv_inst1 Nat Nat_instDiv)).
Abbreviation to_eq := RootEq.to_eq.
Lemma of_divmod (a b : Nat) :
  Logic.eq (nat_of_Nat (nDiv a b)) (Nat.div (nat_of_Nat a) (nat_of_Nat b)) /\
  Logic.eq (nat_of_Nat (nMod a b)) (Nat.modulo (nat_of_Nat a) (nat_of_Nat b)).
Proof.
  destruct b as [|b].
  - assert (e1 : Logic.eq (nDiv a Nat_zero) Nat_zero) by exact (to_eq _ _ _ (Nat_div_zero a)).
    assert (e2 : Logic.eq (nMod a Nat_zero) a) by exact (to_eq _ _ _ (Nat_mod_zero a)).
    rewrite e1, e2. cbn [nat_of_Nat].
    split; first [ reflexivity | destruct (nat_of_Nat a); reflexivity ].
  - pose proof (Logic.f_equal nat_of_Nat (to_eq _ _ _ (Nat_div_add_mod a (Nat_succ b)))) as E.
    rewrite of_add, of_mul in E.
    pose proof (of_le (Nat_succ (nMod a (Nat_succ b))) (Nat_succ b)
      (Nat_mod_lt a (Nat_succ b) (to_le (Nat_succ Nat_zero) (Nat_succ b) ltac:(cbn [nat_of_Nat]; lia)))) as L.
    cbn [nat_of_Nat] in E, L |- *.
    split.
    + apply (Nat.div_unique _ _ _ (nat_of_Nat (nMod a (Nat_succ b)))); [ lia | symmetry; exact E ].
    + apply (Nat.mod_unique _ _ (nat_of_Nat (nDiv a (Nat_succ b)))); [ lia | symmetry; exact E ].
Qed.
Lemma of_div (a b : Nat) : Logic.eq (nat_of_Nat (nDiv a b)) (Nat.div (nat_of_Nat a) (nat_of_Nat b)).
Proof. exact (proj1 (of_divmod a b)). Qed.
Lemma of_mod (a b : Nat) : Logic.eq (nat_of_Nat (nMod a b)) (Nat.modulo (nat_of_Nat a) (nat_of_Nat b)).
Proof. exact (proj2 (of_divmod a b)). Qed.
Lemma of_eqn (a b : Nat) : @LeanImport.Lean.eq Nat a b -> Logic.eq (nat_of_Nat a) (nat_of_Nat b).
Proof. intros e; destruct e; reflexivity. Qed.
Lemma of_neq (a b : Nat) : Not (@LeanImport.Lean.eq Nat a b) -> (nat_of_Nat a <> nat_of_Nat b)%nat.
Proof.
  intros H h. assert (e : Logic.eq a b) by (rewrite <- (Nat2natid a), <- (Nat2natid b), h; reflexivity).
  subst b. exact (match H (@LeanImport.Lean.eq_refl Nat a) return Logic.False with end).
Qed.
(* the Lean connectives of the hypotheses, while the goal is still Lean's [False] (an SProp) *)
Ltac split_hyps :=
  repeat match goal with
  | H : Or _ _ |- _ => destruct H as [H|H]
  | H : And _ _ |- _ => let H' := fresh H in destruct H as [H H']
  end.
(* each Lean [<], [<=], [=] and their negations as a nat fact *)
Ltac nat_hyps :=
  repeat match goal with
  | H : LT_lt_inst1 Nat instLTNat _ _ |- _ => apply of_le in H
  | H : LE_le_inst1 Nat instLENat _ _ |- _ => apply of_le in H
  | H : Not (LT_lt_inst1 Nat instLTNat _ _) |- _ => apply of_nlt in H
  | H : Not (LE_le_inst1 Nat instLENat _ _) |- _ => apply of_nle in H
  | H : @LeanImport.Lean.eq Nat _ _ |- _ => apply of_eqn in H
  | H : Not (@LeanImport.Lean.eq Nat _ _) |- _ => apply of_neq in H
  end.
Ltac norm_all :=
  repeat first [ rewrite ofnat_nat in * | rewrite of_add in * | rewrite of_mul in *
               | rewrite of_pow in * | rewrite of_double in * | rewrite of_div in * | rewrite of_mod in *
               | progress cbn [nat_of_Nat] in * ];
  cbn [Nat.pow] in *.
(* [a / b] and [a mod b] for an [a] without [/] or [%] (and [b <> 0]): a variable each, with
   [a = b * (a / b) + a mod b] and [a mod b < b] *)
Ltac dm1 a b :=
  lazymatch a with
  | context [Nat.div _ _] => fail
  | context [Nat.modulo _ _] => fail
  | _ => idtac
  end;
  let hb := fresh "hb" in assert (hb : (b <> 0)%nat) by lia;
  let E := fresh "E" in pose proof (Nat.div_mod_eq a b) as E;
  let R := fresh "R" in pose proof (Nat.mod_upper_bound a b hb) as R;
  clear hb;
  let q := fresh "q" in set (q := Nat.div a b) in *; clearbody q;
  let r := fresh "r" in set (r := Nat.modulo a b) in *; clearbody r.
Ltac dm :=
  repeat match goal with
  | H : context [Nat.div ?a ?b] |- _ => dm1 a b
  | H : context [Nat.modulo ?a ?b] |- _ => dm1 a b
  end.
(* [cut] per goal: [split_hyps] makes two goals of each [Or] *)
Ltac go := intros; split_hyps; nat_hyps; (cut Logic.False; [ intros [] | norm_all; dm; lia ]).
End CodesGoM.

Definition CodesGoUtf8EncodeChar1_checked :
  (forall (v_character : Char), (forall (v_valid : (@Or (@LT_lt_inst1 Nat instLTNat (@Char_toNat v_character) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@And (@LT_lt_inst1 Nat instLTNat (@OfNat_ofNat_inst1 Nat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))))))) (@instOfNatNat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))))))))) (@Char_toNat v_character)) (@LT_lt_inst1 Nat instLTNat (@Char_toNat v_character) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))))), (forall (v_toNat_eq : (@LeanImport.Lean.eq Nat (@Char_toNat v_character) (@UInt32_toNat (@Char_val v_character)))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg88 : (@Not (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))))))))))), False)))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar1_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_1.checked.

Definition CodesGoUtf8EncodeChar7_checked :
  (forall (v_character : Char), (forall (v_bound : (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg101 : (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 127%Nat (@instOfNatNat 127%Nat)))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg118 : (@Not (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@UInt32_toNat (@Char_val v_character)) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))))), False)))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar7_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_7.checked.

Definition CodesGoUtf8EncodeChar8_checked :
  (forall (v_character : Char), (forall (v_bound : (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg101 : (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 127%Nat (@instOfNatNat 127%Nat)))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg146 : (@Not (@LeanImport.Lean.eq Nat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@UInt32_toNat (@Char_val v_character)) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@UInt32_toNat (@Char_val v_character))))), False)))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar8_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_8.checked.

Definition CodesGoUtf8EncodeChar9_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@OfNat_ofNat_inst1 Nat 192%Nat (@instOfNatNat 192%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar9_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_9.checked.

Definition CodesGoUtf8EncodeChar10_checked :
  (forall (v_character : Char), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg175 : (@Not (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@OfNat_ofNat_inst1 Nat 192%Nat (@instOfNatNat 192%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat))))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar10_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_10.checked.

Definition CodesGoUtf8EncodeChar11_checked :
  (forall (v_character : Char), (forall (v_bound : (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg101 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 127%Nat (@instOfNatNat 127%Nat))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg151 : (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 2047%Nat (@instOfNatNat 2047%Nat)))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg203 : (@Not (@LeanImport.Lean.eq Nat (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@OfNat_ofNat_inst1 Nat 192%Nat (@instOfNatNat 192%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 32%Nat (@instOfNatNat 32%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@UInt32_toNat (@Char_val v_character))))), False))))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar11_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_11.checked.

Definition CodesGoUtf8EncodeChar12_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 4096%Nat (@instOfNatNat 4096%Nat))) (@OfNat_ofNat_inst1 Nat 16%Nat (@instOfNatNat 16%Nat))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar12_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_12.checked.

Definition CodesGoUtf8EncodeChar13_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 4096%Nat (@instOfNatNat 4096%Nat))) (@OfNat_ofNat_inst1 Nat 16%Nat (@instOfNatNat 16%Nat))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar13_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_13.checked.

Definition CodesGoUtf8EncodeChar14_checked :
  (forall (v_character : Char), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg239 : (@Not (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 4096%Nat (@instOfNatNat 4096%Nat))) (@OfNat_ofNat_inst1 Nat 16%Nat (@instOfNatNat 16%Nat))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat))))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar14_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_14.checked.

Definition CodesGoUtf8EncodeChar15_checked :
  (forall (v_character : Char), (forall (v_bound : (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg101 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 127%Nat (@instOfNatNat 127%Nat))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg151 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 2047%Nat (@instOfNatNat 2047%Nat))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg208 : (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))))))))))))))) (@instOfNatNat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))))))))))))))))))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg267 : (@Not (@LeanImport.Lean.eq Nat (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 4096%Nat (@instOfNatNat 4096%Nat))) (@OfNat_ofNat_inst1 Nat 16%Nat (@instOfNatNat 16%Nat))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 16%Nat (@instOfNatNat 16%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@UInt32_toNat (@Char_val v_character))))), False)))))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar15_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_15.checked.

Definition CodesGoUtf8EncodeChar16_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar16_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_16.checked.

Definition CodesGoUtf8EncodeChar17_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 224%Nat (@instOfNatNat 224%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar17_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_17.checked.

Definition CodesGoUtf8EncodeChar18_checked :
  (forall (v_character : Char), (forall (v_a____at____internal__hyg0 : (@LT_lt_inst1 Nat instLTNat (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat)))), False)).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar18_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_18.checked.

Definition CodesGoUtf8EncodeChar19_checked :
  (forall (v_character : Char), (forall (v_bound : (@LT_lt_inst1 Nat instLTNat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg101 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 127%Nat (@instOfNatNat 127%Nat))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg151 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 2047%Nat (@instOfNatNat 2047%Nat))))), (forall (v_h____at___LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg208 : (@Not (@LE_le_inst1 Nat instLENat (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))))))))))))))) (@instOfNatNat (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))))))))))))))))), (forall (v_a____at____internal0_LeanCodegen_EmitC_Utf8514993778__hygCtx__hyg325 : (@Not (@LeanImport.Lean.eq Nat (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMul_hMul_inst7 Nat Nat Nat (@instHMul_inst1 Nat instMulNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))) (@instOfNatNat (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero))))))))))))))))))))))) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat))) (@OfNat_ofNat_inst1 Nat 240%Nat (@instOfNatNat 240%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 4096%Nat (@instOfNatNat 4096%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HDiv_hDiv_inst7 Nat Nat Nat (@instHDiv_inst1 Nat Nat_instDiv) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@HAdd_hAdd_inst7 Nat Nat Nat (@instHAdd_inst1 Nat instAddNat) (@HMod_hMod_inst7 Nat Nat Nat (@instHMod_inst1 Nat Nat_instMod) (@UInt32_toNat (@Char_val v_character)) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat))) (@OfNat_ofNat_inst1 Nat 128%Nat (@instOfNatNat 128%Nat))) (@HPow_hPow_inst7 Nat Nat Nat (@instHPow_inst3 Nat Nat (@instPowNat_inst1 Nat instNatPowNat)) (@OfNat_ofNat_inst1 Nat 2%Nat (@instOfNatNat 2%Nat)) (@OfNat_ofNat_inst1 Nat 8%Nat (@instOfNatNat 8%Nat)))) (@OfNat_ofNat_inst1 Nat 64%Nat (@instOfNatNat 64%Nat)))) (@UInt32_toNat (@Char_val v_character))))), False)))))).
Proof. CodesGoM.go. Qed.
Register CodesGoUtf8EncodeChar19_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar__proof_1_19.checked.

(* The theorem LeanCodegen.EmitC.Utf8.codes.go_utf8EncodeChar itself, in the "@alone"
   group of the fourteen above. With the fourteen replaced, check_sound's import stops at
   the theorem on its 120 s line timeout; Lean's proof unfolds String.utf8EncodeChar
   and codes.go with simp and rewrites by ite_eq_left and ite_eq_right at the conditions on 0x7f, 0x7ff
   and 0xffff and the byte bounds 0x80, 0xe0 and 0xf0. CodesGoUtf8EncodeChar_checked has the theorem's
   statement as l2r.py prints it and a Rocq proof of it in Prop ([of_eq]): [main], for every Lean Nat [v]
   below 0x110000 ([valid_lt], from Char.valid) and every byte list, by the four branches of
   String.utf8EncodeChar. Each [ite] is rewritten by [ite_pos] or [ite_neg], its condition proved in nat;
   [app1] .. [app4] (List.append), [go_cons0] .. [go_cons3] (codes.go on a cons, [go_cons0] is
   codes.go.eq_2) and [toNat_ofNat] (UInt8.toNat (UInt8.ofNat n) = n % 2 ^ 8) hold by reflexivity on
   variables; the decoded code point is [v] in nat by lia, after each [/] and [%] by a literal is
   replaced by a variable ([dm_all], the [dm] of CodesGoM on the goal as well). The proof covers every
   character and every byte list: it is the Lean statement, with no hypothesis added. *)
Module CodesGoE.
Import RootNat CodesGoM.
Local Abbreviation D := LeanImport.Lean.double.
Local Abbreviation L65535 := (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D (Nat_succ (D Nat_zero)))))))))))))))))))))))))))))))).
Local Abbreviation L262144 := (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (D (Nat_succ (D Nat_zero)))))))))))))))))))).
Abbreviation LU := (List_inst1 UInt8).
Abbreviation LN := (List_inst1 Nat).
Abbreviation lapp :=
  (HAppend_hAppend_inst7 LU LU LU (instHAppendOfAppend_inst1 LU (List_instAppend_inst1 UInt8))).
Abbreviation cgo := LeanCodegen_EmitC_Utf8_codes_go.

Abbreviation of_eq := (RootEq.of_eq LN).
Abbreviation nat_inj := RootEq.nat_inj.
Lemma cons_eq (x y : Nat) (l : LN) : Logic.eq x y -> Logic.eq (List_cons_inst1 Nat x l) (List_cons_inst1 Nat y l).
Proof. intros e; rewrite e; reflexivity. Qed.
Lemma ite_pos (A : Type) (c : SProp) (d : Decidable c) (t e : A) : c -> ite A c d t e = t.
Proof.
  intros h. destruct d as [b r]. destruct b; cbn in r;
    first [ reflexivity | exfalso; exact (match r h return Logic.False with end) ].
Qed.
Lemma ite_neg (A : Type) (c : SProp) (d : Decidable c) (t e : A) : Not c -> ite A c d t e = e.
Proof.
  intros h. destruct d as [b r]. destruct b; cbn in r;
    first [ reflexivity | exfalso; exact (match h r return Logic.False with end) ].
Qed.
Lemma of_lt a b : LT_lt_inst1 Nat instLTNat a b -> (Datatypes.S (nat_of_Nat a) <= nat_of_Nat b)%nat.
Proof. exact (of_le (Nat_succ a) b). Qed.
Lemma to_lt a b : (Datatypes.S (nat_of_Nat a) <= nat_of_Nat b)%nat -> LT_lt_inst1 Nat instLTNat a b.
Proof. exact (to_le (Nat_succ a) b). Qed.
Lemma to_leN a b : (nat_of_Nat a <= nat_of_Nat b)%nat -> LE_le_inst1 Nat instLENat a b.
Proof. exact (to_le a b). Qed.

Lemma app1 x r : lapp (List_cons_inst1 UInt8 x (List_nil_inst1 UInt8)) r = List_cons_inst1 UInt8 x r.
Proof. reflexivity. Qed.
Lemma app2 x y r : lapp (List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y (List_nil_inst1 UInt8))) r = List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y r).
Proof. reflexivity. Qed.
Lemma app3 x y z r :
  lapp (List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y (List_cons_inst1 UInt8 z (List_nil_inst1 UInt8)))) r = List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y (List_cons_inst1 UInt8 z r)).
Proof. reflexivity. Qed.
Lemma app4 x y z w r :
  lapp (List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y (List_cons_inst1 UInt8 z (List_cons_inst1 UInt8 w (List_nil_inst1 UInt8))))) r =
    List_cons_inst1 UInt8 x (List_cons_inst1 UInt8 y (List_cons_inst1 UInt8 z (List_cons_inst1 UInt8 w r))).
Proof. reflexivity. Qed.
Lemma toNat_ofNat n : UInt8_toNat (UInt8_ofNat n) = nMod n (nPow (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))).
Proof. reflexivity. Qed.
Lemma go_cons0 x b r : cgo (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) x (List_cons_inst1 UInt8 b r) =
  (ite (List_inst1 Nat) (LT_lt_inst1 Nat instLTNat (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat))) (Nat_decLt (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat))) (List_cons_inst1 Nat (UInt8_toNat b) (LeanCodegen_EmitC_Utf8_codes_go (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) r)) (ite (List_inst1 Nat) (LT_lt_inst1 Nat instLTNat (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 224%Nat (instOfNatNat 224%Nat))) (Nat_decLt (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 224%Nat (instOfNatNat 224%Nat))) (LeanCodegen_EmitC_Utf8_codes_go (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) r) (ite (List_inst1 Nat) (LT_lt_inst1 Nat instLTNat (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 240%Nat (instOfNatNat 240%Nat))) (Nat_decLt (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 240%Nat (instOfNatNat 240%Nat))) (LeanCodegen_EmitC_Utf8_codes_go (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))) r) (LeanCodegen_EmitC_Utf8_codes_go (OfNat_ofNat_inst1 Nat 3%Nat (instOfNatNat 3%Nat)) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))) r)))).
Proof. reflexivity. Qed.
Lemma go_cons1 x b r : cgo (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) x (List_cons_inst1 UInt8 b r) = List_cons_inst1 Nat (nAdd (nMul x (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))) (cgo (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) r).
Proof. reflexivity. Qed.
Lemma go_cons2 x b r : cgo (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) x (List_cons_inst1 UInt8 b r) = cgo (OfNat_ofNat_inst1 Nat 1%Nat (instOfNatNat 1%Nat)) (nAdd (nMul x (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))) r.
Proof. reflexivity. Qed.
Lemma go_cons3 x b r : cgo (OfNat_ofNat_inst1 Nat 3%Nat (instOfNatNat 3%Nat)) x (List_cons_inst1 UInt8 b r) = cgo (OfNat_ofNat_inst1 Nat 2%Nat (instOfNatNat 2%Nat)) (nAdd (nMul x (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (nMod (UInt8_toNat b) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat)))) r.
Proof. reflexivity. Qed.

Lemma valid_lt (c : Char) : LT_lt_inst1 Nat instLTNat (UInt32_toNat (Char_val c)) (OfNat_ofNat_inst1 Nat L1114112 (instOfNatNat L1114112)).
Proof.
  pose proof (Char_valid c) as V. unfold UInt32_isValidChar, Nat_isValidChar in V.
  destruct V as [V|[V1 V2]]; apply to_lt; nat_hyps; norm_all; lia.
Qed.

(* [dm] of CodesGoM, on the hypotheses and the goal *)
Ltac dm_all :=
  repeat match goal with
  | H : context [Nat.div ?a ?b] |- _ => dm1 a b
  | H : context [Nat.modulo ?a ?b] |- _ => dm1 a b
  | |- context [Nat.div ?a ?b] => dm1 a b
  | |- context [Nat.modulo ?a ?b] => dm1 a b
  end.
(* a condition of an [ite], its negation, and the decoded code point *)
Ltac pos :=
  lazymatch goal with
  | |- LT_lt_inst1 Nat instLTNat _ _ => apply to_lt
  | |- LE_le_inst1 Nat instLENat _ _ => apply to_leN
  end; norm_all; dm_all; lia.
Ltac neg := intro; go.
Ltac fin := apply cons_eq; apply nat_inj; norm_all; dm_all; lia.

Lemma main (v : Nat) (rest : LU) : LT_lt_inst1 Nat instLTNat v (OfNat_ofNat_inst1 Nat L1114112 (instOfNatNat L1114112)) ->
  cgo (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (lapp
    (ite (List_inst1 UInt8) (LE_le_inst1 Nat instLENat v (OfNat_ofNat_inst1 Nat 127%Nat (instOfNatNat 127%Nat))) (Nat_decLe v (OfNat_ofNat_inst1 Nat 127%Nat (instOfNatNat 127%Nat))) (List_cons_inst1 UInt8 (UInt8_ofNat v) (List_nil_inst1 UInt8)) (ite (List_inst1 UInt8) (LE_le_inst1 Nat instLENat v (OfNat_ofNat_inst1 Nat 2047%Nat (instOfNatNat 2047%Nat))) (Nat_decLe v (OfNat_ofNat_inst1 Nat 2047%Nat (instOfNatNat 2047%Nat))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 32%Nat (instOfNatNat 32%Nat))) (OfNat_ofNat_inst1 Nat 192%Nat (instOfNatNat 192%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_nil_inst1 UInt8))) (ite (List_inst1 UInt8) (LE_le_inst1 Nat instLENat v (OfNat_ofNat_inst1 Nat L65535 (instOfNatNat L65535))) (Nat_decLe v (OfNat_ofNat_inst1 Nat L65535 (instOfNatNat L65535))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat 4096%Nat (instOfNatNat 4096%Nat))) (OfNat_ofNat_inst1 Nat 16%Nat (instOfNatNat 16%Nat))) (OfNat_ofNat_inst1 Nat 224%Nat (instOfNatNat 224%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_nil_inst1 UInt8)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat L262144 (instOfNatNat L262144))) (OfNat_ofNat_inst1 Nat 8%Nat (instOfNatNat 8%Nat))) (OfNat_ofNat_inst1 Nat 240%Nat (instOfNatNat 240%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat 4096%Nat (instOfNatNat 4096%Nat))) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod (nDiv v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_cons_inst1 UInt8 (UInt8_ofNat (nAdd (nMod v (OfNat_ofNat_inst1 Nat 64%Nat (instOfNatNat 64%Nat))) (OfNat_ofNat_inst1 Nat 128%Nat (instOfNatNat 128%Nat)))) (List_nil_inst1 UInt8))))))))
    rest) = List_cons_inst1 Nat v (cgo (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) (OfNat_ofNat_inst1 Nat 0%Nat (instOfNatNat 0%Nat)) rest).
Proof.
  intros B. apply of_lt in B.
  destruct (Nat.le_gt_cases (nat_of_Nat v) (nat_of_Nat (OfNat_ofNat_inst1 Nat 127%Nat (instOfNatNat 127%Nat)))) as [H1|H1].
  { rewrite (ite_pos LU) by pos. rewrite app1, go_cons0, !toNat_ofNat.
    rewrite (ite_pos LN) by pos. fin. }
  rewrite (ite_neg LU) by neg.
  destruct (Nat.le_gt_cases (nat_of_Nat v) (nat_of_Nat (OfNat_ofNat_inst1 Nat 2047%Nat (instOfNatNat 2047%Nat)))) as [H2|H2].
  { rewrite (ite_pos LU) by pos. rewrite app2, go_cons0, !toNat_ofNat.
    rewrite (ite_neg LN) by neg. rewrite (ite_pos LN) by pos.
    rewrite go_cons1, !toNat_ofNat. fin. }
  rewrite (ite_neg LU) by neg.
  destruct (Nat.le_gt_cases (nat_of_Nat v) (nat_of_Nat (OfNat_ofNat_inst1 Nat L65535 (instOfNatNat L65535)))) as [H3|H3].
  { rewrite (ite_pos LU) by pos. rewrite app3, go_cons0, !toNat_ofNat.
    rewrite (ite_neg LN) by neg. rewrite (ite_neg LN) by neg. rewrite (ite_pos LN) by pos.
    rewrite go_cons2, go_cons1, !toNat_ofNat. fin. }
  rewrite (ite_neg LU) by neg. rewrite app4, go_cons0, !toNat_ofNat.
  rewrite (ite_neg LN) by neg. rewrite (ite_neg LN) by neg. rewrite (ite_neg LN) by neg.
  rewrite go_cons3, go_cons2, go_cons1, !toNat_ofNat. fin.
Qed.
End CodesGoE.

Definition CodesGoUtf8EncodeChar_checked :
  (forall (v_character : Char), (forall (v_rest : (@List_inst1 UInt8)), (@LeanImport.Lean.eq (@List_inst1 Nat) (@LeanCodegen_EmitC_Utf8_codes_go (@OfNat_ofNat_inst1 Nat 0%Nat (@instOfNatNat 0%Nat)) (@OfNat_ofNat_inst1 Nat 0%Nat (@instOfNatNat 0%Nat)) (@HAppend_hAppend_inst7 (@List_inst1 UInt8) (@List_inst1 UInt8) (@List_inst1 UInt8) (@instHAppendOfAppend_inst1 (@List_inst1 UInt8) (@List_instAppend_inst1 UInt8)) (@String_utf8EncodeChar v_character) v_rest)) (@List_cons_inst1 Nat (@Char_toNat v_character) (@LeanCodegen_EmitC_Utf8_codes_go (@OfNat_ofNat_inst1 Nat 0%Nat (@instOfNatNat 0%Nat)) (@OfNat_ofNat_inst1 Nat 0%Nat (@instOfNatNat 0%Nat)) v_rest))))).
Proof.
  intros c rest. apply CodesGoE.of_eq.
  exact (CodesGoE.main (UInt32_toNat (Char_val c)) rest (CodesGoE.valid_lt c)).
Qed.
Register CodesGoUtf8EncodeChar_checked as lean.LeanCodegen_EmitC_Utf8_codes_go_utf8EncodeChar.checked.
