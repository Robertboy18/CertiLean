(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The equal-literal rule.  Rocq's kernel
   computes Lean 4.35's String.decEq of two equal literals very slowly: measured on the
   lp64Header_eq closure (one process per probe, 120 s each), the kernel's check of
   `decide ("o" = "o") = true` by eq_refl took 1.208 s, of "obj" against "obj" and of "lean_object"
   against "lean_object" it did not finish in 120 s, while "obj" against "tagged" took 0.126 s and the
   List UInt8 decision of the two equal encodings of "obj" (instDecidableEqList, without String.decEq's
   matchers) 0.133 s: the time is in String.decEq's own matchers (match_3 and its equal branch, match_1;
   not isolated further, no probe of match_1 alone), not in the bytes.
   So no proof lets the kernel compute a decision of two equal literals.  str_dec_refl is the general
   lemma, at every string s (a variable: its proof destructs the decision, nothing is computed):
   decide (s = s) = true.  The rule's tactic str_rule proves an equation of closed terms (a kernel
   evaluation, as lp64Header_eq) by `lazy` with instDecidableEqString, String.ofList and Char.ofNat kept
   folded, then at each decision `instDecidableEqString D L` left in the goal: when D and L are the same
   term (constr_eq), the destruct of the decision whose case decide = false contradicts D = D (h
   eq_refl, as str_dec_refl); otherwise the destruct's case decide = true, where D = L, is closed by
   str_dec_ne: the List UInt8 decision of the two UTF-8 encodings (String.toByteArray, ByteArray.data,
   Array.toList) is false by eq_refl.  The kernel does not compute String.decEq of different literals
   either: for decide ("obk" = "obj") = false by eq_refl the elaborator takes under
   0.2 s and the kernel's check at Qed did not finish in 590 s (in 120 s alone), while the
   List UInt8 decision of the two equal encodings of "obj" takes 0.133 s.  Then `lazy` again, and
   eq_refl.  A decision the rule meets at a non-literal D is destructed the same way (constr_eq decides
   only the shape: the kernel checks every case). *)
Module StrDecRule.

Lemma str_dec_refl (s : String) :
  LeanImport.Lean.eq (Decidable_decide _ (instDecidableEqString s s)) Bool_true.
Proof.
  destruct (instDecidableEqString s s) as [b h]; destruct b;
    [ case (h (LeanImport.Lean.eq_refl _)) | exact (LeanImport.Lean.eq_refl _) ].
Qed.

Lemma bool_clash (E : LeanImport.Lean.eq Bool_true Bool_false) : LeanImport.Lean.sEmpty.
Proof.
  exact (match E in @LeanImport.Lean.eq _ _ y return
           match y with Bool_true => LeanImport.Lean.eq LeanImport.Lean.Nat_zero LeanImport.Lean.Nat_zero
                      | Bool_false => LeanImport.Lean.sEmpty end
         with LeanImport.Lean.eq_refl _ => LeanImport.Lean.eq_refl LeanImport.Lean.Nat_zero end).
Qed.

Lemma str_dec_ne (s t : String)
  (E : LeanImport.Lean.eq (Decidable_decide _ (instDecidableEqList_inst1 UInt8 instDecidableEqUInt8
         (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray s)))
         (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray t))))) Bool_false)
  (e : LeanImport.Lean.eq s t) : LeanImport.Lean.sEmpty.
Proof.
  revert E.
  refine (match e in @LeanImport.Lean.eq _ _ y return
            LeanImport.Lean.eq (Decidable_decide _ (instDecidableEqList_inst1 UInt8 instDecidableEqUInt8
              (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray s)))
              (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray y))))) Bool_false ->
            LeanImport.Lean.sEmpty
          with LeanImport.Lean.eq_refl _ => _ end).
  destruct (instDecidableEqList_inst1 UInt8 instDecidableEqUInt8
              (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray s)))
              (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray s)))) as [b h];
    destruct b; intro E; [ case (h (LeanImport.Lean.eq_refl _)) | case (bool_clash E) ].
Qed.

Ltac str_dec_step :=
  match goal with
  | |- context [instDecidableEqString ?D ?L] =>
    tryif constr_eq D L then
      (let b := fresh "sb" in let h := fresh "sh" in
       destruct (instDecidableEqString D L) as [b h]; destruct b;
       [ case (h (LeanImport.Lean.eq_refl _)) | idtac ])
    else
      (let b := fresh "sb" in let h := fresh "sh" in
       destruct (instDecidableEqString D L) as [b h]; destruct b;
       [ idtac | case (str_dec_ne D L (LeanImport.Lean.eq_refl Bool_false) h) ])
  end.

Ltac str_rule :=
  lazy -[instDecidableEqString String_ofList Char_ofNat];
  repeat (str_dec_step; lazy -[instDecidableEqString String_ofList Char_ofNat]);
  exact (LeanImport.Lean.eq_refl _).

End StrDecRule.

(* The string-decision transport.  str_rule does not check
   lp64Header_eq (LeanCodegen/EndToEnd/Config.lean): its first `lazy` overflows the stack after 16.9 s,
   because lazy builds the whole normal form of the goal at once, both branches of every
   decision it cannot decide included, and Rocq 9.2 on OCaml 4.14 runs on the system stack (hard limit
   10240 KB).  kev_rule reduces nothing itself.  The goal is first unfolded by `cbv delta [S']`, S' the
   definitions of the closure that call String.decEq, at the universe instances the closure uses (computed by
   an untracked helper), so that every String_decEq of the
   computation is in the goal; then
   `pattern String_decEq` makes the goal `P String_decEq`, and dec_transport turns it into `P fastDec`.
   fastDec decides two strings by the List UInt8 decision of their UTF-8 encodings (String.toByteArray,
   ByteArray.data, Array.toList: 0.133 s at "obj" against "obj", where the
   kernel's String.decEq did not finish in 120 s); str_dec_pt shows that it is String_decEq at every pair
   of strings (both decide the same proposition, so their Bool parts agree), str_dec_fun_eq is the equation
   of the two functions by functional_extensionality_dep (FunctionalExtensionality, listed in
   compose/trusted-assumptions.txt; the composed theorems already use it, through Rocq's reals and
   frontend/rocq/Locals.v).  The leaf: `hnf` gives `LeanImport.Lean.eq L R`, then `change (eq R R)`: the
   conversion of L (with fastDec) to the right side R is the only computation, and it unfolds L lazily, on
   demand, against R's constructors; a wrong right side fails there ("Not convertible") and the goal stays
   open.  The kernel checks the proof term at Qed.
   NOT a proof of lp64Header_eq: there `pattern String_decEq` is ill-typed after 2.1 s
   ("Illegal application"), because three theorems of the closure (CType.eq_of_structuralEq,
   instDecidableEqCType._proof_1, Config.lp64._proof_1) state facts about an S' definition folded
   (CType.structuralEq, LP64ClightContext.context), while cbv delta unfolded it in the goal. *)
From Stdlib Require Import FunctionalExtensionality.

Module KevDecRule.

Local Notation bytesOf s := (Array_toList_inst1 UInt8 (ByteArray_data (String_toByteArray s))).

Lemma bytes_congr (a b : String) (e : LeanImport.Lean.eq a b) :
  LeanImport.Lean.eq (bytesOf a) (bytesOf b).
Proof. case e. exact (LeanImport.Lean.eq_refl _). Qed.

Lemma str_eq_of_bytes (a b : String) (h : LeanImport.Lean.eq (bytesOf a) (bytesOf b)) :
  LeanImport.Lean.eq a b.
Proof.
  destruct a as [[[la]] va]; destruct b as [[[lb]] vb].
  change (LeanImport.Lean.eq la lb) in h.
  revert vb; case h; intro vb; exact (LeanImport.Lean.eq_refl _).
Qed.

Definition fastDec (a b : String) : Decidable (LeanImport.Lean.eq a b).
Proof.
  destruct (instDecidableEqList_inst1 UInt8 instDecidableEqUInt8 (bytesOf a) (bytesOf b)) as [x h].
  destruct x.
  - exact (Decidable_isFalse _ (fun e => h (bytes_congr a b e))).
  - exact (Decidable_isTrue _ (str_eq_of_bytes a b h)).
Defined.

Lemma str_dec_pt (a b : String) :
  @Logic.eq (Decidable (LeanImport.Lean.eq a b)) (fastDec a b) (String_decEq a b).
Proof.
  unfold fastDec.
  destruct (instDecidableEqList_inst1 UInt8 instDecidableEqUInt8 (bytesOf a) (bytesOf b)) as [x h].
  destruct (String_decEq a b) as [y k].
  destruct x, y;
    first [ reflexivity | case (h (bytes_congr a b k)) | case (k (str_eq_of_bytes a b h)) ].
Qed.

Lemma str_dec_fun_eq :
  @Logic.eq (forall a b : String, Decidable (LeanImport.Lean.eq a b)) fastDec String_decEq.
Proof.
  apply functional_extensionality_dep; intro a.
  apply functional_extensionality_dep; intro b.
  apply str_dec_pt.
Qed.

Definition dec_transport (P : (forall a b : String, Decidable (LeanImport.Lean.eq a b)) -> SProp)
  (p : P fastDec) : P String_decEq :=
  match str_dec_fun_eq in Logic.eq _ y return P y with Logic.eq_refl => p end.

Ltac kev_leaf :=
  match goal with |- LeanImport.Lean.eq ?L ?R => change (LeanImport.Lean.eq R R) end;
  exact (LeanImport.Lean.eq_refl _).

Ltac kev_rule :=
  pattern String_decEq;
  match goal with |- ?P String_decEq => refine (dec_transport P _) end;
  hnf; kev_leaf.

End KevDecRule.
