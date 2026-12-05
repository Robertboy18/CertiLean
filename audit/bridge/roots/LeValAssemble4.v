(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.le_val_assemble₄
   (Init/Data/String/Decode.lean): assemble₄ w x y z = some c implies 0xffff < c.val.  The import
   times out on Lean's proof, whose omega and UInt32.reduceToNat steps compute with the UInt32
   literals 65535 and 65536 (chains of doublings).  This proof takes Lean's
   steps: in assemble₄ the [none] branches contradict [some c], and in the last branch
   c = ⟨r, _⟩ for r = assemble₄Unchecked w x y z with not (r < 65536); the UInt32 comparisons are
   read as Nat bounds with RootU32.lit and closed by lia (RootNat.v). *)
Module LeValAssemble4M.
Abbreviation L65535 := (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double (Nat_succ (LeanImport.Lean.double Nat_zero)))))))))))))))))))))))))))))))).
Abbreviation to_eq := RootEq.to_eq.
(* an equation [ite c t e = v] (resp. [dite]) splits on the decision of [c] *)
Lemma ite_eq (A : Type) (c : SProp) (d : Decidable c) (t e v : A) (G : SProp) :
  (c -> t = v -> G) -> (Not c -> e = v -> G) -> ite A c d t e = v -> G.
Proof. intros Ht He. destruct d as [b r]. destruct b; [ exact (He r) | exact (Ht r) ]. Qed.
Lemma dite_eq (A : Type) (c : SProp) (d : Decidable c) (t : c -> A) (e : Not c -> A) (v : A) (G : SProp) :
  (forall h, t h = v -> G) -> (forall h, e h = v -> G) -> dite A c d t e = v -> G.
Proof. intros Ht He. destruct d as [b r]. destruct b; [ exact (He r) | exact (Ht r) ]. Qed.
(* [none = some c] proves any SProp *)
Lemma none_some (A : Type) (a : A) (G : SProp) : @Option_none_inst1 A = Option_some_inst1 A a -> G.
Proof. intros H. cut Logic.False; [ intros [] | discriminate H ]. Qed.
End LeValAssemble4M.
Definition LeValAssemble4_checked :
  (forall (v_w : UInt8), (forall (v_x : UInt8), (forall (v_y : UInt8), (forall (v_z : UInt8), (forall (v_c : Char), (forall (v_a____at____internal__hyg0 : (@LeanImport.Lean.eq (@Option_inst1 Char) (@ByteArray_utf8DecodeChar__q_assemble_UU2084_ v_w v_x v_y v_z) (@Option_some_inst1 Char v_c))), (@LT_lt_inst1 UInt32 instLTUInt32 (@OfNat_ofNat_inst1 UInt32 LeValAssemble4M.L65535 (@UInt32_instOfNat LeValAssemble4M.L65535)) (@Char_val v_c)))))))).
Proof.
  intros w x y z c H. apply LeValAssemble4M.to_eq in H. revert H.
  cbv beta zeta delta [ByteArray_utf8DecodeChar__q_assemble_UU2084_].
  apply LeValAssemble4M.ite_eq; [ intros _ H; exact (LeValAssemble4M.none_some _ _ _ H) | intros _ ].
  apply LeValAssemble4M.dite_eq; [ intros _ H; exact (LeValAssemble4M.none_some _ _ _ H) | intros h1; cbv beta ].
  apply LeValAssemble4M.dite_eq; [ intros _ H; exact (LeValAssemble4M.none_some _ _ _ H) | intros h2 H; cbv beta in H ].
  injection H as Hc. rewrite <- Hc.
  change (LT_lt_inst1 Nat instLTNat
    (UInt32_toNat (OfNat_ofNat_inst1 UInt32 LeValAssemble4M.L65535 (UInt32_instOfNat LeValAssemble4M.L65535)))
    (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))).
  clear Hc.
  change (Not (LT_lt_inst1 Nat instLTNat (UInt32_toNat (ByteArray_utf8DecodeChar__q_assemble_UU2084_Unchecked w x y z))
    (UInt32_toNat (OfNat_ofNat_inst1 UInt32 RootNat.L65536 (UInt32_instOfNat RootNat.L65536))))) in h1.
  rewrite (RootU32.lit LeValAssemble4M.L65535) by RootU32.lit_bound.
  rewrite (RootU32.lit RootNat.L65536) in h1 by RootU32.lit_bound.
  RootNat.bound.
Qed.
Register LeValAssemble4_checked as lean._private_Init_Data_String_Decode0_ByteArray_utf8DecodeChar__q_le_val_assemble_UU2084_.checked.
