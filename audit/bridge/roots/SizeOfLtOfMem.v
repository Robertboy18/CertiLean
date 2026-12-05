(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009 and 0011) for Lean's List.sizeOf_lt_of_mem (Init/Data/List/BasicAux.lean),
   a universe-polymorphic theorem (one Lean universe u_1), at instance 0, which the import declares at the
   declaration line (u_1 not Prop; patch 0011: the registered constant has the instance's universes, [u] for u_1,
   then [v] for u_1+1 and [w] for u_1+2), and at instance 1 (u_1 = 0, List_sizeOf_lt_of_mem_inst1, below).  The import of Lean's proof times out (30 s, and also 300 s): each case is
   closed by Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid, which the kernel checks by evaluating the
   linear-arithmetic certificate on the import's unary Nat.  This proof takes the same induction on a ∈ as
   (List.Mem's eliminator into SProp) and closes each case with List.cons.sizeOf_spec and lia on nat (RootNat.v). *)
Module SizeOfLtOfMem.
Import RootNat.
Abbreviation to_eq := RootEq.to_eq.
#[universes(polymorphic)]
Lemma List_sizeOf_lt_of_mem_checked@{u v w} :
  forall (α : Type@{v}) (a : α) (inst : SizeOf@{v} α) (l : List@{u v} α)
    (h : Membership_mem@{u u v v v w} α (List@{u v} α) (List_instMembership@{u v w} α) l a),
  LT_lt_inst1 Nat instLTNat (SizeOf_sizeOf@{v} α inst a)
    (SizeOf_sizeOf@{v} (List@{u v} α) (List__sizeOf_inst@{u v} α inst) l).
Proof.
  intros α a inst l h.
  refine (List_Mem_indl@{u v} α a
    (fun l _ => LT_lt_inst1 Nat instLTNat (SizeOf_sizeOf@{v} α inst a)
       (SizeOf_sizeOf@{v} (List@{u v} α) (List__sizeOf_inst@{u v} α inst) l)) _ _ l h).
  - intros as0. apply to_le.
    rewrite (to_eq _ _ _ (List_cons_sizeOf_spec@{u v} α inst a as0)), !of_add, ofnat_nat.
    cbn [nat_of_Nat]. lia.
  - intros b as0 h0 IH. apply of_le in IH. apply to_le.
    rewrite (to_eq _ _ _ (List_cons_sizeOf_spec@{u v} α inst b as0)), !of_add, ofnat_nat.
    cbn [nat_of_Nat] in *. lia.
Qed.
End SizeOfLtOfMem.
Register SizeOfLtOfMem.List_sizeOf_lt_of_mem_checked as lean.List_sizeOf_lt_of_mem.checked.
(* Instance 1 (u_1 = 0): the import declares it monomorphic (it maps u_1+1 to its global level for Set+1, which
   the statement below takes from the domain of List_inst1), so it has a registration of its own; the import
   checks it where it declares List_sizeOf_lt_of_mem_inst1, at the first use (lean.ml declare_def).  The
   instances at universe 0 that the statement names (List_inst1, Membership_mem_inst3, List_instMembership_inst1,
   List__sizeOf_inst_inst1, List_cons_sizeOf_spec_inst1, List_Mem_inst1) must exist where this file loads:
   ../uint/split.py declares each one that no entry before that point uses at its constant's own line, with
   Upfront Instantiation.  The proof is the one above at
   this instance. *)
Module SizeOfLtOfMemInst1.
Import RootNat.
Lemma inst1_main : ltac:(lazymatch type of List_inst1 with
  | forall _ : ?S, _ => exact (forall (α : S) (a : α) (inst : SizeOf α) (l : List_inst1 α)
      (h : Membership_mem_inst3 α (List_inst1 α) (List_instMembership_inst1 α) l a),
      LT_lt_inst1 Nat instLTNat (SizeOf_sizeOf α inst a)
        (SizeOf_sizeOf (List_inst1 α) (List__sizeOf_inst_inst1 α inst) l))
  end).
Proof.
  intros α a inst l h.
  refine (List_Mem_inst1_indl α a
    (fun l _ => LT_lt_inst1 Nat instLTNat (SizeOf_sizeOf α inst a)
       (SizeOf_sizeOf (List_inst1 α) (List__sizeOf_inst_inst1 α inst) l)) _ _ l h).
  - intros as0. apply to_le.
    rewrite (SizeOfLtOfMem.to_eq _ _ _ (List_cons_sizeOf_spec_inst1 α inst a as0)), !of_add, ofnat_nat.
    cbn [nat_of_Nat]. lia.
  - intros b as0 h0 IH. apply of_le in IH. apply to_le.
    rewrite (SizeOfLtOfMem.to_eq _ _ _ (List_cons_sizeOf_spec_inst1 α inst b as0)), !of_add, ofnat_nat.
    cbn [nat_of_Nat] in *. lia.
Qed.
End SizeOfLtOfMemInst1.
Register SizeOfLtOfMemInst1.inst1_main as lean.List_sizeOf_lt_of_mem_inst1.checked.
