(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable. Its Lean
   proof applies addDeclaredLocal_variable_success, which is stated at the
   result [()], to a hypothesis about an arbitrary [result : Unit] (eta for
   unit-like structures in Lean's kernel, a rule Rocq lacks). This proof
   destructs [result] and the binding's kind first; for [.variable] it applies
   the same lemma, for [.temporary] it splits on the run of [addLocal] as the
   Lean proof does and uses addLocal_preserves_variables. The theorem is in
   SProp, so the plugin's check that the exported body is convertible holds
   by proof irrelevance.  LeanImport.Lean.eq and eq_refl are written in full
   and the second component of the pair is taken by a destructuring let, not
   by a projection constant: the plugin declares the projection of a Lean
   structure field under the bare field name, so in the closure of
   LeanCodegen.EndToEnd the short name eq is the projection of the field eq
   of Nat.Internal.Linear.ExprCnstr (the import fails
   with "Invalid notation for pattern"), and the numbered names snd, snd0, snd1, ... depend
   on the order of the structures in the export. *)
Definition LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesVariable_checked
  (binding : LeanCodegen_EmitC_ToClight_LocalBinding) :
  LeanCodegen_EmitC_ToClight_PreservesVariable Unit
    (LeanCodegen_EmitC_ToClight_addDeclaredLocal binding).
Proof.
  intros initialState result finalState item lowered member.
  destruct result.
  destruct binding as [sourceName identifier type kind].
  destruct kind.
  - pose proof (LeanCodegen_EmitC_ToClight_addDeclaredLocal_variable_success
      (LeanCodegen_EmitC_ToClight_LocalBinding_mk sourceName identifier type
         LeanCodegen_EmitC_ToClight_LocalKind_variable)
      initialState finalState (LeanImport.Lean.eq_refl _) lowered) as variables.
    refine (match variables in LeanImport.Lean.eq _ l return
      Membership_mem_inst3 _ _ (List_instMembership_inst1 _) l item ->
      Membership_mem_inst3 _ _ (List_instMembership_inst1 _)
        (LeanCodegen_EmitC_ToClight_State_variables finalState) item
      with LeanImport.Lean.eq_refl _ => fun m => m end _).
    exact (List_Mem_tail_inst1 _ item _ _ member).
  - cbn in lowered.
    match type of lowered with
    | LeanImport.Lean.eq (Except_bind_inst7 _ _ _ ?x _) _ =>
      generalize (LeanImport.Lean.eq_refl x : LeanImport.Lean.eq
        (StateT_run_inst3 LeanCodegen_EmitC_ToClight_State
          (Except_inst3 LeanCodegen_EmitC_ToClight_Error) Unit
          (LeanCodegen_EmitC_ToClight_addLocal
            (LeanCodegen_EmitC_ToClight_LocalBinding_mk sourceName identifier type
               LeanCodegen_EmitC_ToClight_LocalKind_temporary)) initialState) x);
      revert lowered; generalize x
    end.
    intros x lowered hlocal.
    destruct x as [error | [unitResult localState]].
    + cbn in lowered.
      exact (match (match lowered in LeanImport.Lean.eq _ r return
        match r with
        | Except_ok_inst3 _ _ _ => False
        | _ => LeanImport.Lean.eq PUnit_unit PUnit_unit
        end with
        LeanImport.Lean.eq_refl _ => LeanImport.Lean.eq_refl PUnit_unit end) with end).
    + destruct unitResult.
      pose proof (LeanCodegen_EmitC_ToClight_addLocal_preserves_variables _ _ _ hlocal)
        as localVariables.
      cbn in lowered.
      refine (match lowered in LeanImport.Lean.eq _ r return
        Membership_mem_inst3 _ _ (List_instMembership_inst1 _)
          (LeanCodegen_EmitC_ToClight_State_variables
             (match r with Except_ok_inst3 _ _ p => let (_, s) := p in s | _ => localState end)) item
        with LeanImport.Lean.eq_refl _ => _ end).
      cbn.
      exact (match localVariables in LeanImport.Lean.eq _ l return
        Membership_mem_inst3 _ _ (List_instMembership_inst1 _) l item ->
        Membership_mem_inst3 _ _ (List_instMembership_inst1 _)
          (LeanCodegen_EmitC_ToClight_State_variables localState) item
        with LeanImport.Lean.eq_refl _ => fun m => m end member).
Defined.
Register LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesVariable_checked as
  lean.LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesVariable.checked.
