(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** From Lean to CompCert at the calls (README.md, lemma S6): the step of
    [Scall] and the entry of an internal function, the converses of
    [step_call_match] and [step_internal_function_match] (Statement.v).

    - [globalenv_defs_match] and [findFunction_match]: the definitions of
      the model's [Global.ofProgram] are those of [Genv.globalenv] of the
      program image, and its [findFunction] is [Genv.find_funct].
      [funct_agree_of_program] proves [funct_agree] (the model's
      [findFunction] at a checked program is [Genv.find_funct]) at
      [Clight.globalenv] of the image, so [funct_match_of_program]
      discharges the hypothesis [funct_match] of [step_call_match] there.
    - [step_call_lean]: every Lean [Step] from [Scall] whose function
      expression is in [s5_fragment] and classified by [classify_fun] as a
      call, with its arguments in [args_fragment], is silent, and CompCert
      steps by [step_call] to a related [Callstate], under [symbols_match],
      [fields_match], [sizes_agree] and [funct_agree].  [eval_exprlist_lean_leq] computes
      the Lean argument values ([eval_values]).
    - [step_internal_function_lean]: every Lean [Step] from [calling] an
      internal function at [FunctionEntry1] with the model's [allocator] is
      silent, and CompCert steps by [step_internal_function] at
      [function_entry1] to a related state, under [decl_sizes_agree] and
      [assign_agree] (Access.v) at the parameter types.  Its parts are
      [alloc_vars_lean_match],
      [bind_params_lean_match] and [norepetb_of_nodup].
    - [sized_type]: [flat_type] closed under arrays.  EmitC output declares
      every automatic variable, local arrays included, as a stack variable
      (ToClight's [declarationType]).  [sizeOf_sized] and
      [access_mode_sized] (with [assign_agree_of_not_copy]) prove both
      hypotheses of
      [step_internal_function_lean] at parameters and variables of such
      types ([step_internal_function_lean_sized]), and
      [local_sizes_agree_sized] proves [local_sizes_agree].
    - At the end: [step_assign_lean] at [Sassign]; the Statement.v steps on
      [s5_fragment] ([step_set_lean_s5] and the next two); [state_sizes_reachable]:
      [local_sizes_agree] at every reachable state; the lookups by block; and
      [Sswitch] in both directions ([step_switch_match], [step_switch_lean]).

    Layout.v discharges [decl_sizes_agree] and [assign_agree] at every type
    at [Clight.globalenv], structures and unions included; External.v
    covers the external callees. *)
From Stdlib Require Import ZArith List Permutation.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Ctypes Cop Clight
  Globalenvs Errors Events.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Cop
  Bridge.Memory Bridge.Scalar Bridge.EvalExpr Bridge.Access Bridge.Program Bridge.Statement.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation decide := (L.Decidable_decide _).
Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).
Local Abbreviation LCont p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation (CM p r)).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LLocals p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r)).
Local Abbreviation LTemps p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r)).
Local Abbreviation LExec p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing (CM p r)).
Local Abbreviation LStep p r fe := (L.LeanCodegen_CompCert_V318_ClightSemantics_Step (CM p r) fe).
Local Abbreviation LEmpty p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_emptyTrace (CM p r)).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LBinding :=
  (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_CType).
Local Abbreviation LApp a b :=
  (L.HAppend_hAppend_inst7 (L.List_inst1 LBinding) (L.List_inst1 LBinding) (L.List_inst1 LBinding)
     (L.instHAppendOfAppend_inst1 (L.List_inst1 LBinding) (L.List_instAppend_inst1 LBinding)) a b).
Local Abbreviation LNames l :=
  (L.List_map_inst3 LBinding L.LeanCodegen_CompCert_V318_Clight_Ident
     (L.Prod_fst_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_CType) l).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).
Local Abbreviation LIntZero :=
  (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero)).

(** The decision of an equality of [UInt64] is [Int64.eq] of the images. *)
Lemma decide_uint64_eq (a b : L.UInt64) :
  bool_of_lean (decide (L.instDecidableEqUInt64 a b)) = Int64.eq (uint64_of_lean a) (uint64_of_lean b).
Proof.
  pose proof (Int64.eq_spec (uint64_of_lean a) (uint64_of_lean b)) as S.
  destruct (Int64.eq (uint64_of_lean a) (uint64_of_lean b)).
  - apply (decide_eq_true L.instDecidableEqUInt64).
    rewrite <- (uint64_to_of a), <- (uint64_to_of b), S. reflexivity.
  - destruct (bool_of_lean (decide (L.instDecidableEqUInt64 a b))) eqn:E; [|reflexivity].
    apply (decide_eq_true L.instDecidableEqUInt64) in E. subst b. contradiction.
Qed.

(** The definition tables of a Lean global environment and of a CompCert
    one agree: at every block, the translation of the Lean definition, or
    none. *)
Definition env_defs_match
    (env : L.LeanCodegen_CompCert_V318_Concrete_Global_Environment) (ge : Genv.t fundef type) : Prop :=
  forall b,
    option_of_lean globdef_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition env b) =
    (Genv.genv_defs ge) ! (positive_of_lean b).

Lemma env_defs_match_empty pubs pubs' :
  env_defs_match (L.LeanCodegen_CompCert_V318_Concrete_Global_empty pubs) (Genv.empty_genv fundef type pubs').
Proof. intros b. cbn. rewrite PTree.gempty. reflexivity. Qed.

Lemma env_add_defs_match env (ge : Genv.t fundef type) e :
  env_match env ge -> env_defs_match env ge ->
  env_defs_match (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e)
    (Genv.add_global ge (entry_of_lean e)).
Proof.
  intros [_ N] D. destruct e as [id d]. intros q.
  lazymatch goal with |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition
                           (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env ?e) q) = _ =>
    change (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition
              (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e) q)
      with (L.ite _ (Lean.eq q (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock env))
              (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive q
                 (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock env))
              (L.Option_some_inst1 _ d)
              (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition env q));
    change (Genv.genv_defs (Genv.add_global ge (entry_of_lean e)))
      with (PTree.set (Genv.genv_next ge) (globdef_of_lean d) (Genv.genv_defs ge))
  end.
  rewrite ite_decide, decide_positive_eq, PTree.gsspec, N.
  destruct (peq (positive_of_lean q) (Genv.genv_next ge)); cbn [proj_sumbool].
  - reflexivity.
  - exact (D q).
Qed.

(** Folding [Environment.add] and [Genv.add_global] over the same
    definitions preserves [env_match] and [env_defs_match]. *)
Lemma env_add_fold_defs_match l : forall env (ge : Genv.t fundef type),
  env_match env ge -> env_defs_match env ge ->
  env_defs_match
    (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env l)
    (Genv.add_globals ge (list_of_lean entry_of_lean l)).
Proof.
  induction l as [|e rest IH]; intros env ge H D; [exact D|].
  change (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env (L.List_cons_inst1 _ e rest))
    with (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add
       (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e) rest).
  cbn [list_of_lean].
  change (Genv.add_globals ge (entry_of_lean e :: list_of_lean entry_of_lean rest))
    with (Genv.add_globals (Genv.add_global ge (entry_of_lean e)) (list_of_lean entry_of_lean rest)).
  apply IH; [apply env_add_match, H | apply env_add_defs_match; assumption].
Qed.

(** For every input [u] that translates to a Clight program [p], the
    definition table of [Global.ofProgram u] agrees with the one of
    [Genv.globalenv p]. *)
Theorem globalenv_defs_match u p :
  program_of_lean u = OK p ->
  env_defs_match (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u) (Genv.globalenv p).
Proof.
  intros P. apply make_program_fields in P. destruct P as (_ & D & Pb & _).
  change (Genv.globalenv p)
    with (Genv.add_globals (Genv.empty_genv fundef type (Ctypes.prog_public p)) (Ctypes.prog_defs p)).
  rewrite D, Pb.
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u)
    with (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add
       (L.LeanCodegen_CompCert_V318_Concrete_Global_empty (L.publicNames u)) (L.definitions u)).
  apply env_add_fold_defs_match; [apply env_match_empty | apply env_defs_match_empty].
Qed.

(** [Offset.zero] is the image of [Ptrofs.zero]. *)
Lemma offset_zero_eq : L.LeanCodegen_CompCert_V318_Concrete_Offset_zero = ofs_to_lean Ptrofs.zero.
Proof.
  change L.LeanCodegen_CompCert_V318_Concrete_Offset_zero with
    (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width Lean.Nat_zero)).
  rewrite <- (uint64_to_of (L.UInt64_ofBitVec (L.BitVec_ofNat uint64_width Lean.Nat_zero))),
    uint64_of_ofNat.
  reflexivity.
Qed.

(** The function lookup: for every input [u] that translates to a Clight
    program [p], the translation of what Lean's [findFunction] of
    [Global.ofProgram u] finds at the image of a value is what
    [Genv.find_funct] of [Genv.globalenv p] finds at the value. *)
Theorem findFunction_match u p v :
  program_of_lean u = OK p ->
  option_of_lean fundef_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunction
       (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u) (val_to_lean v)) =
  Genv.find_funct (Genv.globalenv p) v.
Proof.
  intros P. pose proof (globalenv_defs_match u p P) as D.
  destruct v as [| | | | |b o]; try reflexivity.
  change (val_to_lean (Vptr b o))
    with (L.LeanCodegen_CompCert_V318_Concrete_Value_pointer (positive_to_lean b) (ofs_to_lean o)).
  lazymatch goal with |- option_of_lean _ (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunction ?env _) = _ =>
    change (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunction env
              (L.LeanCodegen_CompCert_V318_Concrete_Value_pointer (positive_to_lean b) (ofs_to_lean o)))
      with (L.ite _ (Lean.eq (ofs_to_lean o) L.LeanCodegen_CompCert_V318_Concrete_Offset_zero)
              (L.instDecidableEqUInt64 (ofs_to_lean o) L.LeanCodegen_CompCert_V318_Concrete_Offset_zero)
              (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer env (positive_to_lean b))
              (L.Option_none_inst1 _))
  end.
  rewrite ite_decide, decide_uint64_eq, offset_zero_eq. unfold ofs_to_lean. rewrite !uint64_of_to.
  cbn [Genv.find_funct].
  destruct (Ptrofs.eq_dec o Ptrofs.zero) as [->|Ne].
  - rewrite Int64.eq_true. unfold Genv.find_funct_ptr, Genv.find_def.
    specialize (D (positive_to_lean b)). rewrite positive_of_to in D.
    refine (eq_trans _ (f_equal (fun o : option (globdef fundef type) =>
      match o with Some (Gfun f) => Some f | _ => None end) D)).
    unfold L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition _ (positive_to_lean b))
      as [|[f|gv]]; reflexivity.
  - rewrite Int64.eq_false; [reflexivity|].
    intros E. apply Ne. rewrite <- (Ptrofs.of_int64_to_int64 eq_refl o), E.
    apply (Ptrofs.of_int64_to_int64 eq_refl Ptrofs.zero).
Qed.

(** The function lookups agree: at every value, the translation of what the
    model's [findFunction] finds at the image of the value is what
    [Genv.find_funct] finds. *)
Definition funct_agree p r (ge : genv) : Prop :=
  forall v,
    option_of_lean fundef_of_lean
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findFunction (CM p r) (val_to_lean v)) =
    Genv.find_funct ge v.

(** [funct_agree] at CompCert's global environment: for every checked
    program [p] whose input translates to a Clight program [cp], and every
    runtime [r]. *)
Theorem funct_agree_of_program p r cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  funct_agree p r (Clight.globalenv cp).
Proof. intros P v. exact (findFunction_match _ cp v P). Qed.

(** [funct_agree] gives [funct_match]. *)
Lemma funct_match_of_agree p r (ge : genv) : funct_agree p r ge -> funct_match p r ge.
Proof.
  intros A v fd H. rewrite <- (A v) in H.
  destruct (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findFunction (CM p r) (val_to_lean v)) as [|fdl];
    cbn [option_of_lean] in H; [discriminate H|]. injection H as <-. exists fdl. split; reflexivity.
Qed.

(** The hypothesis [funct_match] of [step_call_match] at CompCert's global
    environment: for every checked program [p] whose input translates to a
    Clight program [cp], and every runtime [r]. *)
Corollary funct_match_of_program p r cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  funct_match p r (Clight.globalenv cp).
Proof. intros P. exact (funct_match_of_agree p r _ (funct_agree_of_program p r cp P)). Qed.

(** The arguments of a call, computed: each argument by [eval_value], then
    cast by [sem_cast] to its parameter type; none if an evaluation or a
    cast fails or the lengths differ. *)
Fixpoint eval_values (ge : genv) (e : env) (le : temp_env) (m : mem) (al : list expr) (tl : list type) :
    option (list val) :=
  match al, tl with
  | nil, nil => Some nil
  | a :: al', t :: tl' =>
      match eval_value ge e le m a with
      | Some v1 =>
          match sem_cast v1 (typeof a) t m with
          | Some v2 => option_map (cons v2) (eval_values ge e le m al' tl')
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

(** [eval_values] gives [eval_exprlist]. *)
Lemma eval_values_sound (ge : genv) e le m al : forall tl vl,
  eval_values ge e le m al tl = Some vl -> eval_exprlist ge e le m al tl vl.
Proof.
  induction al as [|a al IH]; intros [|t tl] vl E; cbn [eval_values] in E; try discriminate E.
  - injection E as <-. constructor.
  - destruct (eval_value ge e le m a) as [v1|] eqn:V; [|discriminate E].
    destruct (sem_cast v1 (typeof a) t m) as [v2|] eqn:C; [|discriminate E].
    destruct (eval_values ge e le m al tl) as [vl'|] eqn:R; cbn [option_map] in E; [|discriminate E].
    injection E as <-. econstructor; [apply (proj1 (eval_value_sound ge e le m a)); exact V | exact C | exact (IH _ _ R)].
Qed.

(** The induction on Lean's [EvalExprList] in [SProp]: on related states,
    for arguments in [args_fragment] at the translated types, the value
    list of the derivation is the image of what [eval_values] computes. *)
Lemma eval_exprlist_lean_leq p r (ge : genv) e le m (locals : LLocals p r) (temps : LTemps p r)
    (s : LMemory p r) :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  mem_match s m -> forall cl tys vl,
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExprList (CM p r) locals temps s cl tys vl ->
  args_fragment (list_of_lean expr_of_lean cl) (typelist_of_lean tys) ->
  Lean.eq (option_to_lean (list_to_lean val_to_lean)
             (eval_values ge e le m (list_of_lean expr_of_lean cl) (typelist_of_lean tys)))
    (L.Option_some_inst1 _ vl).
Proof.
  intros T Lc Sy Fm Sg M. fix IH 4. intros cl tys vl D. destruct D as [|c v1 t v2 cl' tys' vl' heval hcast htail].
  - intros _. apply L.eq_to_leq. reflexivity.
  - cbn [list_of_lean typelist_of_lean args_fragment]. intros (Fa & C & Ft). apply L.eq_to_leq.
    pose proof (L.leq_to_eq _ _ (IH _ _ _ htail Ft)) as R.
    pose proof (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m locals temps s T Lc Sy Fm c v1 heval
      (memory_agree_lean_at_of_mem_match p r ge s m _ M (s5_fragment_agree_lean p r ge s m _ Sg M Fa)))) as V.
    destruct (option_to_lean_some _ _ _ V) as (w & Vw & <-).
    assert (Hc : sem_cast w (typeof (expr_of_lean c)) (type_of_lean t) m = Some (val_of_lean v2)).
    { apply (cast_agree_lean_of_eq p r s m _ _ (cast_eq_float_free p r s m _ _ M C)).
      rewrite <- typeOf_of_lean, type_to_of. exact (L.leq_to_eq _ _ hcast). }
    cbn [eval_values]. rewrite Vw, Hc.
    destruct (eval_values ge e le m (list_of_lean expr_of_lean cl') (typelist_of_lean tys')) as [ws|];
      cbn [option_to_lean option_map] in R |- *; [|discriminate R].
    injection R as <-. cbn [list_to_lean]. rewrite val_to_of. reflexivity.
Qed.

(** * From Lean to CompCert: [Scall] *)

(** The Lean [Step] from [call res a al], where [classify_fun] classifies
    the type of [a] as a call with the argument types [tyargs], is silent
    and goes to the [calling] state of the function that the model's
    [findFunction] finds at the value [eval_value] computes for [a], with
    the arguments [eval_values] computes at [tyargs], when CompCert's
    [type_of_fundef] of that function is [Tfunction tyargs tyres cc]; as a
    Lean equality in [SProp]. *)
Lemma call_inv p r fe (ge : genv) e le m tyargs tyres cc : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_call res a al) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a) ->
      classify_fun (typeof (expr_of_lean a)) = fun_case_f tyargs tyres cc ->
      args_fragment (list_of_lean expr_of_lean al) tyargs ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_value ge e le m (expr_of_lean a), eval_values ge e le m (list_of_lean expr_of_lean al) tyargs with
         | Some vf, Some vargs =>
             match L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findFunction (CM p r) (val_to_lean vf) with
             | L.Option_some_inst1 _ fdl =>
                 if type_eq (type_of_fundef (fundef_of_lean fdl)) (Tfunction tyargs tyres cc) then
                   Some (LCalling p r fdl (list_to_lean val_to_lean vargs)
                     (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_call _ res f locals temps k) sm)
                 else None
             | L.Option_none_inst1 _ => None
             end
         | _, _ => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M Fa Hcl Fl. apply L.eq_to_leq.
  pose proof (L.leq_to_eq _ _ hclassify) as Cl. rewrite typeOf_of_lean, classifyFunction_agree, Hcl in Cl.
  injection Cl as <- <- <-.
  pose proof (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m locals temps memory T Lc Sy Fm _ _ hfunction
    (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M Fa)))) as V.
  destruct (option_to_lean_some _ _ _ V) as (vf & Vf & <-).
  rewrite <- (typelist_of_to tyargs) in Fl.
  pose proof (L.leq_to_eq _ _ (eval_exprlist_lean_leq p r ge e le m locals temps memory T Lc Sy Fm Sg M _ _ _
    harguments Fl)) as R.
  rewrite typelist_of_to in R.
  destruct (option_to_lean_some _ _ _ R) as (vargs & Va & <-).
  rewrite Vf, Va, (L.leq_to_eq _ _ hfind), fundefType_of_lean, (L.leq_to_eq _ _ htype).
  change (L.LeanCodegen_CompCert_V318_Clight_CType_function (typelist_to_lean tyargs) (type_to_lean tyres)
            (cc_to_lean cc)) with (type_to_lean (Tfunction tyargs tyres cc)).
  rewrite type_of_to. destruct (type_eq _ _) as [_|n]; [reflexivity | contradiction n; reflexivity].
Qed.

(** From Lean to CompCert at [Scall] of an expression in [s5_fragment]
    that [classify_fun] classifies as a call with the argument types
    [tyargs], with its arguments in [args_fragment] at [tyargs]: under
    [symbols_match], [fields_match], [sizes_agree] and [funct_agree], every Lean [Step] is
    silent, and CompCert steps by [step_call] to a state related to the
    Lean target. *)
Theorem step_call_lean p r fe (ge : genv) fec fl res a al kl locals temps (s : LMemory p r) S E L'
    tyargs tyres cc :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> funct_agree p r ge ->
  s5_fragment (expr_of_lean a) -> classify_fun (typeof (expr_of_lean a)) = fun_case_f tyargs tyres cc ->
  args_fragment (list_of_lean expr_of_lean al) tyargs ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_call res a al) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_call res a al) kl locals temps s)
    E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg Fu Fa Hcl Fl M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (call_inv p r fe ge e le m tyargs tyres cc _ E L' H T Lc Sy Fm Sg Mm Fa Hcl Fl)) as I.
  destruct (eval_value ge e le m (expr_of_lean a)) as [vf|] eqn:Vf; [|discriminate I].
  destruct (eval_values ge e le m (list_of_lean expr_of_lean al) tyargs) as [vargs|] eqn:Va; [|discriminate I].
  pose proof (Fu vf) as Fd.
  destruct (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findFunction (CM p r) (val_to_lean vf)) as [|fdl];
    [discriminate I|]. cbn [option_of_lean] in Fd.
  destruct (type_eq (type_of_fundef (fundef_of_lean fdl)) (Tfunction tyargs tyres cc)) as [Ty|]; [|discriminate I].
  injection I as -> ->. split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split.
  - eapply step_call; [exact Hcl | apply (proj1 (eval_value_sound ge e le m _)); exact Vf
                      | apply eval_values_sound; exact Va | symmetry; exact Fd | exact Ty].
  - exact (conj eq_refl (conj eq_refl (conj (conj eq_refl (conj eq_refl (conj Lc (conj T Kc)))) Mm))).
Qed.

(** * From Lean to CompCert: the entry of an internal function *)

(** The allocation of a declaration list at the model's [allocator],
    computed: each declaration in turn, by [Memory.State.allocate] at
    bounds [0] and the model's [sizeOf]. *)
Fixpoint alloc_vars_lean p r (locals : LLocals p r) (s : LMemory p r) (l : L.List_inst1 LBinding) :
    LLocals p r * LMemory p r :=
  match l with
  | L.List_nil_inst1 _ => (locals, s)
  | L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l' =>
      match L.LeanCodegen_CompCert_V318_Concrete_Memory_State_allocate s LIntZero
              (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) t) with
      | L.Prod_mk_inst3 _ _ s1 b =>
          alloc_vars_lean p r
            (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment_set (CM p r) locals x
               (L.Prod_mk_inst3 _ _ b t)) s1 l'
      end
  end.

(** Lean's [AllocateVariables] at the model's [allocator] is
    [alloc_vars_lean], as a Lean equality in [SProp]. *)
Lemma alloc_vars_inv p r : forall (locals : LLocals p r) (s : LMemory p r) l locals' s',
  L.LeanCodegen_CompCert_V318_ClightSemantics_AllocateVariables (CM p r)
    (L.LeanCodegen_CompCert_V318_Concrete_allocator p r) locals s l locals' s' ->
  Lean.eq (locals', s') (alloc_vars_lean p r locals s l).
Proof.
  fix IH 6. intros locals s l locals' s' D.
  destruct D as [locals s | locals s x t l s1 s' b locals' hallocate htail].
  - apply L.eq_to_leq. reflexivity.
  - apply L.eq_to_leq. cbn [alloc_vars_lean]. rewrite (L.leq_to_eq _ _ hallocate).
    exact (L.leq_to_eq _ _ (IH _ _ _ _ _ htail)).
Qed.

(** [alloc_vars_lean] against [alloc_variables]: from related environments
    and memories, at a declaration list whose sizes agree, CompCert
    allocates the image of the list to an environment and a memory related
    to the result of [alloc_vars_lean]. *)
Theorem alloc_vars_lean_match p r (ge : genv) (l : L.List_inst1 LBinding) : forall locals e (s : LMemory p r) m,
  decl_sizes_agree p r ge (list_of_lean binding_of_lean l) -> locals_match p r locals e -> mem_match s m ->
  exists e' m', alloc_variables ge e m (list_of_lean binding_of_lean l) e' m' /\
    locals_match p r (fst (alloc_vars_lean p r locals s l)) e' /\ mem_match (snd (alloc_vars_lean p r locals s l)) m'.
Proof.
  induction l as [|[x t] l IH]; intros locals e s m Sz Lc M.
  - exists e, m. split; [constructor | exact (conj Lc M)].
  - change (list_of_lean binding_of_lean (L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l))
      with ((positive_of_lean x, type_of_lean t) :: list_of_lean binding_of_lean l) in Sz |- *.
    pose proof (Sz _ _ (or_introl eq_refl)) as S1. rewrite type_to_of in S1.
    destruct (allocate_match s m LIntZero (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) t) M)
      as (s1 & b & Ea & M1 & Eb).
    change (Z_of_lean LIntZero) with 0%Z in M1, Eb. rewrite S1 in M1, Eb.
    cbn [alloc_vars_lean]. rewrite Ea.
    destruct (Mem.alloc m 0 (sizeof ge (type_of_lean t))) as [m1 b1] eqn:A. cbn [fst snd] in M1, Eb. subst b1.
    destruct (IH _ _ s1 m1 (fun id t' I => Sz id t' (or_intror I)) (locals_match_set p r locals e x b t Lc) M1)
      as (e' & m' & Al & Lc' & M').
    exists e', m'. split; [econstructor; [exact A | exact Al] | exact (conj Lc' M')].
Qed.

(** The binding of parameters, computed: each parameter in turn, at the
    block that [locals] gives it, if [locals] gives it its declared type,
    by [Memory.assignLocation] at offset zero and the full bitfield; none
    if a lookup or an assignment fails or the lengths differ. *)
Fixpoint bind_params_lean p r (locals : LLocals p r) (s : LMemory p r) (l : L.List_inst1 LBinding)
    (vs : L.List_inst1 L.LeanCodegen_CompCert_V318_Concrete_Value) : option (LMemory p r) :=
  match l, vs with
  | L.List_nil_inst1 _, L.List_nil_inst1 _ => Some s
  | L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l', L.List_cons_inst1 _ v vs' =>
      match L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironmentData_lookup
              (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Block (CM p r)) locals x with
      | L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ b t') =>
          if type_eq (type_of_lean t') (type_of_lean t) then
            match L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation
                    (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) t s b
                    (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_zeroOffset (CM p r))
                    (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_fullBitfield (CM p r)) v with
            | L.Option_some_inst1 _ s1 => bind_params_lean p r locals s1 l' vs'
            | L.Option_none_inst1 _ => None
            end
          else None
      | L.Option_none_inst1 _ => None
      end
  | _, _ => None
  end.

(** Lean's [BindParameters] is [bind_params_lean], as a Lean equality in
    [SProp]. *)
Lemma bind_params_inv p r (locals : LLocals p r) : forall (s : LMemory p r) l vs s',
  L.LeanCodegen_CompCert_V318_ClightSemantics_BindParameters (CM p r) locals s l vs s' ->
  Lean.eq (bind_params_lean p r locals s l vs) (Some s').
Proof.
  fix IH 5. intros s l vs s' D.
  destruct D as [s | s x t l v vs b s1 s' hlookup hassign htail].
  - apply L.eq_to_leq. reflexivity.
  - apply L.eq_to_leq. cbn [bind_params_lean]. rewrite (L.leq_to_eq _ _ hlookup).
    destruct (type_eq (type_of_lean t) (type_of_lean t)) as [_|n]; [|contradiction n; reflexivity].
    rewrite (L.leq_to_eq _ _ hassign). exact (L.leq_to_eq _ _ (IH _ _ _ _ htail)).
Qed.

(** [bind_params_lean] against [bind_parameters]: under [assign_agree] at
    the parameter types, on related environments and memories, a result of
    [bind_params_lean] at the image of CompCert values is related to the
    memory of a CompCert binding of the image of the parameter list. *)
Theorem bind_params_lean_match p r (ge : genv) locals e (l : L.List_inst1 LBinding) :
  forall (s : LMemory p r) m vargs s',
  (forall id t, In (id, t) (list_of_lean binding_of_lean l) -> assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) t) ->
  locals_match p r locals e -> mem_match s m ->
  bind_params_lean p r locals s l (list_to_lean val_to_lean vargs) = Some s' ->
  exists m', bind_parameters ge e m (list_of_lean binding_of_lean l) vargs m' /\ mem_match s' m'.
Proof.
  induction l as [|[x t] l IH]; intros s m [|v1 vl] s' NC Lc M B; cbn [list_to_lean bind_params_lean] in B;
    try discriminate B.
  - injection B as <-. exists m. split; [constructor | exact M].
  - change (list_of_lean binding_of_lean (L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l))
      with ((positive_of_lean x, type_of_lean t) :: list_of_lean binding_of_lean l) in NC |- *.
    pose proof (Lc (positive_of_lean x)) as Lx. rewrite positive_to_of in Lx. rewrite Lx in B.
    destruct (e ! (positive_of_lean x)) as [[b ty]|] eqn:G; cbn [option_to_lean fst snd] in B; [|discriminate B].
    rewrite type_of_to in B. destruct (type_eq ty (type_of_lean t)) as [Ety|]; [subst ty|discriminate B].
    pose proof (NC _ _ (or_introl eq_refl)) as NC1.
    pose proof (proj1 (NC1 s m b Ptrofs.zero Full v1 M)) as A.
    rewrite type_to_of, <- (zeroOffset_eq p r) in A.
    change (bitfield_to_lean Full) with (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_fullBitfield (CM p r)) in A.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation _ t s _ _ _ _) as [|s1];
      [discriminate B|].
    destruct (A s1 eq_refl) as (m1 & Al & M1).
    destruct (IH s1 m1 vl s' (fun id t' I => NC id t' (or_intror I)) Lc M1 B) as (m' & Bp & M').
    exists m'. split; [|exact M'].
    econstructor; [exact G | exact Al | exact Bp].
Qed.

(** No repetition in a list of identifiers, decided. *)
Fixpoint norepetb (l : list ident) : bool :=
  match l with
  | nil => true
  | x :: l' => negb (existsb (Pos.eqb x) l') && norepetb l'
  end.

Lemma norepetb_sound l : norepetb l = true -> list_norepet l.
Proof.
  induction l as [|x l IH]; cbn [norepetb]; intros h; [constructor|].
  apply andb_prop in h. destruct h as [h1 h2]. constructor; [|exact (IH h2)].
  intros I. assert (E : existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; [exact I | apply Pos.eqb_refl]. }
  rewrite E in h1. discriminate h1.
Qed.

Lemma existsb_not_mem (x : L.LeanCodegen_CompCert_V318_Clight_Ident)
    (l : L.List_inst1 L.LeanCodegen_CompCert_V318_Clight_Ident) :
  (forall y, L.List_Mem_inst1 _ y l -> L.Ne _ x y) ->
  Lean.eq (existsb (Pos.eqb (positive_of_lean x)) (list_of_lean positive_of_lean l)) false.
Proof.
  induction l as [|y l IH]; intros H; [apply L.eq_to_leq; reflexivity|].
  cbn [list_of_lean existsb].
  destruct (Pos.eqb (positive_of_lean x) (positive_of_lean y)) eqn:E.
  - apply Pos.eqb_eq in E.
    assert (Exy : x = y) by (rewrite <- (positive_to_of x), <- (positive_to_of y), E; reflexivity).
    exact (match H y (L.List_Mem_head_inst1 _ y l) (L.eq_to_leq _ _ Exy) with end).
  - cbn [orb]. apply IH. intros z Mz. exact (H z (L.List_Mem_tail_inst1 _ z y l Mz)).
Qed.

(** Lean's [Nodup] of a list of identifiers gives [norepetb] of its image,
    as a Lean equality in [SProp]. *)
Lemma norepetb_of_nodup (l : L.List_inst1 L.LeanCodegen_CompCert_V318_Clight_Ident) :
  L.List_Nodup_inst1 _ l -> Lean.eq (norepetb (list_of_lean positive_of_lean l)) true.
Proof.
  induction l as [|x l IH]; intros N; [apply L.eq_to_leq; reflexivity|].
  pose proof (IH (pairwise_tail _ x l N)) as T.
  pose proof (existsb_not_mem x l (pairwise_head _ x l N)) as H.
  apply L.eq_to_leq. cbn [list_of_lean norepetb]. rewrite (L.leq_to_eq _ _ T), (L.leq_to_eq _ _ H). reflexivity.
Qed.

(** The Lean [Step] from [calling (internal fl)] at [FunctionEntry1] with
    the model's [allocator] is silent and goes to the body of [fl] in the
    environment and memory that [alloc_vars_lean] and [bind_params_lean]
    compute, with the undefined temporaries, when the names of the
    parameters and variables do not repeat; as a Lean equality in
    [SProp]. *)
Lemma internal_function_inv p r : forall (L : LState p r) E L', LStep p r (LFE1 p r) L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling _
      (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args k sm =>
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (if norepetb (list_of_lean positive_of_lean
              (LNames (LApp (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl)
                            (L.LeanCodegen_CompCert_V318_Clight_Function_variables fl)))) then
           let (locals, s0) := alloc_vars_lean p r (L.LeanCodegen_CompCert_V318_ClightSemantics_emptyLocalEnvironment (CM p r)) sm
                                 (LApp (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl)
                                       (L.LeanCodegen_CompCert_V318_Clight_Function_variables fl)) in
           option_map (fun s1 => LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Function_body fl) k locals
                         (L.LeanCodegen_CompCert_V318_ClightSemantics_createUndefinedTemps (CM p r)
                            (L.LeanCodegen_CompCert_V318_Clight_Function_temporaries fl)) s1)
             (bind_params_lean p r locals s0 (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl) args)
         else None))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  destruct hentry as [s0 namesNodup allocation parameters temporaries].
  apply L.eq_to_leq.
  rewrite (L.leq_to_eq _ _ (norepetb_of_nodup _ namesNodup)), <- (L.leq_to_eq _ _ (alloc_vars_inv p r _ _ _ _ _ allocation)).
  cbv beta iota zeta. rewrite (L.leq_to_eq _ _ (bind_params_inv p r _ _ _ _ _ parameters)), (L.leq_to_eq _ _ temporaries).
  reflexivity.
Qed.

(** From Lean to CompCert at the entry of an internal function: every Lean
    [Step] from [calling (internal fl)] at [FunctionEntry1] with the
    model's [allocator] is silent, and CompCert steps by
    [step_internal_function] at [function_entry1] to a state related to the
    Lean target, when the sizes of the parameters and variables agree
    ([decl_sizes_agree]) and [assign_agree] holds at every parameter
    type. *)
Theorem step_internal_function_lean p r (ge : genv) fl args kl (s : LMemory p r) S E L' :
  decl_sizes_agree p r ge (fn_params (function_of_lean fl) ++ fn_vars (function_of_lean fl)) ->
  (forall id ty, In (id, ty) (fn_params (function_of_lean fl)) -> assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) ty) ->
  state_match p r (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) S ->
  Box (LStep p r (LFE1 p r) (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) E L') ->
  E = LEmpty p r /\ exists S', step ge (function_entry1 ge) S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sz NC M [H].
  destruct S as [f st k e le m | fd vargs k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & -> & Kc & M). cbn [fundef_of_lean] in Ef. subst fd.
  pose proof (L.leq_to_eq _ _ (internal_function_inv p r _ E L' H)) as I. cbv beta iota in I.
  destruct (norepetb _) eqn:Nr; [|discriminate I].
  change (fn_params (function_of_lean fl))
    with (list_of_lean binding_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl)) in *.
  change (fn_vars (function_of_lean fl))
    with (list_of_lean binding_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_variables fl)) in *.
  rewrite <- list_of_lean_app in Sz.
  destruct (alloc_vars_lean_match p r ge _ _ empty_env s m Sz (locals_match_entry p r) M) as (e & m0 & Al & Lc & M0).
  destruct (alloc_vars_lean p r _ s _) as [locals s0]. cbn [fst snd] in Lc, M0.
  destruct (bind_params_lean p r locals s0 _ _) as [s1|] eqn:B; cbn [option_map] in I; [|discriminate I].
  injection I as -> ->.
  destruct (bind_params_lean_match p r ge locals e _ s0 m0 vargs s1 NC Lc M0 B) as (m1 & Bp & M1).
  split; [reflexivity|].
  apply norepetb_sound in Nr. rewrite names_of_lean, list_of_lean_app in Nr. unfold var_names in Nr.
  rewrite map_app in Nr.
  eexists; split.
  - rewrite list_of_lean_app in Al.
    apply step_internal_function. econstructor; [exact Nr | exact Al | exact Bp | reflexivity].
  - exact (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj (temps_match_create p r _) M1))))).
Qed.

(** * Entry beyond flat types: arrays

    The automatic declarations of EmitC output are stack variables, local
    arrays with an initializer list included (ToClight's [declarationType]),
    and parameter types come from ToClight's [ofType]: integers, floats,
    pointers, arrays and named types.  [sized_type] is [flat_type] closed
    under arrays:
    at it the model's [sizeOf] is CompCert's [sizeof] at every global
    environment, and the access mode is not by copy ([assign_agree_of_not_copy]
    gives [assign_agree]), so both hypotheses of
    [step_internal_function_lean] hold at every function whose parameters
    and variables have such types ([step_internal_function_lean_sized]).
    Structures and unions are excluded here: their sizes are those of the
    composite environments ([step_internal_function_lean_of_program],
    Layout.v, covers them at [Clight.globalenv]). *)

Local Abbreviation NMul a b :=
  (L.HMul_hMul_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHMul_inst1 Lean.Nat L.instMulNat) a b).

Lemma Z_of_lean_negOfNat (n : Lean.Nat) : Z_of_lean (L.Int_negOfNat n) = (- Z.of_N (Lean.N_of_Nat n))%Z.
Proof.
  destruct n as [|n].
  - reflexivity.
  - change (Z_of_lean (L.Int_negSucc n) = (- Z.of_N (Lean.N_of_Nat (Lean.Nat_succ n)))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_succ. lia.
Qed.

(** Lean's [Int.mul] is [Z.mul]. *)
Lemma Z_of_lean_mul (a b : L.Int) : Z_of_lean (L.Int_mul a b) = (Z_of_lean a * Z_of_lean b)%Z.
Proof.
  destruct a as [m|m], b as [n|n].
  - change (Z_of_lean (L.Int_ofNat (NMul m n)) = (Z_of_lean (L.Int_ofNat m) * Z_of_lean (L.Int_ofNat n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hmul. lia.
  - change (Z_of_lean (L.Int_negOfNat (NMul m (Lean.Nat_succ n))) =
      (Z_of_lean (L.Int_ofNat m) * Z_of_lean (L.Int_negSucc n))%Z).
    rewrite Z_of_lean_negOfNat. cbn [Z_of_lean]. rewrite N_of_Nat_hmul, N_of_Nat_succ. lia.
  - change (Z_of_lean (L.Int_negOfNat (NMul (Lean.Nat_succ m) n)) =
      (Z_of_lean (L.Int_negSucc m) * Z_of_lean (L.Int_ofNat n))%Z).
    rewrite Z_of_lean_negOfNat. cbn [Z_of_lean]. rewrite N_of_Nat_hmul, N_of_Nat_succ. lia.
  - change (Z_of_lean (L.Int_ofNat (NMul (Lean.Nat_succ m) (Lean.Nat_succ n))) =
      (Z_of_lean (L.Int_negSucc m) * Z_of_lean (L.Int_negSucc n))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hmul, !N_of_Nat_succ. lia.
Qed.

(** The model's size of an array is the size of its element times the
    length, or [0] at a negative length, as CompCert's [sizeof]. *)
Lemma sizeOf_array p r t n a :
  Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean (Tarray t n a))) =
  (Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) * Z.max 0 n)%Z.
Proof.
  change (Z_of_lean (L.Int_mul (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t))
    (L.Max_max_inst1 L.Int L.Int_instMax LIntZero (Z_to_lean n))) =
    (Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) * Z.max 0 n)%Z).
  rewrite Z_of_lean_mul, Z_of_lean_max, Z_of_to. reflexivity.
Qed.

(** [flat_type] closed under arrays: no structure or union occurs in the
    type. *)
Fixpoint sized_type (t : type) : Prop :=
  match t with Tarray t' _ _ => sized_type t' | Tstruct _ _ | Tunion _ _ => False | _ => True end.

Lemma sizeOf_sized p r (ge : genv) t : sized_type t ->
  Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) = sizeof ge t.
Proof.
  induction t as [| | | | | t IH n a | | | ]; cbn [sized_type]; intros F; try contradiction;
    try (apply sizeOf_flat; exact I).
  rewrite sizeOf_array, (IH F). reflexivity.
Qed.

Lemma access_mode_sized t : sized_type t -> access_mode t <> By_copy.
Proof.
  destruct t; cbn [sized_type]; intros F; try contradiction; try (apply access_mode_flat; exact I).
  discriminate.
Qed.

Example decl_sizes_agree_sized p r (ge : genv) vars :
  (forall id t, In (id, t) vars -> sized_type t) -> decl_sizes_agree p r ge vars.
Proof. intros F id t I. exact (sizeOf_sized p r ge t (F id t I)). Qed.

(** [local_sizes_agree] at an environment whose variables all have a
    [sized_type]. *)
Example local_sizes_agree_sized p r (ge : genv) e :
  (forall id b t, e ! id = Some (b, t) -> sized_type t) -> local_sizes_agree p r ge e.
Proof. intros F id b t E. exact (sizeOf_sized p r ge t (F id b t E)). Qed.

(** [step_internal_function_lean] at a function whose parameters and
    variables all have a [sized_type]: the hypotheses on sizes and access
    modes are discharged. *)
Corollary step_internal_function_lean_sized p r (ge : genv) fl args kl (s : LMemory p r) S E L' :
  (forall id ty, In (id, ty) (fn_params (function_of_lean fl) ++ fn_vars (function_of_lean fl)) -> sized_type ty) ->
  state_match p r (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) S ->
  Box (LStep p r (LFE1 p r) (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) E L') ->
  E = LEmpty p r /\ exists S', step ge (function_entry1 ge) S E0 S' /\ state_match p r L' S'.
Proof.
  intros F. apply step_internal_function_lean.
  - exact (decl_sizes_agree_sized p r ge _ F).
  - intros id ty I. apply assign_agree_of_not_copy, access_mode_sized, (F id). apply in_or_app. left. exact I.
Qed.

(** * From Lean to CompCert: [Sassign] *)

(** The Lean [Step] from [assign a1 a2] is silent and goes to [skip] at
    the memory of the model's [assignLocation] at the type of [a1], at the
    location [eval_location] computes for [a1], of the value [eval_value]
    computes for [a2] cast by [sem_cast] to the type of [a1]; as a Lean
    equality in [SProp]. *)
Lemma assign_inv p r fe (ge : genv) e le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_assign a1 a2) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a1) -> s5_fragment (expr_of_lean a2) ->
      cast_float_free (classify_cast (typeof (expr_of_lean a2)) (typeof (expr_of_lean a1))) ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_location ge e le m (expr_of_lean a1), eval_value ge e le m (expr_of_lean a2) with
         | Some (b, o, bf), Some v2 =>
             match sem_cast v2 (typeof (expr_of_lean a2)) (typeof (expr_of_lean a1)) m with
             | Some v =>
                 match L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation
                         (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
                         (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a1) sm
                         (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v) with
                 | L.Option_some_inst1 _ sm' =>
                     Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals temps sm')
                 | L.Option_none_inst1 _ => None
                 end
             | None => None
             end
         | _, _ => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M F1 F2 C. apply L.eq_to_leq.
  pose proof (L.leq_to_eq _ _ (eval_lvalue_lean_memory_leq p r ge e le m locals temps memory T Lc Sy Fm _ _ _ _
    hlvalue (lvalue_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F1))))
    as Lv.
  destruct (eval_location ge e le m (expr_of_lean left)) as [[[b o] bf]|] eqn:EL; cbn [option_map loc_to_lean] in Lv;
    [|discriminate Lv].
  injection Lv as <- <- <-.
  pose proof (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m locals temps memory T Lc Sy Fm _ _ hrvalue
    (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F2)))) as V.
  destruct (option_to_lean_some _ _ _ V) as (v2 & V2 & <-).
  assert (Hc : sem_cast v2 (typeof (expr_of_lean right)) (typeof (expr_of_lean left)) m =
               Some (val_of_lean converted)).
  { apply (cast_agree_lean_of_eq p r memory m _ _ (cast_eq_float_free p r memory m _ _ M C)).
    rewrite <- !typeOf_of_lean. exact (L.leq_to_eq _ _ hcast). }
  rewrite V2, Hc, val_to_of, (L.leq_to_eq _ _ hassign). reflexivity.
Qed.

(** From Lean to CompCert at [Sassign] of two expressions in
    [s5_fragment], when [cast_float_free] holds of the cast from the type
    of [a2] to the type of [a1] and [assign_agree] holds at the type of
    [a1]: under [symbols_match], [fields_match] and [sizes_agree], every Lean [Step] is
    silent, and CompCert steps by [step_assign] to a state related to the
    Lean target. *)
Theorem step_assign_lean p r fe (ge : genv) fec fl a1 a2 kl locals temps (s : LMemory p r) S E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  s5_fragment (expr_of_lean a1) -> s5_fragment (expr_of_lean a2) ->
  cast_float_free (classify_cast (typeof (expr_of_lean a2)) (typeof (expr_of_lean a1))) ->
  assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (typeof (expr_of_lean a1)) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_assign a1 a2) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_assign a1 a2) kl locals temps s)
    E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg F1 F2 C NC M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (assign_inv p r fe ge e le m _ E L' H T Lc Sy Fm Sg Mm F1 F2 C)) as I.
  destruct (eval_location ge e le m (expr_of_lean a1)) as [[[b o] bf]|] eqn:EL; [|discriminate I].
  destruct (eval_value ge e le m (expr_of_lean a2)) as [v2|] eqn:V2; [|discriminate I].
  destruct (sem_cast v2 (typeof (expr_of_lean a2)) (typeof (expr_of_lean a1)) m) as [v|] eqn:Hc;
    [|discriminate I].
  pose proof (proj1 (NC s m b o bf v Mm)) as A.
  rewrite <- typeOf_of_lean in A.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation _ _ s _ _ _ _) as [|s'];
    [discriminate I|].
  destruct (A s' eq_refl) as (m' & Al & A').
  injection I as -> ->. split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split.
  - eapply step_assign; [apply (proj2 (eval_value_sound ge e le m _)); exact EL
                        | apply (proj1 (eval_value_sound ge e le m _)); exact V2 | exact Hc | exact Al].
  - exact (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj T A'))))).
Qed.

(** * From Lean to CompCert: [Sset], [Sifthenelse] and [Sreturn] on [s5_fragment]

    The steps of [step_set_lean], [step_ifthenelse_lean] and
    [step_return_1_lean] (Statement.v) at expressions of [s5_fragment],
    which read memory, under [symbols_match], [fields_match] and [sizes_agree]; the
    target is computed from [eval_value] in place of [eval_memory_free]. *)

Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).
Local Abbreviation LCallCont p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_callContinuation (CM p r)).

(** The Lean [Step] from [setTemp x a] is silent and sets [x] to the value
    [eval_value] computes, as a Lean equality in [SProp]. *)
Lemma set_temp_inv_s5 p r fe (ge : genv) e le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a) ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (option_map (fun v => LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals
           (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment_set (CM p r) temps x (val_to_lean v)) sm)
           (eval_value ge e le m (expr_of_lean a))))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M F. apply L.eq_to_leq.
  match goal with D : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr _ _ _ _ _ _ |- _ =>
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m _ _ _ T Lc Sy Fm
      _ _ D (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F)))))
      as (v & E1 & <-) end.
  rewrite E1. reflexivity.
Qed.

(** From Lean to CompCert at [Sset] on [s5_fragment]: under [symbols_match],
    [fields_match] and [sizes_agree], every Lean [Step] is silent, and CompCert steps by
    [step_set] to a state related to the Lean target. *)
Theorem step_set_lean_s5 p r fe (ge : genv) fec fl x a kl locals temps (s : LMemory p r) S E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment (expr_of_lean a) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg F M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (set_temp_inv_s5 p r fe ge e le m _ E L' H T Lc Sy Fm Sg Mm F)) as I.
  destruct (eval_value ge e le m (expr_of_lean a)) as [v|] eqn:V; cbn [option_map] in I;
    [injection I as -> -> | discriminate I].
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split; [apply step_set; apply (proj1 (eval_value_sound ge e le m _)); exact V |].
  exact (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj (temps_match_set p r temps le x v T) Mm))))).
Qed.

(** The Lean [Step] from [ifThenElse a s1 s2] is silent and goes to the
    branch that [bool_val] selects at the value [eval_value] computes, as
    a Lean equality in [SProp]. *)
Lemma if_then_else_inv_s5 p r fe (ge : genv) e le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a s1 s2) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a) ->
      classify_bool (typeof (expr_of_lean a)) <> bool_case_f ->
      classify_bool (typeof (expr_of_lean a)) <> bool_case_s ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_value ge e le m (expr_of_lean a) with
         | Some v => option_map (fun b : bool => LExec p r f (if b then s1 else s2) k locals temps sm)
                       (bool_val v (typeof (expr_of_lean a)) m)
         | None => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M F nf ns. apply L.eq_to_leq.
  match goal with D : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr _ _ _ _ _ _ |- _ =>
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m _ _ _ T Lc Sy Fm
      _ _ D (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F)))))
      as (v & E1 & <-) end.
  rewrite E1. cbn beta iota.
  match goal with Bv : Lean.eq (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_boolValue _ _ _ _) _ |- _ =>
    pose proof (L.leq_to_eq _ _ Bv) as B end.
  rewrite typeOf_of_lean in B.
  pose proof (boolValue_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    memory m (val_to_lean v) (typeof (expr_of_lean condition)) M nf ns) as B2.
  rewrite val_of_to in B2.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue _
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext
       (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p))
    (val_to_lean v) (type_to_lean (typeof (expr_of_lean condition))) memory = L.Option_some_inst1 _ decision) in B.
  rewrite B in B2. cbn [option_of_lean] in B2. rewrite <- B2. cbn [option_map].
  destruct decision; reflexivity.
Qed.

(** From Lean to CompCert at [Sifthenelse] on [s5_fragment], on a
    condition whose type [classify_bool] does not classify as a float:
    under [symbols_match], [fields_match] and [sizes_agree], every Lean [Step] is silent,
    and CompCert steps by [step_ifthenelse] to a state related to the Lean
    target. *)
Theorem step_ifthenelse_lean_s5 p r fe (ge : genv) fec fl a l1 l2 kl locals temps (s : LMemory p r) S E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment (expr_of_lean a) ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_f ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_s ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg F nf ns M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (if_then_else_inv_s5 p r fe ge e le m _ E L' H T Lc Sy Fm Sg Mm F nf ns)) as I.
  destruct (eval_value ge e le m (expr_of_lean a)) as [v|] eqn:V; cbn beta iota in I; [| discriminate I].
  destruct (bool_val v (typeof (expr_of_lean a)) m) as [b|] eqn:B; cbn [option_map] in I;
    [injection I as -> -> | discriminate I].
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split; [eapply step_ifthenelse; [apply (proj1 (eval_value_sound ge e le m _)); exact V | exact B] |].
  refine (conj eq_refl (conj _ (conj Kc (conj Lc (conj T Mm))))). destruct b; reflexivity.
Qed.

(** The Lean [Step] from [return (some a)] is silent and returns, in the
    memory [freed] gives, the model's [cast] to the return type of the
    value [eval_value] computes, as a Lean equality in [SProp]. *)
Lemma return_some_inv_s5 p r fe (ge : genv) e le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a)) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a) ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_value ge e le m (expr_of_lean a), freed p r locals sm with
         | Some v, Some s' =>
             option_map (fun c => LReturning p r c (LCallCont p r k) s')
               (option_of_lean (fun x => x)
                  (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v)
                     (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a)
                     (L.LeanCodegen_CompCert_V318_Clight_Function_returnType f) sm))
         | _, _ => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M F. apply L.eq_to_leq.
  destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m _ _ _ T Lc Sy Fm
    _ _ heval (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F)))))
    as (v & E1 & <-).
  rewrite E1. unfold freed. rewrite (L.leq_to_eq _ _ hfree), (L.leq_to_eq _ _ hcast). reflexivity.
Qed.

(** From Lean to CompCert at [Sreturn (Some a)], [a] in [s5_fragment] and
    a cast to the return type that Scalar.v discharges: under
    [symbols_match], [fields_match] and [sizes_agree], every Lean [Step] is silent, and
    CompCert steps by [step_return_1] to a state related to the Lean
    target, when the sizes of the variables of [e] agree. *)
Theorem step_return_1_lean_s5 p r fe (ge : genv) fec fl a kl locals temps (s : LMemory p r) f st k e le m E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  s5_fragment (expr_of_lean a) -> cast_float_free (classify_cast (typeof (expr_of_lean a)) (fn_return f)) ->
  local_sizes_agree p r ge e ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg Fa C Sz (Ef & Es & Kc & Lc & T & M) [H]. subst f.
  pose proof (L.leq_to_eq _ _ (return_some_inv_s5 p r fe ge e le m _ E L' H T Lc Sy Fm Sg M Fa)) as I.
  destruct (eval_value ge e le m (expr_of_lean a)) as [v|] eqn:V; [|discriminate I].
  destruct (freed p r locals s) as [s'|] eqn:F; [|discriminate I].
  destruct (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v)
              (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a)
              (L.LeanCodegen_CompCert_V318_Clight_Function_returnType fl) s) as [|c] eqn:Cs;
    cbn [option_of_lean option_map] in I; [discriminate I | injection I as -> ->].
  assert (Hc : sem_cast v (typeof (expr_of_lean a)) (fn_return (function_of_lean fl)) m = Some (val_of_lean c)).
  { apply (cast_agree_lean_of_eq p r s m _ _ (cast_eq_float_free p r s m _ _ M C)).
    rewrite <- typeOf_of_lean, returnType_of_lean. exact Cs. }
  destruct (free_lean p r ge locals e s s' m Lc Sz M F) as (m' & Fr & M').
  split; [reflexivity|]. cbn [stmt_of_lean option_of_lean] in Es. subst st.
  eexists; split; [eapply step_return_1; [apply (proj1 (eval_value_sound ge e le m _)); exact V | exact Hc | exact Fr] |].
  exact (conj (eq_sym (val_to_of c)) (conj (cont_match_call_cont p r kl k Kc) M')).
Qed.

(** * [local_sizes_agree] along CompCert executions

    [state_sizes] is an invariant of CompCert's states: [local_sizes_agree]
    at the local environment of the current function and of every
    [Kcall] frame of the continuation, and [decl_sizes_agree] at the
    parameters and variables of an internal function at [Callstate].  Every
    [step1] preserves it when every function [Genv.find_funct] finds
    satisfies [decl_sizes_agree] ([state_sizes_step]), so it holds at every
    state reachable from an initial state ([state_sizes_reachable]), and
    with it the hypothesis [local_sizes_agree] of [free_agree_of_locals],
    [step_return_0_lean], [step_return_1_lean] and [step_skip_call_lean]
    (Statement.v). *)

From compcert Require Smallstep.

(** [local_sizes_agree] at the environment of every [Kcall] frame. *)
Fixpoint cont_sizes p r (ge : genv) (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq _ k1 | Kloop1 _ _ k1 | Kloop2 _ _ k1 | Kswitch k1 => cont_sizes p r ge k1
  | Kcall _ _ e _ k1 => local_sizes_agree p r ge e /\ cont_sizes p r ge k1
  end.

(** [decl_sizes_agree] at the parameters and variables of an internal
    function; [True] at an external one. *)
Definition fundef_sizes p r (ge : genv) (fd : fundef) : Prop :=
  match fd with
  | Internal f => decl_sizes_agree p r ge (fn_params f ++ fn_vars f)
  | External _ _ _ _ => True
  end.

(** The invariant. *)
Definition state_sizes p r (ge : genv) (S : state) : Prop :=
  match S with
  | State _ _ k e _ _ => local_sizes_agree p r ge e /\ cont_sizes p r ge k
  | Callstate fd _ k _ => fundef_sizes p r ge fd /\ cont_sizes p r ge k
  | Returnstate _ k _ => cont_sizes p r ge k
  end.

Lemma cont_sizes_call_cont p r (ge : genv) k : cont_sizes p r ge k -> cont_sizes p r ge (call_cont k).
Proof. induction k; cbn [call_cont cont_sizes]; tauto. Qed.

Scheme statement_ind_sizes := Induction for statement Sort Prop
  with labeled_statements_ind_sizes := Induction for labeled_statements Sort Prop.
Combined Scheme statement_labeled_mutind_sizes from statement_ind_sizes, labeled_statements_ind_sizes.

(** [find_label] extends its continuation by [Kseq], [Kloop1], [Kloop2]
    and [Kswitch] only, so it preserves [cont_sizes]. *)
Lemma find_label_sizes p r (ge : genv) lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') -> cont_sizes p r ge k -> cont_sizes p r ge k') /\
  (forall l k s' k', find_label_ls lbl l k = Some (s', k') -> cont_sizes p r ge k -> cont_sizes p r ge k').
Proof.
  apply statement_labeled_mutind_sizes; intros; cbn [find_label find_label_ls] in *; try discriminate.
  - destruct (find_label lbl s (Kseq s0 k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E H2).
    + exact (H0 _ _ _ H1 H2).
  - destruct (find_label lbl s k) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E H2).
    + exact (H0 _ _ _ H1 H2).
  - destruct (find_label lbl s (Kloop1 s s0 k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E H2).
    + exact (H0 _ _ _ H1 H2).
  - exact (H _ _ _ H0 H1).
  - destruct (ident_eq lbl l) as [_|_].
    + injection H0 as <- <-. exact H1.
    + exact (H _ _ _ H0 H1).
  - destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E H2).
    + exact (H0 _ _ _ H1 H2).
Qed.

(** Every [step1] preserves [state_sizes], when every function that
    [Genv.find_funct] finds satisfies [fundef_sizes]. *)
Theorem state_sizes_step p r (ge : genv) S t S' :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_sizes p r ge fd) ->
  step1 ge S t S' -> state_sizes p r ge S -> state_sizes p r ge S'.
Proof.
  intros Fd H Z. destruct H; cbn [state_sizes cont_sizes] in Z |- *; try tauto;
    try exact (cont_sizes_call_cont p r ge _ (proj2 Z)).
  - (* step_call *) exact (conj (Fd _ _ H2) Z).
  - (* step_goto *)
    exact (conj (proj1 Z) (proj1 (find_label_sizes p r ge lbl) _ _ _ _ H (cont_sizes_call_cont p r ge k (proj2 Z)))).
  - (* step_internal_function *)
    exact (conj (local_sizes_agree_of_entry p r ge f vargs m e le m1 H (proj1 Z)) (proj2 Z)).
Qed.

(** [state_sizes] holds along [Smallstep.star step1]. *)
Corollary state_sizes_star p r (ge : genv) S t S' :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_sizes p r ge fd) ->
  Smallstep.star step1 ge S t S' -> state_sizes p r ge S -> state_sizes p r ge S'.
Proof.
  intros Fd H. induction H as [S | S1 t1 S2 t2 S3 t12 H1 H2 IH E]; [tauto|].
  intros Z. exact (IH (state_sizes_step p r ge S1 t1 S2 Fd H1 Z)).
Qed.

(** [state_sizes] holds at every initial state of a program whose
    functions satisfy [fundef_sizes]. *)
Lemma state_sizes_initial p r cp S :
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_sizes p r (Clight.globalenv cp) fd) ->
  initial_state cp S -> state_sizes p r (Clight.globalenv cp) S.
Proof.
  intros Fd [b f m0 ge0 _ _ Hf _]. cbn [state_sizes cont_sizes]. split; [|exact I].
  apply (Fd (Vptr b Ptrofs.zero)). rewrite Genv.find_funct_find_funct_ptr. exact Hf.
Qed.

(** At every state reachable by [step1] from an initial state of a
    program whose functions satisfy [fundef_sizes], [local_sizes_agree]
    holds at the current local environment. *)
Theorem state_sizes_reachable p r cp S0 t f st k e le m :
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_sizes p r (Clight.globalenv cp) fd) ->
  initial_state cp S0 -> Smallstep.star step1 (Clight.globalenv cp) S0 t (State f st k e le m) ->
  local_sizes_agree p r (Clight.globalenv cp) e.
Proof.
  intros Fd I H.
  exact (proj1 (state_sizes_star p r _ _ _ _ Fd H (state_sizes_initial p r cp S0 Fd I))).
Qed.

(** [fundef_sizes] holds at every function whose parameters and variables
    have [sized_type] types. *)
Example fundef_sizes_sized p r (ge : genv) fd :
  (forall f, fd = Internal f -> forall id t, In (id, t) (fn_params f ++ fn_vars f) -> sized_type t) ->
  fundef_sizes p r ge fd.
Proof.
  destruct fd as [f|]; cbn [fundef_sizes]; [|exact (fun _ => I)].
  intros S. apply decl_sizes_agree_sized. exact (S f eq_refl).
Qed.

(** * The lookups by block, and the sizes at the definitions of a program

    [findFunctionPointer_match] and [findVariableInfo_match]: the model's
    [findFunctionPointer] and [findVariableInfo] of [Global.ofProgram u]
    are [Genv.find_funct_ptr] and [Genv.find_var_info] of
    [Genv.globalenv p], for every input [u] that translates to [p].
    [state_sizes_reachable_sized]: [local_sizes_agree] at every state
    reachable from an initial state of a program whose internal functions
    declare parameters and variables of [sized_type] types only. *)

(** The function lookup by block: for every input [u] that translates to a
    Clight program [p], the translation of what Lean's
    [findFunctionPointer] of [Global.ofProgram u] finds at the image of a
    block is what [Genv.find_funct_ptr] of [Genv.globalenv p] finds at the
    block. *)
Theorem findFunctionPointer_match u p b :
  program_of_lean u = OK p ->
  option_of_lean fundef_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer
       (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u) (positive_to_lean b)) =
  Genv.find_funct_ptr (Genv.globalenv p) b.
Proof.
  intros P. pose proof (globalenv_defs_match u p P (positive_to_lean b)) as D.
  rewrite positive_of_to in D. unfold Genv.find_funct_ptr, Genv.find_def.
  refine (eq_trans _ (f_equal (fun o : option (globdef fundef type) =>
    match o with Some (Gfun f) => Some f | _ => None end) D)).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition _ (positive_to_lean b))
    as [|[f|gv]]; reflexivity.
Qed.

(** The variable lookup by block: for every input [u] that translates to a
    Clight program [p], the translation of what Lean's [findVariableInfo]
    of [Global.ofProgram u] finds at the image of a block is what
    [Genv.find_var_info] of [Genv.globalenv p] finds at the block. *)
Theorem findVariableInfo_match u p b :
  program_of_lean u = OK p ->
  option_of_lean globvar_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findVariableInfo
       (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u) (positive_to_lean b)) =
  Genv.find_var_info (Genv.globalenv p) b.
Proof.
  intros P. pose proof (globalenv_defs_match u p P (positive_to_lean b)) as D.
  rewrite positive_of_to in D. unfold Genv.find_var_info, Genv.find_def.
  refine (eq_trans _ (f_equal (fun o : option (globdef fundef type) =>
    match o with Some (Gvar v) => Some v | _ => None end) D)).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findVariableInfo.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findDefinition _ (positive_to_lean b))
    as [|[f|gv]]; reflexivity.
Qed.

(** [fundef_sizes] at every function that [Genv.find_funct] finds in
    [Clight.globalenv cp] follows from [fundef_sizes] at every function
    definition of [cp]. *)
Lemma find_funct_sizes p r cp :
  (forall id fd, In (id, Gfun fd) (Ctypes.prog_defs cp) -> fundef_sizes p r (Clight.globalenv cp) fd) ->
  forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_sizes p r (Clight.globalenv cp) fd.
Proof.
  intros H v fd F. apply Genv.find_funct_inversion in F. destruct F as [id I]. exact (H id fd I).
Qed.

(** At every state reachable by [step1] from an initial state of a program
    whose internal functions declare parameters and variables of
    [sized_type] types only, [local_sizes_agree] holds at the current local
    environment. *)
Corollary state_sizes_reachable_sized p r cp S0 t f st k e le m :
  (forall id g, In (id, Gfun (Internal g)) (Ctypes.prog_defs cp) ->
     forall x ty, In (x, ty) (fn_params g ++ fn_vars g) -> sized_type ty) ->
  initial_state cp S0 -> Smallstep.star step1 (Clight.globalenv cp) S0 t (State f st k e le m) ->
  local_sizes_agree p r (Clight.globalenv cp) e.
Proof.
  intros Z. apply state_sizes_reachable. apply find_funct_sizes.
  intros id fd I. apply fundef_sizes_sized. intros g ->. exact (Z id g I).
Qed.

(** * [Sswitch]

    [select_switch_lean]: Lean's [selectSwitch] is [select_switch], through
    [select_switch_case_lean] and [select_switch_default_lean].
    [step_switch_match]: from CompCert to Lean, the step [step_switch] on
    a discriminant in [s5_fragment] gives Lean's [switch] step to a related
    state.  [step_switch_lean]: from Lean to CompCert, every Lean [Step]
    from [switch a sl] with [a] in [s5_fragment] is silent, and CompCert
    steps by [step_switch] to a related state; [switch_inv] is its [SProp]
    inversion.  Both under [symbols_match], [fields_match] and [sizes_agree]. *)

Local Abbreviation LSelectCase := L.LeanCodegen_CompCert_V318_ClightSemantics_selectSwitchCase.
Local Abbreviation LSelectDefault := L.LeanCodegen_CompCert_V318_ClightSemantics_selectSwitchDefault.
Local Abbreviation LSelect := L.LeanCodegen_CompCert_V318_ClightSemantics_selectSwitch.
Local Abbreviation LSeqLabeled := L.LeanCodegen_CompCert_V318_ClightSemantics_sequenceOfLabeledStatements.
Local Abbreviation LSwitchArg p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_switchArgument (CM p r)).

(** [selectSwitchDefault] is [select_switch_default]. *)
Lemma select_switch_default_lean : forall l,
  labeled_of_lean (LSelectDefault l) = select_switch_default (labeled_of_lean l).
Proof.
  fix IH 1. intros [| [|v] b t].
  - reflexivity.
  - reflexivity.
  - exact (IH t).
Qed.

(** [selectSwitchCase] is [select_switch_case], at the image of the value. *)
Lemma select_switch_case_lean v : forall l,
  option_of_lean labeled_of_lean (LSelectCase v l) = select_switch_case (Z_of_lean v) (labeled_of_lean l).
Proof.
  fix IH 1. intros [| [|c] b t].
  - reflexivity.
  - exact (IH t).
  - change (LSelectCase v (L.LeanCodegen_CompCert_V318_Clight_LabeledStatements_cons (L.Option_some_inst1 _ c) b t))
      with (L.ite _ (Lean.eq c v) (L.Int_instDecidableEq c v)
              (L.Option_some_inst1 _ (L.LeanCodegen_CompCert_V318_Clight_LabeledStatements_cons
                 (L.Option_some_inst1 _ c) b t))
              (LSelectCase v t)).
    rewrite ite_decide. cbn [labeled_of_lean option_of_lean select_switch_case].
    destruct (zeq (Z_of_lean c) (Z_of_lean v)) as [E|N].
    + rewrite (proj2 (decide_eq_true L.Int_instDecidableEq c v)); [reflexivity|].
      rewrite <- (Z_to_of c), <- (Z_to_of v), E. reflexivity.
    + destruct (bool_of_lean (decide (L.Int_instDecidableEq c v))) eqn:D; [|exact (IH t)].
      apply (decide_eq_true L.Int_instDecidableEq) in D. subst c. contradiction.
Qed.

(** [selectSwitch] is [select_switch], at the image of the value. *)
Lemma select_switch_lean v l :
  labeled_of_lean (LSelect v l) = select_switch (Z_of_lean v) (labeled_of_lean l).
Proof.
  unfold select_switch. rewrite <- select_switch_case_lean, <- select_switch_default_lean.
  unfold L.LeanCodegen_CompCert_V318_ClightSemantics_selectSwitch.
  destruct (LSelectCase v l); reflexivity.
Qed.

(** [Sswitch] on a discriminant in [s5_fragment]: the step [step_switch]
    gives Lean's [switch] step. *)
Theorem step_switch_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r) f a sw k e le m v n :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment a ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sswitch a sw) k e le m) ->
  eval_expr ge e le m a v -> sem_switch_arg v (typeof a) = Some n ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f (seq_of_labeled_statement (select_switch n sw)) (Kswitch k) e le m).
Proof.
  intros Sy Fm Sg F (Ef & Es & Kc & Lc & T & M) H Sw.
  destruct sl as [ | l1 l2 | l1 l2 | l1 l2 l3 | l1 l2 l3 l4 | l1 l2 | l1 l2 l3 | l1 l2 | | | l1 | l1 l2
    | l1 l2 | l1 ];
    cbn [stmt_of_lean] in Es; try discriminate Es.
  injection Es as <- <-.
  pose proof (eval_expr_of_lean p r ge e le m locals temps s l1 v T Lc Sy Fm Sg M F H) as D.
  pose proof (switchArgument_match (val_to_lean v) (typeof (expr_of_lean l1))) as W.
  rewrite val_of_to, Sw, <- typeOf_of_lean in W.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_switchArgument (val_to_lean v)
            (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1))
    with (LSwitchArg p r (val_to_lean v) (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1)) in W.
  destruct (LSwitchArg p r (val_to_lean v) (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1)) as [|z] eqn:Z;
    [discriminate W|].
  injection W as <-.
  exists (LExec p r fl (LSeqLabeled (LSelect z l2))
    (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch (CM p r) kl) locals temps s).
  split.
  - apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_switch (CM p r) fe locals temps s
      l1 (val_to_lean v) z fl l2 kl D (L.eq_to_leq _ _ Z)).
  - refine (conj Ef (conj _ (conj Kc (conj Lc (conj T M))))).
    rewrite sequence_of_labeled_lean, select_switch_lean. reflexivity.
Qed.

(** The Lean [Step] from [switch a sl] is silent and goes to the cases
    that [selectSwitch] selects at [switchArgument] of the value
    [eval_value] computes, as a Lean equality in [SProp]. *)
Lemma switch_inv p r fe (ge : genv) e le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_switch a sl) k locals temps sm =>
      temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
      mem_match sm m -> s5_fragment (expr_of_lean a) ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_value ge e le m (expr_of_lean a) with
         | Some v =>
             match LSwitchArg p r (val_to_lean v) (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a) with
             | L.Option_some_inst1 _ n =>
                 Some (LExec p r f (LSeqLabeled (LSelect n sl))
                   (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch (CM p r) k) locals temps sm)
             | L.Option_none_inst1 _ => None
             end
         | None => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T Lc Sy Fm Sg M F. apply L.eq_to_leq.
  match goal with D : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr _ _ _ _ _ _ |- _ =>
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_memory_leq p r ge e le m _ _ _ T Lc Sy Fm
      _ _ D (memory_agree_lean_at_of_mem_match p r ge memory m _ M (s5_fragment_agree_lean p r ge memory m _ Sg M F)))))
      as (v & E1 & <-) end.
  rewrite E1.
  match goal with W : Lean.eq (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_switchArgument _ _ _) _ |- _ =>
    rewrite (L.leq_to_eq _ _ W) end.
  reflexivity.
Qed.

(** From Lean to CompCert at [Sswitch] on [s5_fragment]: under
    [symbols_match], [fields_match] and [sizes_agree], every Lean [Step] is silent, and
    CompCert steps by [step_switch] to a state related to the Lean
    target. *)
Theorem step_switch_lean p r fe (ge : genv) fec fl a sl kl locals temps (s : LMemory p r) S E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment (expr_of_lean a) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_switch a sl) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_switch a sl) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg F M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (switch_inv p r fe ge e le m _ E L' H T Lc Sy Fm Sg Mm F)) as I.
  destruct (eval_value ge e le m (expr_of_lean a)) as [v|] eqn:V; [|discriminate I].
  destruct (LSwitchArg p r (val_to_lean v) (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a)) as [|n] eqn:W;
    [discriminate I|].
  injection I as -> ->.
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  assert (Sw : sem_switch_arg v (typeof (expr_of_lean a)) = Some (Z_of_lean n)).
  { rewrite <- (val_of_to v), <- switchArgument_match, <- typeOf_of_lean. exact (f_equal (option_of_lean Z_of_lean) W). }
  eexists; split.
  - eapply step_switch; [apply (proj1 (eval_value_sound ge e le m _)); exact V | exact Sw].
  - refine (conj eq_refl (conj _ (conj Kc (conj Lc (conj T Mm))))).
    rewrite sequence_of_labeled_lean, select_switch_lean. reflexivity.
Qed.
