(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** One small step of the statements of the Lean model
    ([ClightSemantics.Step] over [Concrete.clightModel]) against CompCert
    3.18's Clight small step [Clight.step] (README.md, lemma S6).

    The Lean model has no big-step statement semantics: [Step] is the
    small-step relation of [Clight.step] (Step.lean), with [Continuation]
    for [cont] and [State] for [state].  This file relates the two
    small-step relations, one step at a time, in the direction from CompCert
    to Lean: a CompCert step from a state related to a Lean state is a Lean
    step to a related state.

    - [cont_match] and [state_match]: the continuations and the states, by
      the statement translation [stmt_of_lean] (Stmt.v), the function
      translations of Function.v, the environment relations [locals_match]
      and [temps_match] (EvalExpr.v), the value translation and [mem_match].
    - [step_set_match], [step_assign_match], [step_ifthenelse_match],
      [step_return_0_match], [step_return_1_match], [step_skip_call_match]:
      the steps of [Sset], [Sassign] under [assign_agree] (Access.v) at
      the type of its left side, [Sifthenelse], [Sreturn] and the [Sskip]
      that returns, on expressions
      of [s5_fragment] (Access.v) and the cast and condition types that
      Scalar.v discharges.
    - [step_match]: every CompCert step from a [State] whose statement is
      [Sskip], [Sset], [Sassign], [Ssequence], [Sifthenelse], [Sloop],
      [Sbreak], [Scontinue], [Sreturn], [Slabel] or [Sgoto] under the
      conditions of [head_fragment], and at [Sassign] under
      [head_assign_agree].  The steps of [Ssequence], [Sloop],
      [Sbreak], [Scontinue], [Slabel], [Sgoto] and of [Sskip] in a [Kseq],
      [Kloop1], [Kloop2] or [Kswitch] need no hypothesis.
    - [find_label_match_mutual]: Lean's [findLabel] and
      [findLabelInLabeled] against CompCert's [find_label] and
      [find_label_ls], at every label and statement and at every pair of
      continuations related by [cont_match]: both find nothing, or both
      find a statement and a continuation, related ([label_match]).
      [step_goto_match]: the step of [Sgoto], with [cont_match_call_cont]
      for the call continuations.
    - The hypothesis left on the returning steps is [free_agree]: Lean's
      [State.freeList] of [blocksOfLocals] and CompCert's [Mem.free_list]
      of [blocks_of_env] both fail or both give related states.
      [freeList_match] proves it for equal lists of ranges
      ([free_agree_of_blocks_match]).  [blocks_order_differs] computes the
      order of [PTree.elements] at the identifiers [1] and [2]: [2], [1];
      [blocksOfLocals] lists the variables by increasing identifier
      ([elementsOrdered]).  The order does not change the freed memory:
      [free_list_permutation] proves, under its one premise [Permutation l1
      l2], that [Mem.free_list] fails on both lists or gives memories with
      the same next block, contents and permissions ([mem_same]), so
      [free_agree] holds at related memories ([mem_match]) when the two
      lists of ranges are permutations ([free_agree_of_permutation]).
      [blocks_permutation] proves that they are under [locals_match] and
      [local_sizes_agree]; [free_agree_of_locals] has the three premises
      [locals_match], [local_sizes_agree] and [mem_match].
    - [step_internal_function_match]: the step from a [Callstate] of an
      internal function at CompCert's [function_entry1] against Lean's
      [internalFunction] at [FunctionEntry1] with the model's [allocator],
      under [decl_sizes_agree] (the sizes of the parameters and variables
      agree) and [assign_agree] at the parameter types.  Its parts are
      [alloc_variables_of_lean], [bind_parameters_of_lean],
      [temps_match_create] and [nodup_of_norepet];
      [local_sizes_agree_of_entry] gives [local_sizes_agree] at the
      environment that [function_entry1] builds.  [decl_sizes_agree_flat]
      and [access_mode_flat] with [assign_agree_of_not_copy] prove both
      hypotheses for parameters and variables of types in [flat_type].
    - [symbols_match], [fields_match] and [sizes_agree] are the hypotheses
      of the expression theorems of Access.v; [symbols_match_of_program]
      (Access.v), [fields_match_of_program] and [sizes_agree_of_program]
      (Layout.v) discharge them at [Clight.globalenv].

    - [step_match] also covers the step from a [Returnstate] to its
      [Kcall] continuation, with no hypothesis.
    - [classifyFunction_agree]: the model's [classifyFunction] is
      [classify_fun] on every type, the pointers to function types
      included.  [step_call_match]: the step of [Scall] whose function
      expression [classify_fun] classifies as a call (a function type or a
      pointer to a function type), in [s5_fragment], with its arguments in
      [args_fragment] ([eval_exprlist_of_lean]), under [funct_match]: the
      function that [Genv.find_funct] finds is the translation of the one
      the model's [findFunction] finds.  [fundefType_of_lean] relates the
      function types.

    Not covered: [Sswitch], sizes at structures and unions, and from Lean
    to CompCert [Sswitch], and [Sset], [Sifthenelse], [Sreturn (Some a)]
    outside [s3_fragment] or on floats.  Call.v: [funct_match], sizes at
    arrays, [Sswitch], and from Lean to CompCert [Scall], entry, and
    [Sassign] and these three on [s5_fragment].  Layout.v: [fields_match],
    the sizes and [assign_agree] at every type at [Clight.globalenv], and
    [step1] in both directions on [step1_fragment].  External.v:
    [Sbuiltin] and the external calls from [Callstate], in both
    directions, under the hypotheses [external_call_lean] and
    [external_call_compcert] on the external function. *)
From Stdlib Require Import ZArith List Permutation.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Ctypes Cop Clight
  Globalenvs Errors Events.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Cop
  Bridge.Memory Bridge.Scalar Bridge.EvalExpr Bridge.Access.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).
Local Abbreviation LCont p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation (CM p r)).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LLocals p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r)).
Local Abbreviation LTemps p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r)).
Local Abbreviation LExec p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing (CM p r)).
Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).
Local Abbreviation LStep p r fe := (L.LeanCodegen_CompCert_V318_ClightSemantics_Step (CM p r) fe).
Local Abbreviation LEmpty p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_emptyTrace (CM p r)).
Local Abbreviation LCallCont p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_callContinuation (CM p r)).

(** * The relations between continuations and states *)

(** The continuations: the same constructors, the statements related by
    [stmt_of_lean], and at a [Kcall] the result temporary, the function and
    the environments of the caller. *)
Fixpoint cont_match p r (k : LCont p r) (k' : cont) {struct k} : Prop :=
  match k, k' with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop _, Kstop => True
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ s k1, Kseq s' k1' =>
      stmt_of_lean s = s' /\ cont_match p r k1 k1'
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ s1 s2 k1, Kloop1 s1' s2' k1' =>
      stmt_of_lean s1 = s1' /\ stmt_of_lean s2 = s2' /\ cont_match p r k1 k1'
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ s1 s2 k1, Kloop2 s1' s2' k1' =>
      stmt_of_lean s1 = s1' /\ stmt_of_lean s2 = s2' /\ cont_match p r k1 k1'
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch _ k1, Kswitch k1' =>
      cont_match p r k1 k1'
  | L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_call _ res f locals temps k1,
    Kcall res' f' e le k1' =>
      option_of_lean positive_of_lean res = res' /\ function_of_lean f = f' /\
      locals_match p r locals e /\ temps_match p r temps le /\ cont_match p r k1 k1'
  | _, _ => False
  end.

(** The states: the same constructor, the function, statement or function
    definition related by the translations of Stmt.v and Function.v, the
    continuations by [cont_match], the environments by [locals_match] and
    [temps_match], the values by [val_to_lean] and the memories by
    [mem_match]. *)
Definition state_match p r (S : LState p r) (S' : state) : Prop :=
  match S, S' with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f s k locals temps sm,
    State f' s' k' e le m =>
      function_of_lean f = f' /\ stmt_of_lean s = s' /\ cont_match p r k k' /\
      locals_match p r locals e /\ temps_match p r temps le /\ mem_match sm m
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling _ fd args k sm, Callstate fd' args' k' m =>
      fundef_of_lean fd = fd' /\ args = list_to_lean val_to_lean args' /\ cont_match p r k k' /\
      mem_match sm m
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning _ v k sm, Returnstate v' k' m =>
      v = val_to_lean v' /\ cont_match p r k k' /\ mem_match sm m
  | _, _ => False
  end.

(** [callContinuation] and [call_cont] preserve [cont_match]. *)
Lemma cont_match_call_cont p r : forall kl k, cont_match p r kl k ->
  cont_match p r (LCallCont p r kl) (call_cont k).
Proof.
  fix IH 1. intros kl k C.
  destruct kl as [| s1 kl | s1 s2 kl | s1 s2 kl | kl | res fl locals temps kl], k as [| s' k | s1' s2' k | s1' s2' k | k | res' f' e le k];
    cbn [cont_match] in C; try contradiction.
  - exact I.
  - exact (IH kl k (proj2 C)).
  - exact (IH kl k (proj2 (proj2 C))).
  - exact (IH kl k (proj2 (proj2 C))).
  - exact (IH kl k C).
  - exact C.
Qed.

(** A continuation related to a call continuation satisfies [IsCall]. *)
Lemma is_call_match p r kl k : cont_match p r kl k -> is_call_cont k ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_IsCall (CM p r) kl.
Proof.
  intros C I.
  destruct kl as [| s1 kl | s1 s2 kl | s1 s2 kl | kl | res fl locals temps kl], k as [| s' k | s1' s2' k | s1' s2' k | k | res' f' e le k];
    cbn [cont_match is_call_cont] in C, I; try destruct C; try destruct I; exact L.True_intro.
Qed.

(** [TempEnvironment.set] and [PTree.set] preserve [temps_match]. *)
Lemma temps_match_set p r temps le x v : temps_match p r temps le ->
  temps_match p r (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment_set (CM p r) temps x (val_to_lean v))
    (PTree.set (positive_of_lean x) v le).
Proof.
  intros T id. unfold L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment_set.
  rewrite ite_decide, decide_positive_eq, positive_of_to.
  destruct (peq id (positive_of_lean x)) as [<-|n]; cbn [proj_sumbool].
  - rewrite PTree.gss. reflexivity.
  - rewrite PTree.gso by exact n. apply T.
Qed.

(** Lean's [boolValue] at a value and type that CompCert's [bool_val] maps to [b]. *)
Lemma boolValue_some p r (s : LMemory p r) m v t b :
  mem_match s m -> classify_bool t <> bool_case_f -> classify_bool t <> bool_case_s ->
  bool_val v t m = Some b ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_boolValue (CM p r) (val_to_lean v) (type_to_lean t) s =
  L.Option_some_inst1 _ (bool_to_lean b).
Proof.
  intros M nf ns E.
  pose proof (boolValue_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    s m (val_to_lean v) t M nf ns) as B.
  rewrite val_of_to, E in B.
  change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue _
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext
       (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p))
    (val_to_lean v) (type_to_lean t) s = L.Option_some_inst1 _ (bool_to_lean b)).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Scalar_boolValue _ _ _ _ _) as [|x];
    cbn [option_of_lean] in B; [discriminate B|].
  injection B as B. rewrite <- B, bool_to_of. reflexivity.
Qed.

(** * Expressions of the Lean statement

    The expression theorems of Access.v on the image [expr_of_lean c] of a
    Lean expression [c], with the Lean derivation over [c] itself. *)

Lemma eval_expr_of_lean p r (ge : genv) e le m (locals : LLocals p r) (temps : LTemps p r)
    (s : LMemory p r) c v :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  mem_match s m -> s5_fragment (expr_of_lean c) -> eval_expr ge e le m (expr_of_lean c) v ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s c (val_to_lean v).
Proof.
  intros T Lc Sy Fm Sg M F H.
  pose proof (eval_expr_mem_match p r ge e le m locals temps s _ v T Lc Sy Fm M
    (s5_fragment_agree p r ge s m _ Sg M F) H) as D.
  exact (match expr_to_of c in (_ = y)
           return L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s y (val_to_lean v)
         with eq_refl => D end).
Qed.

Lemma eval_lvalue_of_lean p r (ge : genv) e le m (locals : LLocals p r) (temps : LTemps p r)
    (s : LMemory p r) c b o bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  mem_match s m -> s5_fragment (expr_of_lean c) -> eval_lvalue ge e le m (expr_of_lean c) b o bf ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s c
    (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf).
Proof.
  intros T Lc Sy Fm Sg M F H.
  pose proof (eval_lvalue_mem_match p r ge e le m locals temps s _ b o bf T Lc Sy Fm M
    (s5_fragment_agree p r ge s m _ Sg M F) H) as D.
  exact (match expr_to_of c in (_ = y)
           return L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s y
             (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf)
         with eq_refl => D end).
Qed.

Lemma typeOf_of_lean c :
  L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf c = type_to_lean (typeof (expr_of_lean c)).
Proof. rewrite <- typeOf_to_lean, expr_to_of. reflexivity. Qed.

Lemma returnType_of_lean fl :
  type_to_lean (fn_return (function_of_lean fl)) = L.LeanCodegen_CompCert_V318_Clight_Function_returnType fl.
Proof. unfold function_of_lean. cbn [fn_return]. apply type_to_of. Qed.

(** Destruct a Lean statement against the CompCert statement [stmt_of_lean]
    maps it to. *)
Ltac lean_stmt sl Es :=
  destruct sl as [ | l1 l2 | l1 l2 | l1 l2 l3 | l1 l2 l3 l4 | l1 l2 | l1 l2 l3 | l1 l2 | | | l1 | l1 l2
    | l1 l2 | l1 ];
  cbn [stmt_of_lean] in Es; try discriminate Es.

(** * The steps that evaluate expressions *)

(** [Sset]: the step [step_set] gives Lean's [setTemp] step. *)
Theorem step_set_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r) f id a k e le m v :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment a ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sset id a) k e le m) ->
  eval_expr ge e le m a v ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f Sskip k e (PTree.set id v le) m).
Proof.
  intros Sy Fm Sg F (Ef & Es & Kc & Lc & T & M) H.
  lean_stmt sl Es. injection Es as <- <-.
  exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals
    (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment_set (CM p r) temps l1 (val_to_lean v)) s).
  split.
  - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_setTemp.
    exact (eval_expr_of_lean p r ge e le m locals temps s l2 v T Lc Sy Fm Sg M F H).
  - exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj (temps_match_set p r temps le l1 v T) M))))).
Qed.

(** [Sassign] under [assign_agree] at the type of the left side (outside
    the by-copy case by [assign_agree_of_not_copy], Access.v; at every type
    at [Clight.globalenv] by [assign_agree_of_program], Layout.v): the step
    [step_assign] gives Lean's [assign] step. *)
Theorem step_assign_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r)
    f a1 a2 k e le m loc ofs bf v2 v m' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment a1 -> s5_fragment a2 ->
  cast_float_free (classify_cast (typeof a2) (typeof a1)) ->
  assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (typeof a1) ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sassign a1 a2) k e le m) ->
  eval_lvalue ge e le m a1 loc ofs bf -> eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc ge (typeof a1) m loc ofs bf v m' ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f Sskip k e le m').
Proof.
  intros Sy Fm Sg F1 F2 C NC (Ef & Es & Kc & Lc & T & M) H1 H2 Hc Ha.
  lean_stmt sl Es. injection Es as <- <-.
  destruct (proj2 (NC s m loc ofs bf v M) m' Ha) as (s' & As & M').
  exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s').
  split.
  - apply box.
    assert (Cv : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v2)
                   (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l2)
                   (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1) s = L.Option_some_inst1 _ (val_to_lean v)).
    { rewrite !typeOf_of_lean. exact (cast_agree_float_free p r s m _ _ M C v2 v Hc). }
    assert (E : L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation
                  (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
                  (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1) s (positive_to_lean loc) (ofs_to_lean ofs)
                  (bitfield_to_lean bf) (val_to_lean v) = L.Option_some_inst1 _ s').
    { rewrite typeOf_of_lean. exact As. }
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_assign (CM p r) fe locals temps s l1
      (positive_to_lean loc) (ofs_to_lean ofs) (bitfield_to_lean bf) l2 (val_to_lean v2) (val_to_lean v) s' fl kl
      (eval_lvalue_of_lean p r ge e le m locals temps s l1 loc ofs bf T Lc Sy Fm Sg M F1 H1)
      (eval_expr_of_lean p r ge e le m locals temps s l2 v2 T Lc Sy Fm Sg M F2 H2)
      (L.eq_to_leq _ _ Cv) (L.eq_to_leq _ _ E)).
  - exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M'))))).
Qed.

(** [Sifthenelse] on a condition whose type [classify_bool] does not
    classify as a float: the step [step_ifthenelse] gives Lean's
    [ifThenElse] step. *)
Theorem step_ifthenelse_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r)
    f a s1 s2 k e le m v1 b :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment a ->
  classify_bool (typeof a) <> bool_case_f -> classify_bool (typeof a) <> bool_case_s ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sifthenelse a s1 s2) k e le m) ->
  eval_expr ge e le m a v1 -> bool_val v1 (typeof a) m = Some b ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f (if b then s1 else s2) k e le m).
Proof.
  intros Sy Fm Sg F nf ns (Ef & Es & Kc & Lc & T & M) H B.
  lean_stmt sl Es. injection Es as <- <- <-.
  pose proof (eval_expr_of_lean p r ge e le m locals temps s l1 v1 T Lc Sy Fm Sg M F H) as D.
  assert (Bv : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_boolValue (CM p r) (val_to_lean v1)
                 (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l1) s = L.Option_some_inst1 _ (bool_to_lean b)).
  { rewrite typeOf_of_lean. exact (boolValue_some p r s m v1 _ b M nf ns B). }
  destruct b.
  - exists (LExec p r fl l2 kl locals temps s). split.
    + apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_ifThenElse (CM p r) fe locals temps s
        l1 (val_to_lean v1) (bool_to_lean true) fl l2 l3 kl D (L.eq_to_leq _ _ Bv)).
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - exists (LExec p r fl l3 kl locals temps s). split.
    + apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_ifThenElse (CM p r) fe locals temps s
        l1 (val_to_lean v1) (bool_to_lean false) fl l2 l3 kl D (L.eq_to_leq _ _ Bv)).
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
Qed.

(** * The steps that free the local variables *)

(** The hypothesis of the returning steps: Lean's [State.freeList] of the
    ranges [blocksOfLocals] lists and CompCert's [Mem.free_list] of
    [blocks_of_env] both fail, or both give related states. *)
Definition free_agree p r (ge : genv) (locals : LLocals p r) (e : env) (s : LMemory p r) (m : mem) : Prop :=
  option_match mem_match
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList s
       (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals))
    (Mem.free_list m (blocks_of_env ge e)).

Lemma free_some p r (ge : genv) locals e (s : LMemory p r) m m' :
  free_agree p r ge locals e s m -> Mem.free_list m (blocks_of_env ge e) = Some m' ->
  exists s' : LMemory p r,
    L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList s
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals) =
    L.Option_some_inst1 _ s' /\ mem_match s' m'.
Proof.
  unfold free_agree. intros A E. rewrite E in A.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList _ _) as [|s']; [contradiction|].
  exists s'. split; [reflexivity | exact A].
Qed.

(** [Sreturn None]: the step [step_return_0] gives Lean's [returnNone] step. *)
Theorem step_return_0_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r) f k e le m m' :
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sreturn None) k e le m) ->
  free_agree p r ge locals e s m -> Mem.free_list m (blocks_of_env ge e) = Some m' ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (Returnstate Vundef (call_cont k) m').
Proof.
  intros (Ef & Es & Kc & Lc & T & M) A Fr.
  lean_stmt sl Es. destruct l1 as [|c]; cbn [option_of_lean] in Es; [|discriminate Es].
  destruct (free_some p r ge locals e s m m' A Fr) as (s' & E & M').
  exists (LReturning p r (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_undefined (CM p r)) (LCallCont p r kl) s').
  split.
  - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_returnNone. exact (L.eq_to_leq _ _ E).
  - exact (conj eq_refl (conj (cont_match_call_cont p r kl k Kc) M')).
Qed.

(** [Sreturn (Some a)] when the cast to the return type is one Scalar.v
    discharges: the step [step_return_1] gives Lean's [returnSome] step. *)
Theorem step_return_1_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r) f a k e le m v v' m' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> s5_fragment a ->
  cast_float_free (classify_cast (typeof a) (fn_return f)) ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sreturn (Some a)) k e le m) ->
  free_agree p r ge locals e s m ->
  eval_expr ge e le m a v -> sem_cast v (typeof a) (fn_return f) m = Some v' ->
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (Returnstate v' (call_cont k) m').
Proof.
  intros Sy Fm Sg F C (Ef & Es & Kc & Lc & T & M) A H Hc Fr.
  lean_stmt sl Es. destruct l1 as [|c]; cbn [option_of_lean] in Es; [discriminate Es|].
  injection Es as <-. subst f.
  destruct (free_some p r ge locals e s m m' A Fr) as (s' & E & M').
  assert (Cv : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v)
                 (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf c)
                 (L.LeanCodegen_CompCert_V318_Clight_Function_returnType fl) s =
               L.Option_some_inst1 _ (val_to_lean v')).
  { rewrite typeOf_of_lean, <- returnType_of_lean. exact (cast_agree_float_free p r s m _ _ M C v v' Hc). }
  exists (LReturning p r (val_to_lean v') (LCallCont p r kl) s').
  split.
  - apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_returnSome (CM p r) fe locals temps s c
      (val_to_lean v) (val_to_lean v') s' fl kl
      (eval_expr_of_lean p r ge e le m locals temps s c v T Lc Sy Fm Sg M F H) (L.eq_to_leq _ _ Cv) (L.eq_to_leq _ _ E)).
  - exact (conj eq_refl (conj (cont_match_call_cont p r kl k Kc) M')).
Qed.

(** [Sskip] in a call continuation: the step [step_skip_call] gives Lean's
    [skipCall] step. *)
Theorem step_skip_call_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r) f k e le m m' :
  state_match p r (LExec p r fl sl kl locals temps s) (State f Sskip k e le m) ->
  free_agree p r ge locals e s m -> is_call_cont k -> Mem.free_list m (blocks_of_env ge e) = Some m' ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (Returnstate Vundef k m').
Proof.
  intros (Ef & Es & Kc & Lc & T & M) A Ic Fr.
  lean_stmt sl Es.
  destruct (free_some p r ge locals e s m m' A Fr) as (s' & E & M').
  exists (LReturning p r (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_undefined (CM p r)) kl s').
  split.
  - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_skipCall.
    + exact (is_call_match p r kl k Kc Ic).
    + exact (L.eq_to_leq _ _ E).
  - exact (conj eq_refl (conj Kc M')).
Qed.

(** * Calls

    [step_call] for a function designator that [classify_fun] classifies
    as a call: a function type or a pointer to a function type.  The
    model's [classifyFunction] (Concrete/Model.lean,
    [classifyFunctionType]) is [classify_fun] on every type. *)

(** The model's [classifyFunction] and CompCert's [classify_fun] on every
    type: [fun_case_f targs tres cc] is [some (targs, tres, cc)] and
    [fun_default] is [none]. *)
Theorem classifyFunction_agree p r (t : type) :
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_classifyFunction (CM p r) (type_to_lean t) =
  match classify_fun t with
  | fun_case_f targs tres cc =>
      L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ (typelist_to_lean targs)
        (L.Prod_mk_inst3 _ _ (type_to_lean tres) (cc_to_lean cc)))
  | fun_default => L.Option_none_inst1 _
  end.
Proof. destruct t; try match goal with t' : type |- _ => destruct t' end; split_types; reflexivity. Qed.

(** The arguments of a call: each in [s5_fragment], each cast to its
    parameter type outside the float conversions, as many arguments as types. *)
Fixpoint args_fragment (al : list expr) (tl : list type) : Prop :=
  match al, tl with
  | nil, nil => True
  | a :: al', t :: tl' => s5_fragment a /\ cast_float_free (classify_cast (typeof a) t) /\ args_fragment al' tl'
  | _, _ => False
  end.

(** [eval_exprlist] on the image of a Lean argument list in
    [args_fragment] gives Lean's [EvalExprList] at the translated types and
    values. *)
Lemma eval_exprlist_of_lean p r (ge : genv) e le m (locals : LLocals p r) (temps : LTemps p r)
    (s : LMemory p r) :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge ->
  mem_match s m -> forall cl tl vl, args_fragment (list_of_lean expr_of_lean cl) tl ->
  eval_exprlist ge e le m (list_of_lean expr_of_lean cl) tl vl ->
  Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExprList (CM p r) locals temps s cl
    (typelist_to_lean tl) (list_to_lean val_to_lean vl)).
Proof.
  intros T Lc Sy Fm Sg M. induction cl as [|c cl IH]; intros tl vl F H; cbn [list_of_lean] in F, H.
  - inversion H; subst. apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExprList_nil (CM p r) locals temps s).
  - destruct tl as [|t tl]; cbn [args_fragment] in F; [contradiction|]. destruct F as (Fa & C & Ft).
    inversion H as [|a1 bl ty tyl v1 v2 vl' Ha Hc Ht]; subst.
    destruct (IH tl vl' Ft Ht) as [D].
    assert (Cv : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v1)
                   (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf c) (type_to_lean t) s =
                 L.Option_some_inst1 _ (val_to_lean v2)).
    { rewrite typeOf_of_lean. exact (cast_agree_float_free p r s m _ _ M C v1 v2 Hc). }
    apply box.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExprList_cons (CM p r) locals temps s c
      (val_to_lean v1) (type_to_lean t) (val_to_lean v2) cl (typelist_to_lean tl) (list_to_lean val_to_lean vl')
      (eval_expr_of_lean p r ge e le m locals temps s c v1 T Lc Sy Fm Sg M Fa Ha) (L.eq_to_leq _ _ Cv) D).
Qed.

Lemma params_of_lean (l : L.List_inst1 (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident
                                          L.LeanCodegen_CompCert_V318_Clight_CType)) :
  type_of_params (list_of_lean binding_of_lean l) =
  typelist_of_lean (L.List_map_inst3 _ _ (L.Prod_snd_inst3 _ _) l).
Proof.
  induction l as [|[id t] l IH]; [reflexivity|].
  change (type_of_lean t :: type_of_params (list_of_lean binding_of_lean l) =
          type_of_lean t :: typelist_of_lean (L.List_map_inst3 _ _ (L.Prod_snd_inst3 _ _) l)).
  rewrite IH. reflexivity.
Qed.

(** CompCert's [type_of_fundef] of the translation of a Lean function
    definition is the translation of its [fundefType]. *)
Lemma fundefType_of_lean fdl :
  type_of_fundef (fundef_of_lean fdl) = type_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_fundefType fdl).
Proof.
  destruct fdl as [g|ef args res cc]; [|reflexivity].
  change (Tfunction (type_of_params (list_of_lean binding_of_lean (Bridge.ImportStep.parameters g)))
            (type_of_lean (Bridge.ImportStep.returnType g)) (cc_of_lean (Bridge.ImportStep.callingConvention0 g)) =
          Tfunction (typelist_of_lean (L.List_map_inst3 _ _ (L.Prod_snd_inst3 _ _) (Bridge.ImportStep.parameters g)))
            (type_of_lean (Bridge.ImportStep.returnType g)) (cc_of_lean (Bridge.ImportStep.callingConvention0 g))).
  rewrite params_of_lean. reflexivity.
Qed.

(** The function lookups: every function that [Genv.find_funct] finds at
    a value is the translation of the one the model's [findFunction] finds
    at the translated value. *)
Definition funct_match p r (ge : genv) : Prop :=
  forall v fd, Genv.find_funct ge v = Some fd ->
    exists fdl, L.LeanCodegen_CompCert_V318_ClightSemantics_Model_findFunction (CM p r) (val_to_lean v) =
      L.Option_some_inst1 _ fdl /\ fundef_of_lean fdl = fd.

(** [Scall] of an expression in [s5_fragment] that [classify_fun]
    classifies as a call with the argument types [tyargs] (its type is
    [Tfunction tyargs tyres cconv] or a pointer to it), with its arguments
    in [args_fragment] at [tyargs]: under [funct_match], the step
    [step_call] gives Lean's [call] step to a related [calling] state. *)
Theorem step_call_match p r fe (ge : genv) fl sl kl locals temps (s : LMemory p r)
    f optid a al k e le m tyargs tyres cconv vf vargs fd :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> funct_match p r ge ->
  s5_fragment a -> args_fragment al tyargs ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Scall optid a al) k e le m) ->
  classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  eval_expr ge e le m a vf -> eval_exprlist ge e le m al tyargs vargs ->
  Genv.find_funct ge vf = Some fd -> type_of_fundef fd = Tfunction tyargs tyres cconv ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (Callstate fd vargs (Kcall optid f e le k) m).
Proof.
  intros Sy Fm Sg Fu Fa Fl (Ef & Es & Kc & Lc & T & M) Hcl Hf Hl Hfd Hty.
  lean_stmt sl Es. injection Es as Er Ea Eal. subst optid a al.
  destruct (Fu vf fd Hfd) as (fdl & Ffd & <-).
  destruct (eval_exprlist_of_lean p r ge e le m locals temps s T Lc Sy Fm Sg M l3 tyargs vargs Fl Hl) as [Dl].
  exists (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r) fdl (list_to_lean val_to_lean vargs)
    (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_call _ l1 fl locals temps kl) s).
  split.
  - apply box.
    assert (Cl : L.LeanCodegen_CompCert_V318_ClightSemantics_Model_classifyFunction (CM p r)
                   (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf l2) =
                 L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ (typelist_to_lean tyargs)
                   (L.Prod_mk_inst3 _ _ (type_to_lean tyres) (cc_to_lean cconv)))).
    { rewrite typeOf_of_lean, classifyFunction_agree, Hcl. reflexivity. }
    assert (Ty : L.LeanCodegen_CompCert_V318_ClightSemantics_fundefType fdl =
                 L.LeanCodegen_CompCert_V318_Clight_CType_function (typelist_to_lean tyargs) (type_to_lean tyres)
                   (cc_to_lean cconv)).
    { rewrite fundefType_of_lean in Hty.
      rewrite <- (type_to_of (L.LeanCodegen_CompCert_V318_ClightSemantics_fundefType fdl)), Hty. reflexivity. }
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_call (CM p r) fe _ _ _ locals temps s l2 (val_to_lean vf)
      l3 (list_to_lean val_to_lean vargs) fdl fl l1 kl (L.eq_to_leq _ _ Cl)
      (eval_expr_of_lean p r ge e le m locals temps s l2 vf T Lc Sy Fm Sg M Fa Hf) Dl (L.eq_to_leq _ _ Ffd)
      (L.eq_to_leq _ _ Ty)).
  - exact (conj eq_refl (conj eq_refl (conj (conj eq_refl (conj Ef (conj Lc (conj T Kc)))) M))).
Qed.

(** * The labels *)

Local Abbreviation FL p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_findLabel (CM p r)).
Local Abbreviation FLL p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_findLabelInLabeled (CM p r)).
Local Abbreviation LLabelResult p r :=
  (L.Option_inst1 (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Statement (LCont p r))).

(** The results of [findLabel] and [find_label]: both none, or both some,
    the statements related by [stmt_of_lean] and the continuations by
    [cont_match]. *)
Definition label_match p r (x : LLabelResult p r) (y : option (statement * cont)) : Prop :=
  match x, y with
  | L.Option_none_inst1 _, None => True
  | L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ s k), Some (s', k') => stmt_of_lean s = s' /\ cont_match p r k k'
  | _, _ => False
  end.

Lemma label_match_or p r x y x2 y2 : label_match p r x y -> label_match p r x2 y2 ->
  label_match p r
    (match x with L.Option_some_inst1 _ v => L.Option_some_inst1 _ v | L.Option_none_inst1 _ => x2 end)
    (match y with Some sk => Some sk | None => y2 end).
Proof. destruct x as [|[s k]], y as [[s' k']|]; cbn; tauto. Qed.

(** [sequenceOfLabeledStatements] is [seq_of_labeled_statement]. *)
Lemma sequence_of_labeled_lean : forall t,
  stmt_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_sequenceOfLabeledStatements t) =
  seq_of_labeled_statement (labeled_of_lean t).
Proof.
  fix IH 1. intros [| v b t].
  - reflexivity.
  - exact (f_equal (Ssequence (stmt_of_lean b)) (IH t)).
Qed.

(** The search of a label: Lean's [findLabel] and [findLabelInLabeled]
    against CompCert's [find_label] and [find_label_ls], at every label,
    statement and pair of continuations related by [cont_match]. *)
Theorem find_label_match_mutual p r lbl :
  (forall s kl k, cont_match p r kl k ->
     label_match p r (FL p r lbl s kl) (find_label (positive_of_lean lbl) (stmt_of_lean s) k)) /\
  (forall l kl k, cont_match p r kl k ->
     label_match p r (FLL p r lbl l kl) (find_label_ls (positive_of_lean lbl) (labeled_of_lean l) k)).
Proof.
  apply lean_statement_mutind.
  - (* skip *) intros kl k C. exact I.
  - (* assign *) intros l1 l2 kl k C. exact I.
  - (* setTemp *) intros x v kl k C. exact I.
  - (* call *) intros o f args kl k C. exact I.
  - (* builtin *) intros o ef tys args kl k C. exact I.
  - (* sequence *) intros a IHa b IHb kl k C. cbn [stmt_of_lean find_label].
    exact (label_match_or p r _ _ _ _ (IHa (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ b kl) (Kseq (stmt_of_lean b) k) (conj eq_refl C)) (IHb kl k C)).
  - (* ifThenElse *) intros c a IHa b IHb kl k C. cbn [stmt_of_lean find_label].
    exact (label_match_or p r _ _ _ _ (IHa kl k C) (IHb kl k C)).
  - (* loop *) intros a IHa b IHb kl k C. cbn [stmt_of_lean find_label].
    exact (label_match_or p r _ _ _ _ (IHa (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ a b kl) (Kloop1 (stmt_of_lean a) (stmt_of_lean b) k) (conj eq_refl (conj eq_refl C)))
      (IHb (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ a b kl) (Kloop2 (stmt_of_lean a) (stmt_of_lean b) k) (conj eq_refl (conj eq_refl C)))).
  - (* break *) intros kl k C. exact I.
  - (* continue *) intros kl k C. exact I.
  - (* return *) intros v kl k C. exact I.
  - (* switch *) intros v l IH kl k C. cbn [stmt_of_lean find_label].
    exact (IH (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch _ kl) (Kswitch k) C).
  - (* label *) intros x b IH kl k C. cbn [stmt_of_lean find_label].
    change (label_match p r
      (L.ite _ _ (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive x lbl)
         (L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ b kl)) (FL p r lbl b kl))
      (if ident_eq (positive_of_lean lbl) (positive_of_lean x) then Some (stmt_of_lean b, k)
       else find_label (positive_of_lean lbl) (stmt_of_lean b) k)).
    rewrite ite_decide, decide_positive_eq.
    destruct (peq (positive_of_lean x) (positive_of_lean lbl)) as [E|N];
      destruct (ident_eq (positive_of_lean lbl) (positive_of_lean x)) as [E'|N']; cbn.
    + exact (conj eq_refl C).
    + congruence.
    + congruence.
    + exact (IH kl k C).
  - (* goto *) intros x kl k C. exact I.
  - (* nil *) intros kl k C. exact I.
  - (* cons *) intros v b IHb t IHt kl k C. cbn [labeled_of_lean find_label_ls].
    exact (label_match_or p r _ _ _ _
      (IHb (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ (L.LeanCodegen_CompCert_V318_ClightSemantics_sequenceOfLabeledStatements t) kl)
        (Kseq (seq_of_labeled_statement (labeled_of_lean t)) k) (conj (sequence_of_labeled_lean t) C))
      (IHt kl k C)).
Qed.

(** [Sgoto]: the step [step_goto] gives Lean's [goto] step to a related
    state. *)
Theorem step_goto_match p r fe fl sl kl locals temps (s : LMemory p r) f lbl k e le m s' k' :
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sgoto lbl) k e le m) ->
  find_label lbl f.(fn_body) (call_cont k) = Some (s', k') ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f s' k' e le m).
Proof.
  intros (Ef & Es & Kc & Lc & T & M) F.
  lean_stmt sl Es. injection Es as <-. subst f.
  pose proof (proj1 (find_label_match_mutual p r l1) (L.body fl) _ _ (cont_match_call_cont p r kl k Kc)) as R.
  change (fn_body (function_of_lean fl)) with (stmt_of_lean (L.body fl)) in F. rewrite F in R.
  destruct (FL p r l1 (L.body fl) (LCallCont p r kl)) as [|[ls lk]] eqn:Fl; cbn in R; [contradiction |].
  destruct R as [<- R].
  exists (LExec p r fl ls lk locals temps s). split.
  - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_goto. exact (L.eq_to_leq _ _ Fl).
  - exact (conj eq_refl (conj eq_refl (conj R (conj Lc (conj T M))))).
Qed.

(** * One step from a statement of the fragment *)

(** The statements at the head of a state that [step_match] covers, with the
    conditions of their theorems on the expressions and types. *)
Definition head_fragment (f : function) (st : statement) : Prop :=
  match st with
  | Sskip | Ssequence _ _ | Sloop _ _ | Sbreak | Scontinue | Sreturn None | Slabel _ _ | Sgoto _ => True
  | Sset _ a => s5_fragment a
  | Sassign a1 a2 =>
      s5_fragment a1 /\ s5_fragment a2 /\ cast_float_free (classify_cast (typeof a2) (typeof a1))
  | Sifthenelse a _ _ =>
      s5_fragment a /\ classify_bool (typeof a) <> bool_case_f /\ classify_bool (typeof a) <> bool_case_s
  | Sreturn (Some a) => s5_fragment a /\ cast_float_free (classify_cast (typeof a) (fn_return f))
  | _ => False
  end.

(** The condition of [step_assign_match] on the memory at the head
    statement: at [Sassign a1 a2], [assign_agree] at the type of [a1]
    (Access.v); [True] at the other statements. *)
Definition head_assign_agree p (ge : genv) (st : statement) : Prop :=
  match st with
  | Sassign a1 _ => assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (typeof a1)
  | _ => True
  end.

(** A Lean state and a CompCert [State] whose statement is in
    [head_fragment] and satisfies [head_assign_agree], with [free_agree]
    at their local variables and memories, or a returning Lean state and a
    CompCert [Returnstate]. *)
Definition step_fragment p r (ge : genv) (S : LState p r) (S' : state) : Prop :=
  match S, S' with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ _ _ _ locals _ sm, State f st _ e _ m =>
      head_fragment f st /\ head_assign_agree p ge st /\ free_agree p r ge locals e sm m
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning _ _ _ _, Returnstate _ _ _ => True
  | _, _ => False
  end.

(** Destruct a Lean continuation against the CompCert one [cont_match]
    relates it to. *)
Ltac lean_cont kl Kc :=
  destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl' lc tp kl]; cbn [cont_match] in Kc;
    try contradiction.

(** One step: for every CompCert [step] (at every function-entry relation)
    from a [State] related to a Lean state, with its statement in
    [head_fragment] and [head_assign_agree], and [free_agree] at its local
    variables, or from a
    [Returnstate] related to a Lean state, the trace is [E0] and Lean's
    [Step] (at every function entry) goes from the Lean state, with the
    empty trace, to a state related to the CompCert one. *)
Theorem step_match p r fe (ge : genv) fe' (S : LState p r) S' t S'' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> state_match p r S S' -> step_fragment p r ge S S' ->
  step ge fe' S' t S'' ->
  t = E0 /\ exists L', Box (LStep p r fe S (LEmpty p r) L') /\ state_match p r L' S''.
Proof.
  intros Sy Fm Sg SM SF H.
  destruct S as [fl sl kl locals temps s | fd args kl s | v kl s], S' as [f st k e le m | fd' args' k m | v' k m];
    cbn [step_fragment] in SF; try contradiction.
  2: { (* step_returnstate *) inversion H; subst; split; [reflexivity |].
    destruct SM as (Ev & Kc & M). lean_cont kl Kc. destruct Kc as (Er & Ef & Lc & T & Kc). subst.
    exists (LExec p r fl' L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl lc
      (L.LeanCodegen_CompCert_V318_ClightSemantics_setOptionalTemp (CM p r) res (val_to_lean v') tp) s).
    split.
    - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_returnState.
    - refine (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj _ M))))).
      destruct res as [|x]; [exact T | exact (temps_match_set p r tp le x v' T)]. }
  destruct SF as (HF & AA & A).
  inversion H; subst; cbn [head_fragment] in HF; try contradiction; split; try reflexivity.
  - (* step_assign *) destruct HF as (F1 & F2 & C).
    eapply step_assign_match; [exact Sy | exact Fm | exact Sg | exact F1 | exact F2 | exact C | exact AA | exact SM
      | eassumption ..].
  - (* step_set *) eapply step_set_match; eassumption.
  - (* step_seq *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. injection Es as <- <-.
    exists (LExec p r fl l1 (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ l2 kl)
      locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_sequence.
    + exact (conj Ef (conj eq_refl (conj (conj eq_refl Kc) (conj Lc (conj T M))))).
  - (* step_skip_seq *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as [<- Kc].
    exists (LExec p r fl ls kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_skipSequence.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_continue_seq *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as [<- Kc].
    exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_continue kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_continueSequence.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_break_seq *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as [<- Kc].
    exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_break kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_breakSequence.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_ifthenelse *) destruct HF as (F & nf & ns). eapply step_ifthenelse_match; eassumption.
  - (* step_loop *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. injection Es as <- <-.
    exists (LExec p r fl l1 (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ l1 l2 kl)
      locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_loop.
    + exact (conj Ef (conj eq_refl (conj (conj eq_refl (conj eq_refl Kc)) (conj Lc (conj T M))))).
  - (* step_skip_or_continue_loop1 *) destruct SM as (Ef & Es & Kc & Lc & T & M).
    match goal with D : _ = Sskip \/ _ = Scontinue |- _ => destruct D as [-> | ->] end;
      lean_stmt sl Es; lean_cont kl Kc; destruct Kc as (<- & <- & Kc);
      exists (LExec p r fl b2 (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ b1 b2 kl)
        locals temps s); split;
      try exact (conj Ef (conj eq_refl (conj (conj eq_refl (conj eq_refl Kc)) (conj Lc (conj T M))))).
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_skipLoopBody.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_continueLoopBody.
  - (* step_break_loop1 *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as (_ & _ & Kc).
    exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_breakLoopBody.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_skip_loop2 *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as (<- & <- & Kc).
    exists (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_loop b1 b2) kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_skipLoopIncrement.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_break_loop2 *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    destruct Kc as (_ & _ & Kc).
    exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_breakLoopIncrement.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_return_0 *) eapply step_return_0_match; eassumption.
  - (* step_return_1 *) destruct HF as (F & C). eapply step_return_1_match; eassumption.
  - (* step_skip_call *) eapply step_skip_call_match; eassumption.
  - (* step_skip_break_switch *) destruct SM as (Ef & Es & Kc & Lc & T & M).
    match goal with D : _ = Sskip \/ _ = Sbreak |- _ => destruct D as [-> | ->] end;
      lean_stmt sl Es; lean_cont kl Kc;
      exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s); split;
      try exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_skipSwitch.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_breakSwitch.
  - (* step_continue_switch *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. lean_cont kl Kc.
    exists (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_continue kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_continueSwitch.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_label *) destruct SM as (Ef & Es & Kc & Lc & T & M). lean_stmt sl Es. injection Es as _ <-.
    exists (LExec p r fl l2 kl locals temps s). split.
    + apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_label.
    + exact (conj Ef (conj eq_refl (conj Kc (conj Lc (conj T M))))).
  - (* step_goto *) eapply step_goto_match; eassumption.
Qed.

(** * The free lists *)

Local Abbreviation LRange :=
  (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Concrete_Block (L.Prod_inst3 L.Int L.Int)).

(** A Lean range, as the triple of [Mem.free_list]. *)
Definition range_of_lean (x : LRange) : block * Z * Z :=
  match x with
  | L.Prod_mk_inst3 _ _ b y => match y with L.Prod_mk_inst3 _ _ lo hi => (positive_of_lean b, Z_of_lean lo, Z_of_lean hi) end
  end.

(** [State.freeList] and [Mem.free_list] on the same ranges: both fail, or
    both succeed with related states. *)
Theorem freeList_match : forall (l : L.List_inst1 LRange) s m, mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList s l)
    (Mem.free_list m (list_of_lean range_of_lean l)).
Proof.
  fix IH 1. intros [|x l] s m M.
  - exact M.
  - destruct x as [b [lo hi]].
    change (option_match mem_match
      (match L.LeanCodegen_CompCert_V318_Concrete_Memory_State_free s b lo hi with
       | L.Option_none_inst1 _ => L.Option_none_inst1 _
       | L.Option_some_inst1 _ s1 => L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList s1 l
       end)
      (match Mem.free m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi) with
       | None => None
       | Some m1 => Mem.free_list m1 (list_of_lean range_of_lean l)
       end)).
    pose proof (free_match s m b lo hi M) as F.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_free s b lo hi) as [|s1];
      destruct (Mem.free m _ _ _) as [m1|]; cbn [option_match] in F |- *; try contradiction.
    + exact I.
    + exact (IH l s1 m1 F).
Qed.

(** The ranges of the local variables are the same list on both sides. *)
Definition blocks_match p r (ge : genv) (locals : LLocals p r) (e : env) : Prop :=
  list_of_lean range_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals) =
  blocks_of_env ge e.

(** [blocks_match] and related memories give [free_agree]. *)
Theorem free_agree_of_blocks_match p r (ge : genv) locals e (s : LMemory p r) m :
  blocks_match p r ge locals e -> mem_match s m -> free_agree p r ge locals e s m.
Proof. intros B M. unfold free_agree. rewrite <- B. exact (freeList_match _ s m M). Qed.

(** [PTree.elements], and so [blocks_of_env], lists the identifiers [1]
    and [2] in the order [2], [1].  [blocksOfLocals] lists the elements of a
    Lean local environment by increasing identifier ([elementsOrdered]). *)
Example blocks_order_differs :
  map fst (PTree.elements (PTree.set 2%positive tt (PTree.set 1%positive tt (PTree.empty unit)))) =
  2%positive :: 1%positive :: nil.
Proof. reflexivity. Qed.

(** ** Freeing in another order

    [Mem.free] of two ranges commutes up to [mem_same]: in both orders the
    frees succeed exactly when both ranges are [Freeable] and do not
    overlap.  [Mem.free_list] of two permutations of a list of ranges then
    gives memories with the same next block, contents and permissions. *)

(** Two memories with the same next block, contents and permissions. *)
Definition mem_same (m1 m2 : mem) : Prop :=
  Mem.nextblock m1 = Mem.nextblock m2 /\
  (forall b, PMap.get b (Mem.mem_contents m1) = PMap.get b (Mem.mem_contents m2)) /\
  (forall b ofs k, PMap.get b (Mem.mem_access m1) ofs k = PMap.get b (Mem.mem_access m2) ofs k).

Lemma mem_same_refl m : mem_same m m.
Proof. split; [reflexivity | split; reflexivity]. Qed.

Lemma mem_same_sym m1 m2 : mem_same m1 m2 -> mem_same m2 m1.
Proof. intros (N & C & A). split; [|split]; intros; symmetry; auto. Qed.

Lemma mem_same_trans m1 m2 m3 : mem_same m1 m2 -> mem_same m2 m3 -> mem_same m1 m3.
Proof.
  intros (N1 & C1 & A1) (N2 & C2 & A2). split; [|split]; intros; [congruence | rewrite C1; auto | rewrite A1; auto].
Qed.

Lemma option_same_sym (x y : option mem) : option_rel mem_same x y -> option_rel mem_same y x.
Proof. intros []; constructor. apply mem_same_sym; assumption. Qed.

Lemma option_same_trans (x y z : option mem) :
  option_rel mem_same x y -> option_rel mem_same y z -> option_rel mem_same x z.
Proof.
  intros H1 H2. destruct H1 as [|a b R1]; inversion H2; subst; constructor. eapply mem_same_trans; eauto.
Qed.

(** The permissions after [Mem.free]. *)
Lemma free_access m b lo hi m' : Mem.free m b lo hi = Some m' ->
  Mem.nextblock m' = Mem.nextblock m /\ Mem.mem_contents m' = Mem.mem_contents m /\
  forall b' ofs k, PMap.get b' (Mem.mem_access m') ofs k =
    if peq b' b then (if zle lo ofs && zlt ofs hi then None else PMap.get b' (Mem.mem_access m) ofs k)
    else PMap.get b' (Mem.mem_access m) ofs k.
Proof.
  intros F. rewrite (Mem.free_result _ _ _ _ _ F). unfold Mem.unchecked_free; cbn.
  split; [reflexivity | split; [reflexivity|]]. intros b' ofs k. rewrite PMap.gsspec.
  destruct (peq b' b); [subst|]; reflexivity.
Qed.

(** [Mem.free] on memories with the same permissions. *)
Lemma free_same m1 m2 b lo hi : mem_same m1 m2 ->
  option_rel mem_same (Mem.free m1 b lo hi) (Mem.free m2 b lo hi).
Proof.
  intros S. assert (P : forall ofs k p, Mem.perm m1 b ofs k p <-> Mem.perm m2 b ofs k p).
  { intros. unfold Mem.perm. destruct S as (_ & _ & A). rewrite A. tauto. }
  destruct (Mem.free m1 b lo hi) as [m1'|] eqn:F1; destruct (Mem.free m2 b lo hi) as [m2'|] eqn:F2.
  - constructor. destruct (free_access _ _ _ _ _ F1) as (N1 & C1 & A1).
    destruct (free_access _ _ _ _ _ F2) as (N2 & C2 & A2). destruct S as (N & C & A).
    split; [|split].
    + congruence.
    + intros b'. rewrite C1, C2. apply C.
    + intros b' ofs k. rewrite A1, A2, A. reflexivity.
  - exfalso. apply Mem.free_range_perm in F1.
    destruct (Mem.range_perm_free m2 b lo hi) as [m2' F2']; [|congruence].
    intros ofs R. apply P. apply F1. exact R.
  - exfalso. apply Mem.free_range_perm in F2.
    destruct (Mem.range_perm_free m1 b lo hi) as [m1' F1']; [|congruence].
    intros ofs R. apply P. apply F2. exact R.
  - constructor.
Qed.

(** Where two frees succeed in one order, they succeed in the other order
    with the same next block, contents and permissions. *)
Lemma free_free_swap m b1 lo1 hi1 b2 lo2 hi2 m1 m12 :
  Mem.free m b1 lo1 hi1 = Some m1 -> Mem.free m1 b2 lo2 hi2 = Some m12 ->
  exists m2 m21, Mem.free m b2 lo2 hi2 = Some m2 /\ Mem.free m2 b1 lo1 hi1 = Some m21 /\ mem_same m12 m21.
Proof.
  intros F1 F12.
  pose proof (Mem.free_range_perm _ _ _ _ _ F1) as R1.
  pose proof (Mem.free_range_perm _ _ _ _ _ F12) as R12.
  destruct (Mem.range_perm_free m b2 lo2 hi2) as [m2 F2].
  { intros ofs R. eapply Mem.perm_free_3; [exact F1|]. apply R12. exact R. }
  destruct (Mem.range_perm_free m2 b1 lo1 hi1) as [m21 F21].
  { intros ofs R. eapply Mem.perm_free_1; [exact F2| |apply R1; exact R].
    destruct (peq b1 b2) as [<-|N]; [right|left; exact N].
    destruct (zlt ofs lo2) as [L|L]; [left; exact L|]. destruct (zle hi2 ofs) as [H|H]; [right; exact H|].
    exfalso. apply (Mem.perm_free_2 _ _ _ _ _ F1 ofs Cur Freeable R). apply R12. lia. }
  exists m2, m21. split; [exact F2|]. split; [exact F21|].
  destruct (free_access _ _ _ _ _ F1) as (N1 & C1 & A1).
  destruct (free_access _ _ _ _ _ F12) as (N12 & C12 & A12).
  destruct (free_access _ _ _ _ _ F2) as (N2 & C2 & A2).
  destruct (free_access _ _ _ _ _ F21) as (N21 & C21 & A21).
  split; [|split].
  - congruence.
  - intros b. rewrite C12, C1, C21, C2. reflexivity.
  - intros b ofs k. rewrite A12, A1, A21, A2.
    destruct (peq b b1), (peq b b2), (zle lo1 ofs && zlt ofs hi1), (zle lo2 ofs && zlt ofs hi2); reflexivity.
Qed.

(** Two frees in either order: both fail, or both succeed with the same
    next block, contents and permissions. *)
Lemma free_free_same m b1 lo1 hi1 b2 lo2 hi2 :
  option_rel mem_same
    (match Mem.free m b1 lo1 hi1 with None => None | Some m1 => Mem.free m1 b2 lo2 hi2 end)
    (match Mem.free m b2 lo2 hi2 with None => None | Some m2 => Mem.free m2 b1 lo1 hi1 end).
Proof.
  destruct (Mem.free m b1 lo1 hi1) as [m1|] eqn:F1;
    [destruct (Mem.free m1 b2 lo2 hi2) as [m12|] eqn:F12|].
  - destruct (free_free_swap _ _ _ _ _ _ _ _ _ F1 F12) as (m2 & m21 & F2 & F21 & S).
    rewrite F2, F21. constructor. exact S.
  - destruct (Mem.free m b2 lo2 hi2) as [m2|] eqn:F2; [|constructor].
    destruct (Mem.free m2 b1 lo1 hi1) as [m21|] eqn:F21; [|constructor].
    destruct (free_free_swap _ _ _ _ _ _ _ _ _ F2 F21) as (m1' & m12 & F1' & F12' & _). congruence.
  - destruct (Mem.free m b2 lo2 hi2) as [m2|] eqn:F2; [|constructor].
    destruct (Mem.free m2 b1 lo1 hi1) as [m21|] eqn:F21; [|constructor].
    destruct (free_free_swap _ _ _ _ _ _ _ _ _ F2 F21) as (m1' & m12 & F1' & F12' & _). congruence.
Qed.

(** [Mem.free_list] on memories with the same permissions. *)
Lemma free_list_same l : forall m1 m2, mem_same m1 m2 ->
  option_rel mem_same (Mem.free_list m1 l) (Mem.free_list m2 l).
Proof.
  induction l as [|[[b lo] hi] l IH]; intros m1 m2 S; cbn [Mem.free_list].
  - constructor. exact S.
  - destruct (free_same m1 m2 b lo hi S) as [|m1' m2' S']; [constructor|]. apply IH. exact S'.
Qed.

Lemma free_list_two m b1 lo1 hi1 b2 lo2 hi2 l :
  Mem.free_list m ((b1, lo1, hi1) :: (b2, lo2, hi2) :: l) =
  match (match Mem.free m b1 lo1 hi1 with None => None | Some m1 => Mem.free m1 b2 lo2 hi2 end) with
  | None => None
  | Some m12 => Mem.free_list m12 l
  end.
Proof. cbn [Mem.free_list]. destruct (Mem.free m b1 lo1 hi1); reflexivity. Qed.

(** Under the one premise [Permutation l1 l2], [Mem.free_list] on [l1] and on [l2]
    both fail, or both succeed with the same next block, contents and permissions. *)
Theorem free_list_permutation (l1 l2 : list (block * Z * Z)) : Permutation l1 l2 ->
  forall m, option_rel mem_same (Mem.free_list m l1) (Mem.free_list m l2).
Proof.
  induction 1 as [|x l l' _ IH|x y l|l l' l'' _ IH1 _ IH2]; intros m.
  - constructor. apply mem_same_refl.
  - destruct x as [[b lo] hi]. cbn [Mem.free_list].
    destruct (Mem.free m b lo hi) as [m1|]; [apply IH | constructor].
  - destruct x as [[b1 lo1] hi1], y as [[b2 lo2] hi2]. rewrite !free_list_two.
    destruct (free_free_same m b2 lo2 hi2 b1 lo1 hi1) as [|m21 m12 S]; [constructor|].
    apply free_list_same. exact S.
  - eapply option_same_trans; [apply IH1 | apply IH2].
Qed.

(** [mem_match] carries over to a memory with the same next block,
    contents and permissions. *)
Lemma mem_match_same s m1 m2 : mem_match s m1 -> mem_same m1 m2 -> mem_match s m2.
Proof.
  intros (N & C & Cu & Mx) (N' & C' & A'). split; [congruence|split; [|split]]; intros b o.
  - rewrite C, C'. reflexivity.
  - rewrite Cu, A'. reflexivity.
  - rewrite Mx, A'. reflexivity.
Qed.

Lemma option_match_same x y z :
  option_match mem_match x y -> option_rel mem_same y z -> option_match mem_match x z.
Proof.
  intros H R. destruct R as [|m1 m2 S]; destruct x; cbn [option_match] in H |- *; try contradiction.
  - exact I.
  - exact (mem_match_same _ _ _ H S).
Qed.

(** [free_agree] holds at related memories when the ranges of
    [blocksOfLocals] and of [blocks_of_env] are permutations of each
    other. *)
Theorem free_agree_of_permutation p r (ge : genv) locals e (s : LMemory p r) m :
  Permutation
    (list_of_lean range_of_lean
       (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals))
    (blocks_of_env ge e) ->
  mem_match s m -> free_agree p r ge locals e s m.
Proof.
  intros P M. unfold free_agree.
  exact (option_match_same _ _ _ (freeList_match _ s m M) (free_list_permutation _ _ P m)).
Qed.

(** ** The ranges of agreeing local environments *)

Local Abbreviation LEntry :=
  (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident
     (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Concrete_Block L.LeanCodegen_CompCert_V318_Clight_CType)).

(** A Lean local variable, as an element of [PTree.elements] of [env]. *)
Definition local_of_lean (x : LEntry) : ident * (block * type) :=
  match x with
  | L.Prod_mk_inst3 _ _ id y => match y with L.Prod_mk_inst3 _ _ b t => (positive_of_lean id, (positive_of_lean b, type_of_lean t)) end
  end.

(** The sizes of the local variables: the model's [sizeOf] and CompCert's
    [sizeof] agree at the type of every variable of [e]. *)
Definition local_sizes_agree p r (ge : genv) (e : env) : Prop :=
  forall id b t, e ! id = Some (b, t) ->
    Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) = sizeof ge t.

(** A member of the Rocq image of a Lean list is the image of a member. *)
Lemma in_list_of_lean {A B} (f : A -> B) (l : L.List_inst1 A) y :
  In y (list_of_lean f l) -> exists x, Box (L.List_Mem_inst1 A x l) /\ f x = y.
Proof.
  induction l as [|x l IH]; cbn [list_of_lean In]; [contradiction|]. intros [E|I].
  - exists x. split; [apply box; apply L.List_Mem_head_inst1 | exact E].
  - destruct (IH I) as (x' & [Mx] & E). exists x'. split; [apply box; apply L.List_Mem_tail_inst1; exact Mx | exact E].
Qed.

(** The image of a member of a Lean list is a member of its image: a
    member outside the image gives [sEmpty]. *)
Lemma mem_list_of_lean {A B} (f : A -> B) (l : L.List_inst1 A) x :
  L.List_Mem_inst1 A x l -> ~ In (f x) (list_of_lean f l) -> Lean.sEmpty.
Proof.
  induction l as [|y l IH]; intros Mx N.
  - exact (match Mx in L.List_Mem_inst1 _ _ l0 return match l0 with L.List_nil_inst1 _ => Lean.sEmpty | _ => L.True end
           with L.List_Mem_head_inst1 _ _ _ => L.True_intro | L.List_Mem_tail_inst1 _ _ _ _ _ => L.True_intro end).
  - cbn [list_of_lean In] in N.
    refine (match Mx in L.List_Mem_inst1 _ _ l0
              return match l0 with
                     | L.List_cons_inst1 _ y0 l1 => (~ (f y0 = f x \/ In (f x) (list_of_lean f l1))) ->
                         (L.List_Mem_inst1 A x l1 -> ~ In (f x) (list_of_lean f l1) -> Lean.sEmpty) -> Lean.sEmpty
                     | _ => L.True end
            with
            | L.List_Mem_head_inst1 _ _ _ => fun N' _ => _
            | L.List_Mem_tail_inst1 _ _ _ _ M' => fun N' IH' => IH' M' (fun I => N' (or_intror I))
            end N IH).
    exfalso. apply N'. left. reflexivity.
Qed.

Lemma norepet_NoDup {A} (l : list A) : list_norepet l -> NoDup l.
Proof. induction 1; constructor; assumption. Qed.

Lemma pairwise_tail {A} (R : A -> A -> SProp) a l :
  L.List_Pairwise_inst1 A R (L.List_cons_inst1 A a l) -> L.List_Pairwise_inst1 A R l.
Proof.
  intros P.
  exact (match P in L.List_Pairwise_inst1 _ _ l0
           return match l0 with L.List_cons_inst1 _ _ l1 => L.List_Pairwise_inst1 A R l1 | _ => L.True end
         with L.List_Pairwise_nil_inst1 _ _ => L.True_intro | L.List_Pairwise_cons_inst1 _ _ _ _ _ t => t end).
Qed.

Lemma pairwise_head {A} (R : A -> A -> SProp) a l :
  L.List_Pairwise_inst1 A R (L.List_cons_inst1 A a l) -> forall y, L.List_Mem_inst1 A y l -> R a y.
Proof.
  intros P.
  exact (match P in L.List_Pairwise_inst1 _ _ l0
           return match l0 with
                  | L.List_cons_inst1 _ a0 l1 => forall y, L.List_Mem_inst1 A y l1 -> R a0 y
                  | _ => L.True end
         with L.List_Pairwise_nil_inst1 _ _ => L.True_intro | L.List_Pairwise_cons_inst1 _ _ _ _ h _ => h end).
Qed.

(** The identifiers of a Lean local environment, ordered by [elementsOrdered], are distinct. *)
Lemma local_keys_nodup (l : L.List_inst1 LEntry) :
  L.List_Pairwise_inst1 LEntry
    (fun left right => L.LT_lt_inst1 Lean.Nat L.instLTNat
       (L.LeanCodegen_CompCert_V318_Clight_Positive_toNat (L.Prod_fst_inst3 _ _ left))
       (L.LeanCodegen_CompCert_V318_Clight_Positive_toNat (L.Prod_fst_inst3 _ _ right))) l ->
  NoDup (map fst (list_of_lean local_of_lean l)).
Proof.
  induction l as [|x l IH]; intros P; cbn [list_of_lean map]; constructor.
  - intros I. apply in_map_iff in I. destruct I as (y' & E & I).
    destruct (in_list_of_lean local_of_lean l y' I) as (y & [My] & <-).
    pose proof (pairwise_head _ x l P y My) as R.
    destruct x as [i [b t]], y as [j [c u]]. cbn in E, R.
    apply (f_equal positive_to_lean) in E. rewrite !positive_to_of in E. subst j.
    apply Nat_lt_N in R. lia.
  - exact (IH (pairwise_tail _ x l P)).
Qed.

Lemma list_of_lean_map {A B C} (f : A -> B) (g : B -> C) (l : L.List_inst1 A) :
  list_of_lean g (L.List_map_inst3 A B f l) = list_of_lean (fun x => g (f x)) l.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  change (g (f x) :: list_of_lean g (L.List_map_inst3 A B f l) = g (f x) :: list_of_lean (fun x => g (f x)) l).
  rewrite IH. reflexivity.
Qed.

(** The ranges of a list of Lean local variables of [e], with the sizes of
    the model, are the [block_of_binding] of the variables. *)
Lemma ranges_of_locals p r (ge : genv) e (l : L.List_inst1 LEntry) :
  local_sizes_agree p r ge e ->
  (forall x, L.List_Mem_inst1 LEntry x l -> e ! (fst (local_of_lean x)) = Some (snd (local_of_lean x))) ->
  list_of_lean range_of_lean
    (L.List_map_inst3 LEntry LRange
       (fun x => L.Prod_mk_inst3 _ _ (L.Prod_fst_inst3 _ _ (L.Prod_snd_inst3 _ _ x))
          (L.Prod_mk_inst3 L.Int L.Int (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero))
             (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r)
                (L.Prod_snd_inst3 _ _ (L.Prod_snd_inst3 _ _ x)))))
       l) =
  map (block_of_binding ge) (list_of_lean local_of_lean l).
Proof.
  intros Sz. rewrite list_of_lean_map. induction l as [|x l IH]; intros Ge; [reflexivity|].
  cbn [list_of_lean map]. f_equal.
  - pose proof (Ge x (L.List_Mem_head_inst1 _ _ _)) as E. destruct x as [id [b t]].
    cbn [local_of_lean fst snd] in E. pose proof (Sz _ _ _ E) as S. rewrite type_to_of in S.
    change ((positive_of_lean b, Z_of_lean (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero)),
             Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) t)) =
            (positive_of_lean b, 0, sizeof ge (type_of_lean t))).
    rewrite S. reflexivity.
  - apply IH. intros y My. apply Ge. apply L.List_Mem_tail_inst1. exact My.
Qed.

Lemma local_eq_dec (x y : ident * (block * type)) : {x = y} + {x <> y}.
Proof.
  destruct x as [i [b t]], y as [j [c u]].
  destruct (peq i j); [|right; congruence]. destruct (peq b c); [|right; congruence].
  destruct (type_eq t u); [subst; left; reflexivity | right; congruence].
Qed.

(** The ranges of [blocksOfLocals] and of [blocks_of_env] are permutations
    of each other when the local environments agree and so do the sizes of
    their variables. *)
Theorem blocks_permutation p r (ge : genv) (locals : LLocals p r) e :
  locals_match p r locals e -> local_sizes_agree p r ge e ->
  Permutation
    (list_of_lean range_of_lean
       (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals))
    (blocks_of_env ge e).
Proof.
  intros Lc Sz. destruct locals as [lookup l ordered lookupIff].
  (* The members of the Lean list are variables of [e]. *)
  assert (Ge : forall x, L.List_Mem_inst1 LEntry x l -> e ! (fst (local_of_lean x)) = Some (snd (local_of_lean x))).
  { intros [id [b t]] Mx.
    pose proof (L.leq_to_eq _ _ (match lookupIff id (L.Prod_mk_inst3 _ _ b t) with L.Iff_intro _ _ f _ => f Mx end)) as E.
    specialize (Lc (positive_of_lean id)). rewrite positive_to_of in Lc. cbn in Lc. rewrite E in Lc.
    cbn [local_of_lean fst snd].
    destruct (e ! (positive_of_lean id)) as [[b' t']|]; cbn in Lc; [|discriminate Lc].
    injection Lc as Eb Et. rewrite Eb, Et, positive_of_to, type_of_to. reflexivity. }
  assert (E : list_of_lean range_of_lean
                (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r)
                   (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironmentData_mk _ lookup l ordered lookupIff)) =
              map (block_of_binding ge) (list_of_lean local_of_lean l)).
  { exact (ranges_of_locals p r ge e l Sz Ge). }
  rewrite E. unfold blocks_of_env. apply Permutation_map. apply NoDup_Permutation.
  - apply (NoDup_map_inv fst). exact (local_keys_nodup l ordered).
  - apply (NoDup_map_inv fst). apply norepet_NoDup. apply PTree.elements_keys_norepet.
  - intros [id [b t]]. split.
    + intros I. destruct (in_list_of_lean local_of_lean l _ I) as (x & [Mx] & Ex).
      pose proof (Ge x Mx) as G. rewrite Ex in G. exact (PTree.elements_correct _ _ G).
    + intros I. apply (PTree_Properties.of_list_norepet _ _ _ (PTree.elements_keys_norepet e)) in I.
      rewrite PTree_Properties.of_list_elements in I.
      destruct (in_dec local_eq_dec (id, (b, t)) (list_of_lean local_of_lean l)) as [J|N]; [exact J|exfalso].
      specialize (Lc id). rewrite I in Lc. cbn in Lc.
      pose proof (match lookupIff (positive_to_lean id) (L.Prod_mk_inst3 _ _ (positive_to_lean b) (type_to_lean t))
                  with L.Iff_intro _ _ _ g => g (L.eq_to_leq _ _ Lc) end) as Mx.
      enough (H : Lean.sEmpty) by destruct H.
      apply (mem_list_of_lean local_of_lean l _ Mx).
      rewrite <- (positive_of_to id), <- (positive_of_to b), <- (type_of_to t) in N. exact N.
Qed.

(** [free_agree] under three premises: [locals_match] (agreeing local environments),
    [local_sizes_agree] (agreeing sizes of their variables) and [mem_match]. *)
Theorem free_agree_of_locals p r (ge : genv) locals e (s : LMemory p r) m :
  locals_match p r locals e -> local_sizes_agree p r ge e -> mem_match s m -> free_agree p r ge locals e s m.
Proof. intros Lc Sz M. exact (free_agree_of_permutation p r ge locals e s m (blocks_permutation p r ge locals e Lc Sz) M). Qed.

(** * The entry of an internal function *)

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

(** The image of an appended Lean list is the appended image, at every
    element type (declarations here, definitions in EntryCheck.v). *)
Lemma list_of_lean_app {A B} (f : A -> B) (a b : L.List_inst1 A) :
  list_of_lean f (L.HAppend_hAppend_inst7 (L.List_inst1 A) (L.List_inst1 A) (L.List_inst1 A)
    (L.instHAppendOfAppend_inst1 (L.List_inst1 A) (L.List_instAppend_inst1 A)) a b) =
  list_of_lean f a ++ list_of_lean f b.
Proof. induction a as [|x a IH]; [reflexivity|]. exact (f_equal (cons (f x)) IH). Qed.

(** The names of a Lean list of declarations are the [var_names] of its image. *)
Lemma names_of_lean (l : L.List_inst1 LBinding) :
  list_of_lean positive_of_lean (LNames l) = var_names (list_of_lean binding_of_lean l).
Proof.
  induction l as [|[x t] l IH]; [reflexivity|].
  change (positive_of_lean x :: list_of_lean positive_of_lean (LNames l) =
          positive_of_lean x :: var_names (list_of_lean binding_of_lean l)).
  rewrite IH. reflexivity.
Qed.

(** A Lean list of identifiers whose image has no repetition satisfies [List.Nodup]. *)
Lemma nodup_of_norepet (l : L.List_inst1 L.LeanCodegen_CompCert_V318_Clight_Ident) :
  list_norepet (list_of_lean positive_of_lean l) -> L.List_Nodup_inst1 _ l.
Proof.
  induction l as [|x l IH]; intros N; cbn [list_of_lean] in N.
  - apply L.List_Pairwise_nil_inst1.
  - inversion N as [|? ? Nx Nl]; subst. apply L.List_Pairwise_cons_inst1; [|exact (IH Nl)].
    intros y My Exy. destruct Exy.
    exact (match mem_list_of_lean positive_of_lean l x My Nx with end).
Qed.

(** [LocalEnvironment.set] and [PTree.set] preserve [locals_match]. *)
Lemma locals_match_set p r locals e x b t : locals_match p r locals e ->
  locals_match p r
    (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment_set (CM p r) locals x (L.Prod_mk_inst3 _ _ b t))
    (PTree.set (positive_of_lean x) (positive_of_lean b, type_of_lean t) e).
Proof.
  intros Lc id. unfold L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment_set.
  change (L.ite _ (Lean.eq (positive_to_lean id) x) (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive
    (positive_to_lean id) x) (L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ b t))
    (L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironmentData_lookup _ locals (positive_to_lean id)) =
    option_to_lean (fun bt : block * type => L.Prod_mk_inst3 _ _ (positive_to_lean (fst bt)) (type_to_lean (snd bt)))
      ((PTree.set (positive_of_lean x) (positive_of_lean b, type_of_lean t) e) ! id)).
  rewrite ite_decide, decide_positive_eq, positive_of_to.
  destruct (peq id (positive_of_lean x)) as [<-|n]; cbn [proj_sumbool].
  - rewrite PTree.gss. cbn [option_to_lean fst snd]. rewrite positive_to_of, type_to_of. reflexivity.
  - rewrite PTree.gso by exact n. apply Lc.
Qed.

(** The empty environments of the function entry are related. *)
Lemma locals_match_entry p r :
  locals_match p r (L.LeanCodegen_CompCert_V318_ClightSemantics_emptyLocalEnvironment (CM p r)) empty_env.
Proof. intros id. rewrite PTree.gempty. reflexivity. Qed.

(** [createUndefinedTemps] and [create_undef_temps] give related temporary environments. *)
Lemma temps_match_create p r (l : L.List_inst1 LBinding) :
  temps_match p r (L.LeanCodegen_CompCert_V318_ClightSemantics_createUndefinedTemps (CM p r) l)
    (create_undef_temps (list_of_lean binding_of_lean l)).
Proof.
  induction l as [|[x t] l IH].
  - intros id. rewrite PTree.gempty. reflexivity.
  - exact (temps_match_set p r _ _ x Vundef IH).
Qed.

(** The sizes of declared variables: the model's [sizeOf] and CompCert's
    [sizeof] agree at the type of every declaration of [vars]. *)
Definition decl_sizes_agree p r (ge : genv) (vars : list (ident * type)) : Prop :=
  forall id t, In (id, t) vars ->
    Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) = sizeof ge t.

(** [alloc_variables] against [AllocateVariables] at the model's
    [allocator]: from related environments and memories, a CompCert
    allocation of the image of a Lean declaration list, whose sizes agree,
    is a Lean allocation to related environments and memories. *)
Theorem alloc_variables_of_lean p r (ge : genv) (l : L.List_inst1 LBinding) :
  forall locals e (s : LMemory p r) m e' m',
  decl_sizes_agree p r ge (list_of_lean binding_of_lean l) ->
  locals_match p r locals e -> mem_match s m ->
  alloc_variables ge e m (list_of_lean binding_of_lean l) e' m' ->
  exists locals' s',
    Box (L.LeanCodegen_CompCert_V318_ClightSemantics_AllocateVariables (CM p r)
           (L.LeanCodegen_CompCert_V318_Concrete_allocator p r) locals s l locals' s') /\
    locals_match p r locals' e' /\ mem_match s' m'.
Proof.
  induction l as [|[x t] l IH]; intros locals e s m e' m' Sz Lc M H.
  - inversion H; subst. exists locals, s. split; [apply box; apply L.LeanCodegen_CompCert_V318_ClightSemantics_AllocateVariables_nil | split; assumption].
  - change (list_of_lean binding_of_lean (L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l))
      with ((positive_of_lean x, type_of_lean t) :: list_of_lean binding_of_lean l) in H, Sz.
    inversion H as [|? ? ? ? ? m1 b1 ? ? A H']; subst.
    pose proof (Sz _ _ (or_introl eq_refl)) as S1. rewrite type_to_of in S1.
    destruct (allocate_match s m (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero))
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) t) M) as (s1 & b & Ea & M1 & Eb).
    change (Z_of_lean (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero))) with 0%Z in M1, Eb.
    rewrite S1, A in M1, Eb. cbn [fst snd] in M1, Eb. subst b1.
    destruct (IH _ _ s1 m1 e' m' (fun id t' I => Sz id t' (or_intror I)) (locals_match_set p r locals e x b t Lc) M1 H')
      as (locals' & s' & [Al] & Lc' & M').
    exists locals', s'. split; [|exact (conj Lc' M')].
    apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_AllocateVariables_cons (CM p r) _ locals s x t l s1 s' b
      locals' (L.eq_to_leq _ _ Ea) Al).
Qed.

(** [bind_parameters] against [BindParameters]: under [assign_agree] at
    the parameter types, a CompCert binding of the image of a Lean
    parameter list in related environments and memories is a Lean binding
    of the translated values to a related memory. *)
Theorem bind_parameters_of_lean p r (ge : genv) locals e (l : L.List_inst1 LBinding) :
  forall (s : LMemory p r) m vargs m',
  (forall id t, In (id, t) (list_of_lean binding_of_lean l) -> assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) t) ->
  locals_match p r locals e -> mem_match s m ->
  bind_parameters ge e m (list_of_lean binding_of_lean l) vargs m' ->
  exists s', Box (L.LeanCodegen_CompCert_V318_ClightSemantics_BindParameters (CM p r) locals s l
                    (list_to_lean val_to_lean vargs) s') /\ mem_match s' m'.
Proof.
  induction l as [|[x t] l IH]; intros s m vargs m' NC Lc M H.
  - inversion H; subst. exists s. split; [apply box; apply L.LeanCodegen_CompCert_V318_ClightSemantics_BindParameters_nil | exact M].
  - change (list_of_lean binding_of_lean (L.List_cons_inst1 _ (L.Prod_mk_inst3 _ _ x t) l))
      with ((positive_of_lean x, type_of_lean t) :: list_of_lean binding_of_lean l) in H, NC.
    inversion H as [|? ? ? ? v1 vl b m1 ? G A H']; subst.
    pose proof (NC _ _ (or_introl eq_refl)) as NC1.
    destruct (proj2 (NC1 s m b Ptrofs.zero Full v1 M) m1 A) as (s1 & As & M1).
    destruct (IH s1 m1 vl m' (fun id t' I => NC id t' (or_intror I)) Lc M1 H') as (s' & [Bp] & M').
    exists s'. split; [|exact M'].
    pose proof (Lc (positive_of_lean x)) as Lx. rewrite G in Lx. cbn [option_to_lean fst snd] in Lx.
    rewrite positive_to_of, type_to_of in Lx. rewrite type_to_of in As.
    apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_BindParameters_cons (CM p r) locals s x t l
      (val_to_lean v1) (list_to_lean val_to_lean vl) (positive_to_lean b) s1 s' (L.eq_to_leq _ _ Lx)
      (L.eq_to_leq _ _ As) Bp).
Qed.

(** The step from a [Callstate] of an internal function at CompCert's
    [function_entry1] is a step of Lean's [internalFunction] at
    [FunctionEntry1] with the model's [allocator], to related states, when
    the sizes of the parameters and variables agree ([decl_sizes_agree])
    and [assign_agree] holds at every parameter type. *)
Theorem step_internal_function_match p r (ge : genv) fdl args kl (s : LMemory p r) f vargs k m t S'' :
  decl_sizes_agree p r ge (fn_params f ++ fn_vars f) ->
  (forall id ty, In (id, ty) (fn_params f) -> assign_agree ge (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) ty) ->
  state_match p r (LCalling p r fdl args kl s) (Callstate (Internal f) vargs k m) ->
  step ge (function_entry1 ge) (Callstate (Internal f) vargs k m) t S'' ->
  t = E0 /\ exists L', Box (LStep p r (LFE1 p r) (LCalling p r fdl args kl s) (LEmpty p r) L') /\
    state_match p r L' S''.
Proof.
  intros Sz NC (Ef & Ea & Kc & M) H.
  inversion H; subst. split; [reflexivity|].
  match goal with Fe : function_entry1 _ _ _ _ _ _ _ |- _ => rename Fe into Fe' end.
  destruct fdl as [fl | ef al rt cc]; cbn [fundef_of_lean] in Ef; [|discriminate Ef].
  injection Ef as <-.
  destruct Fe' as [m0 N A B T].
  change (fn_params (function_of_lean fl)) with (list_of_lean binding_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl)) in *.
  change (fn_vars (function_of_lean fl)) with (list_of_lean binding_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_variables fl)) in *.
  change (fn_temps (function_of_lean fl)) with (list_of_lean binding_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_temporaries fl)) in *.
  rewrite <- list_of_lean_app in A, Sz. subst le.
  destruct (alloc_variables_of_lean p r ge _ _ _ s m e m0 Sz (locals_match_entry p r) M A) as (locals & s0 & [Al] & Lc & M0).
  destruct (bind_parameters_of_lean p r ge locals e _ s0 m0 vargs m1 NC Lc M0 B) as (s1 & [Bp] & M1).
  assert (Nd : L.List_Nodup_inst1 _ (LNames (LApp (L.LeanCodegen_CompCert_V318_Clight_Function_parameters fl)
                                              (L.LeanCodegen_CompCert_V318_Clight_Function_variables fl)))).
  { apply nodup_of_norepet. rewrite names_of_lean, list_of_lean_app. unfold var_names in *. rewrite map_app. exact N. }
  exists (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Function_body fl) kl locals
    (L.LeanCodegen_CompCert_V318_ClightSemantics_createUndefinedTemps (CM p r)
       (L.LeanCodegen_CompCert_V318_Clight_Function_temporaries fl)) s1).
  split.
  - apply box. apply L.LeanCodegen_CompCert_V318_ClightSemantics_Step_internalFunction.
    exact (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1_intro (CM p r) _ fl _ s locals _ s1 s0
      Nd Al Bp (L.eq_to_leq _ _ eq_refl)).
  - exact (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj (temps_match_create p r _) M1))))).
Qed.

(** [alloc_variables] gives [local_sizes_agree] from [local_sizes_agree]
    before it and [decl_sizes_agree] at the declarations; so
    [function_entry1] gives it from [decl_sizes_agree] at the parameters
    and variables ([local_sizes_agree_of_entry]). *)
Theorem local_sizes_agree_of_alloc p r (ge : genv) e0 m vars e m' :
  alloc_variables ge e0 m vars e m' -> local_sizes_agree p r ge e0 -> decl_sizes_agree p r ge vars ->
  local_sizes_agree p r ge e.
Proof.
  induction 1 as [|e0 m id ty vars m1 b1 m2 e2 A H IH]; intros L0 D; [exact L0|].
  apply IH; [|intros id' t' I; apply (D id' t'); right; exact I].
  intros id' b' t' E. rewrite PTree.gsspec in E.
  destruct (peq id' id) as [->|n]; [injection E as <- <-; apply (D id ty); left; reflexivity | exact (L0 _ _ _ E)].
Qed.

Corollary local_sizes_agree_of_entry p r (ge : genv) f vargs m e le m' :
  function_entry1 ge f vargs m e le m' -> decl_sizes_agree p r ge (fn_params f ++ fn_vars f) ->
  local_sizes_agree p r ge e.
Proof.
  intros [m0 _ A _ _] D. refine (local_sizes_agree_of_alloc p r ge _ _ _ _ _ A _ D).
  intros id b t E. rewrite PTree.gempty in E. discriminate E.
Qed.

(** * Instances *)

(** The Lean local environment with no variable. *)
Definition empty_locals p r : LLocals p r :=
  L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironmentData_mk L.LeanCodegen_CompCert_V318_Concrete_Block
    (fun _ => L.Option_none_inst1 _) (L.List_nil_inst1 _) (L.List_Pairwise_nil_inst1 _ _)
    (fun id bt => L.Iff_intro _ _
      (fun h : L.List_Mem_inst1 _ (L.Prod_mk_inst3 _ _ id bt) (L.List_nil_inst1 _) =>
        match h in L.List_Mem_inst1 _ _ l
          return match l with
                 | L.List_nil_inst1 _ =>
                     Lean.eq (L.Option_none_inst1 (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Concrete_Block
                       L.LeanCodegen_CompCert_V318_Clight_CType)) (L.Option_some_inst1 _ bt)
                 | _ => L.True end
        with L.List_Mem_head_inst1 _ _ _ => L.True_intro | L.List_Mem_tail_inst1 _ _ _ _ _ => L.True_intro end)
      (fun h : Lean.eq (L.Option_none_inst1 (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Concrete_Block
                 L.LeanCodegen_CompCert_V318_Clight_CType)) (L.Option_some_inst1 _ bt) =>
        match h in Lean.eq _ y
          return match y with
                 | L.Option_none_inst1 _ => L.True
                 | L.Option_some_inst1 _ _ => L.List_Mem_inst1 _ (L.Prod_mk_inst3 _ _ id bt) (L.List_nil_inst1 _) end
        with Lean.eq_refl _ => L.True_intro end)).

(** The Lean temporary environment with no temporary. *)
Definition empty_temps p r : LTemps p r := fun _ => L.Option_none_inst1 _.

Example locals_match_empty p r : locals_match p r (empty_locals p r) empty_env.
Proof. intros id. rewrite PTree.gempty. reflexivity. Qed.

Example temps_match_empty p r : temps_match p r (empty_temps p r) (PTree.empty val).
Proof. intros id. rewrite PTree.gempty. reflexivity. Qed.

(** [blocks_match] and [free_agree] hold at the empty environments, for
    every global environment. *)
Example blocks_match_empty p r (ge : genv) : blocks_match p r ge (empty_locals p r) empty_env.
Proof. reflexivity. Qed.

Example free_agree_empty p r (ge : genv) :
  free_agree p r ge (empty_locals p r) empty_env L.LeanCodegen_CompCert_V318_Concrete_Memory_empty Mem.empty.
Proof. apply free_agree_of_blocks_match; [apply blocks_match_empty | exact empty_match]. Qed.

(** [local_sizes_agree] holds at the empty environment, and at the
    environment of two [int] variables for every program, runtime and
    global environment; with [locals_match_empty], [free_agree_of_locals]
    gives [free_agree] at the empty environments. *)
Example local_sizes_agree_empty p r (ge : genv) : local_sizes_agree p r ge empty_env.
Proof. intros id b t E. rewrite PTree.gempty in E. discriminate E. Qed.

Example local_sizes_agree_two p r (ge : genv) b1 b2 :
  local_sizes_agree p r ge
    (PTree.set 2%positive (b2, Tint I32 Signed noattr) (PTree.set 1%positive (b1, Tint I32 Signed noattr) empty_env)).
Proof.
  intros id b t E. rewrite !PTree.gsspec in E.
  destruct (peq id 2%positive); [injection E as <- <-; reflexivity|].
  destruct (peq id 1%positive); [injection E as <- <-; reflexivity|].
  rewrite PTree.gempty in E. discriminate E.
Qed.

(** The types whose size needs no composite environment and no array
    length: neither arrays, structures nor unions.  At them the sizes agree
    at every global environment, so [decl_sizes_agree] holds for every
    declaration list of such types, and their access mode is not by copy
    ([assign_agree_of_not_copy] gives [assign_agree]): the hypotheses of [step_internal_function_match] hold at every function
    whose parameters and variables have such types. *)
Definition flat_type (t : type) : Prop :=
  match t with Tarray _ _ _ | Tstruct _ _ | Tunion _ _ => False | _ => True end.

Lemma sizeOf_flat p r (ge : genv) t : flat_type t ->
  Z_of_lean (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_sizeOf (CM p r) (type_to_lean t)) = sizeof ge t.
Proof. destruct t as [| [] ? ? | ? ? | [] ? | ? ? | | | | ]; cbn [flat_type]; intros F; try contradiction; reflexivity. Qed.

Example decl_sizes_agree_flat p r (ge : genv) vars :
  (forall id t, In (id, t) vars -> flat_type t) -> decl_sizes_agree p r ge vars.
Proof. intros F id t I. exact (sizeOf_flat p r ge t (F id t I)). Qed.

Example access_mode_flat t : flat_type t -> access_mode t <> By_copy.
Proof. destruct t as [| [] [] ? | [] ? | [] ? | ? ? | | | | ]; cbn [flat_type]; intros F; try contradiction; discriminate. Qed.

Example free_agree_of_locals_empty p r (ge : genv) :
  free_agree p r ge (empty_locals p r) empty_env L.LeanCodegen_CompCert_V318_Concrete_Memory_empty Mem.empty.
Proof. exact (free_agree_of_locals p r ge _ _ _ _ (locals_match_empty p r) (local_sizes_agree_empty p r ge) empty_match). Qed.

(** [state_match] holds at every function and statement with the stop
    continuation, the empty environments and the empty memories, and at
    the returning states of the empty memories. *)
Example state_match_empty p r fl sl :
  state_match p r
    (LExec p r fl sl (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop _) (empty_locals p r)
       (empty_temps p r) L.LeanCodegen_CompCert_V318_Concrete_Memory_empty)
    (State (function_of_lean fl) (stmt_of_lean sl) Kstop empty_env (PTree.empty val) Mem.empty).
Proof.
  exact (conj eq_refl (conj eq_refl (conj I (conj (locals_match_empty p r) (conj (temps_match_empty p r)
    empty_match))))).
Qed.

Example state_match_returning_empty p r :
  state_match p r
    (LReturning p r (val_to_lean Vundef) (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop _)
       L.LeanCodegen_CompCert_V318_Concrete_Memory_empty)
    (Returnstate Vundef Kstop Mem.empty).
Proof. exact (conj eq_refl (conj I empty_match)). Qed.

(** [Sset] of [*p + 1] (Access.v, [s5_fragment_deref_add]) and [Sassign]
    of [1] to [*p] for [p] of type [int *] are in [head_fragment]. *)
Example head_fragment_set f :
  head_fragment f (Sset 2%positive (Ebinop Oadd
    (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
    (Econst_int Int.one (Tint I32 Signed noattr)) (Tint I32 Signed noattr))).
Proof. exact s5_fragment_deref_add. Qed.

Example head_fragment_assign f :
  head_fragment f (Sassign
    (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
    (Econst_int Int.one (Tint I32 Signed noattr))).
Proof. cbn. repeat split; try exact I; discriminate. Qed.

(** [step_fragment] holds at the instance of [state_match_empty] for the
    statement [Sreturn None]. *)
Example step_fragment_return_empty p r (ge : genv) fl :
  step_fragment p r ge
    (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_none_inst1 _))
       (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop _) (empty_locals p r) (empty_temps p r)
       L.LeanCodegen_CompCert_V318_Concrete_Memory_empty)
    (State (function_of_lean fl) (Sreturn None) Kstop empty_env (PTree.empty val) Mem.empty).
Proof. exact (conj I (conj I (free_agree_empty p r ge))). Qed.

(** [args_fragment] holds at the argument list [1] of type [int]. *)
Example args_fragment_one :
  args_fragment (Econst_int Int.one (Tint I32 Signed noattr) :: nil) (Tint I32 Signed noattr :: nil).
Proof. cbn. repeat split; try exact I; discriminate. Qed.

(** [funct_match] holds at the global environment with no definition,
    where [Genv.find_funct] finds no function.  Its discharge at
    [Clight.globalenv] of a translated program is not proved here. *)
Example funct_match_empty p r cenv :
  funct_match p r {| genv_genv := Genv.empty_genv fundef type nil; genv_cenv := cenv |}.
Proof.
  intros v fd H. destruct v; try discriminate H. unfold Genv.find_funct in H.
  destruct (Ptrofs.eq_dec i Ptrofs.zero); [|discriminate H].
  unfold Genv.find_funct_ptr, Genv.find_def in H. cbn in H. rewrite PTree.gempty in H. discriminate H.
Qed.

(** On [void ( * )(void)], the pointer to a function type, [classify_fun]
    gives [fun_case_f nil Tvoid cc_default] and the model's
    [classifyFunction] gives [some (nil, void, cc_default)]
    ([classifyFunction_agree]). *)
Example classify_pointer_function p r :
  classify_fun (Tpointer (Tfunction nil Tvoid cc_default) noattr) = fun_case_f nil Tvoid cc_default /\
  L.LeanCodegen_CompCert_V318_ClightSemantics_Model_classifyFunction (CM p r)
    (type_to_lean (Tpointer (Tfunction nil Tvoid cc_default) noattr)) =
  L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ (typelist_to_lean nil)
    (L.Prod_mk_inst3 _ _ (type_to_lean Tvoid) (cc_to_lean cc_default))).
Proof. split; reflexivity. Qed.

(** * From Lean to CompCert: the control steps

    The converse of [step_match] at the steps that evaluate nothing:
    [Ssequence], [Sloop] and [Slabel] at every continuation; [Sskip],
    [Scontinue] and [Sbreak] at [Kseq], [Kloop1] and [Kswitch]; [Sskip]
    and [Sbreak] at [Kloop2]; and the step from a [Returnstate] to its
    [Kcall] continuation.  [control_next] computes the Lean target of
    these states and is [None] at the others.  [control_next_inv] inverts
    the Lean [Step], an [SProp], into a Lean equality, which [L.leq_to_eq]
    (EvalExpr.v) turns into a Rocq one. *)

Definition control_next p r (S : LState p r) : option (LState p r) :=
  match S with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f s k locals temps sm =>
      match s, k with
      | L.LeanCodegen_CompCert_V318_Clight_Statement_sequence s1 s2, _ =>
          Some (LExec p r f s1 (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ s2 k)
            locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_skip,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ s1 k1 =>
          Some (LExec p r f s1 k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_continue,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ _ k1 =>
          Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_continue k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_break,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_sequence _ _ k1 =>
          Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_break k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_loop b i, _ =>
          Some (LExec p r f b (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ b i k)
            locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_skip,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ b i k1
      | L.LeanCodegen_CompCert_V318_Clight_Statement_continue,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ b i k1 =>
          Some (LExec p r f i (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ b i k1)
            locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_break,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopBody _ _ _ k1
      | L.LeanCodegen_CompCert_V318_Clight_Statement_break,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ _ _ k1
      | L.LeanCodegen_CompCert_V318_Clight_Statement_skip,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch _ k1
      | L.LeanCodegen_CompCert_V318_Clight_Statement_break,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch _ k1 =>
          Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_skip,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_loopIncrement _ b i k1 =>
          Some (LExec p r f (L.LeanCodegen_CompCert_V318_Clight_Statement_loop b i) k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_continue,
        L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_switch _ k1 =>
          Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_continue k1 locals temps sm)
      | L.LeanCodegen_CompCert_V318_Clight_Statement_label _ s1, _ =>
          Some (LExec p r f s1 k locals temps sm)
      | _, _ => None
      end
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning _ v
      (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_call _ res f locals temps k) sm =>
      Some (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals
        (L.LeanCodegen_CompCert_V318_ClightSemantics_setOptionalTemp (CM p r) res v temps) sm)
  | _ => None
  end.

(** The Lean [Step] from a state in the domain of [control_next] is
    silent and goes to the state [control_next] computes, as a Lean
    equality in [SProp].  [Step.skipCall] starts from [Sskip] at every
    continuation; its premise [IsCall] is [False] at the continuations
    [control_next] reads. *)
Lemma control_next_inv p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match control_next p r L with
  | Some L1 => Lean.eq (pair E L') (pair (LEmpty p r) L1)
  | None => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn [control_next]; try exact L.True_intro; try (apply L.eq_to_leq; reflexivity).
  all: match goal with h : L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_IsCall _ ?k |- _ =>
    destruct k; cbn [control_next]; first [exact L.True_intro | destruct h] end.
Qed.

(** CompCert steps silently, at every function-entry relation [fec], from
    every state related to a state in the domain of [control_next] to a
    state related to the state [control_next] computes. *)
Lemma control_next_match p r (ge : genv) fec (L L1 : LState p r) S :
  control_next p r L = Some L1 -> state_match p r L S ->
  exists S', step ge fec S E0 S' /\ state_match p r L1 S'.
Proof.
  intros Q M.
  destruct L as [fl sl kl locals temps s | fd args kl s | v kl s], S as [f st k e le m | fd' args' k m | v' k m];
    cbn [state_match] in M; try contradiction.
  - destruct M as (Ef & Es & Kc & Lc & T & M).
    destruct sl as [ | l1 l2 | l1 l2 | l1 l2 l3 | l1 l2 l3 l4 | l1 l2 | l1 l2 l3 | l1 l2 | | | l1 | l1 l2
      | l1 l2 | l1 ], kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl' lc tp kl];
      cbn [control_next] in Q; try discriminate Q; injection Q as <-; cbn [stmt_of_lean] in Es; subst f st;
      destruct k as [| s' k | s1' s2' k | s1' s2' k | k | res' f' e' le' k]; cbn [cont_match] in Kc;
      try contradiction;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; subst;
      (eexists; split;
      [ first [ apply step_seq | apply step_skip_seq | apply step_continue_seq | apply step_break_seq
              | apply step_loop | (apply step_skip_or_continue_loop1; solve [left; reflexivity | right; reflexivity])
              | apply step_break_loop1 | apply step_skip_loop2 | apply step_break_loop2
              | (apply step_skip_break_switch; solve [left; reflexivity | right; reflexivity])
              | apply step_continue_switch | apply step_label ]
      | refine (conj eq_refl (conj eq_refl (conj _ (conj Lc (conj T M))))); cbn [cont_match];
        repeat apply conj; first [reflexivity | assumption] ]).
  - cbn [control_next] in Q. discriminate Q.
  - destruct M as (-> & Kc & M).
    destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl lc tp kl]; cbn [control_next] in Q;
      try discriminate Q; injection Q as <-.
    destruct k as [| s' k | s1' s2' k | s1' s2' k | k | res' f' e le k]; cbn [cont_match] in Kc;
      try contradiction.
    destruct Kc as (Er & Ef & Lc & T & Kc). subst.
    eexists; split; [apply step_returnstate |].
    refine (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj _ M))))).
    destruct res as [|x]; [exact T | exact (temps_match_set p r tp le x v' T)].
Qed.

(** From Lean to CompCert, at the control steps: every Lean [Step] from a
    state in the domain of [control_next] is silent, and CompCert steps
    silently from every related state to a state related to the Lean
    target. *)
Theorem step_control_lean p r fe (ge : genv) fec (L : LState p r) S E L' :
  control_next p r L <> None -> state_match p r L S -> Box (LStep p r fe L E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros N M [H]. pose proof (control_next_inv p r fe L E L' H) as I. revert I.
  destruct (control_next p r L) as [L1|] eqn:Q; [|contradiction N; reflexivity]. intros I.
  apply L.leq_to_eq in I. injection I as -> ->. split; [reflexivity|].
  exact (control_next_match p r ge fec L L1 S Q M).
Qed.

(** [control_next] is defined at [Ssequence] at every continuation. *)
Example control_next_sequence p r fl l1 l2 kl locals temps (s : LMemory p r) :
  control_next p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_sequence l1 l2) kl
    locals temps s) <> None.
Proof. discriminate. Qed.

(** * From Lean to CompCert: [Sset] and [Sifthenelse]

    The converse of [step_set_match] and [step_ifthenelse_match] on the
    expressions of [s3_fragment] (EvalExpr.v), under [state_match] alone:
    these expressions read no memory and no variable, so neither
    [symbols_match] nor [fields_match] is needed.  The Lean value of the
    expression is in the [SProp] derivation and cannot be extracted; the
    inversion lemmas compute the Lean target from the CompCert value
    [eval_memory_free] (EvalExpr.v) gives, and [eval_expr_lean_leq] relates
    the two in [SProp]. *)

(** The Lean [Step] from [setTemp x a] is silent and sets [x] to the value
    [eval_memory_free] computes, as a Lean equality in [SProp]. *)
Lemma set_temp_inv p r fe (ce : composite_env) le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) k locals temps sm =>
      temps_match p r temps le -> scalar_agree_lean_at p r ce sm m (expr_of_lean a) ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (option_map (fun v => LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals
           (L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment_set (CM p r) temps x (val_to_lean v)) sm)
           (eval_memory_free ce le m (expr_of_lean a))))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T A. apply L.eq_to_leq.
  match goal with D : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr _ _ _ _ _ _ |- _ =>
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_leq p r ce le m _ _ _ T _ _ D A)))
      as (v & E1 & <-) end.
  rewrite E1. reflexivity.
Qed.

(** From Lean to CompCert at [Sset] on [s3_fragment]: every Lean [Step]
    from a state related to [State f (Sset id a) k e le m] is silent, and
    CompCert steps by [step_set] to a state related to the Lean target. *)
Theorem step_set_lean p r fe (ge : genv) fec fl x a kl locals temps (s : LMemory p r) S E L' :
  s3_fragment (expr_of_lean a) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros F M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (set_temp_inv p r fe ge le m _ E L' H T
    (s3_fragment_agree_lean p r ge s m _ Mm F))) as I.
  destruct (eval_memory_free ge le m (expr_of_lean a)) as [v|] eqn:V; cbn [option_map] in I;
    [injection I as -> -> | discriminate I].
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split; [apply step_set; apply eval_memory_free_sound; exact V |].
  exact (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj (temps_match_set p r temps le x v T) Mm))))).
Qed.

(** The Lean [Step] from [ifThenElse a s1 s2] is silent and goes to the
    branch that [bool_val] selects at the value [eval_memory_free]
    computes, as a Lean equality in [SProp]; [boolValue_match] (Scalar.v)
    relates [boolValue] and [bool_val] on types that [classify_bool] does
    not classify as a float. *)
Lemma if_then_else_inv p r fe (ce : composite_env) le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a s1 s2) k locals temps sm =>
      temps_match p r temps le -> mem_match sm m -> scalar_agree_lean_at p r ce sm m (expr_of_lean a) ->
      classify_bool (typeof (expr_of_lean a)) <> bool_case_f ->
      classify_bool (typeof (expr_of_lean a)) <> bool_case_s ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match eval_memory_free ce le m (expr_of_lean a) with
         | Some v => option_map (fun b : bool => LExec p r f (if b then s1 else s2) k locals temps sm)
                       (bool_val v (typeof (expr_of_lean a)) m)
         | None => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  intros T M A nf ns. apply L.eq_to_leq.
  match goal with D : L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr _ _ _ _ _ _ |- _ =>
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_leq p r ce le m _ _ _ T _ _ D A)))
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

(** From Lean to CompCert at [Sifthenelse] on [s3_fragment], on a
    condition whose type [classify_bool] does not classify as a float:
    every Lean [Step] is silent, and CompCert steps by [step_ifthenelse] to
    a state related to the Lean target. *)
Theorem step_ifthenelse_lean p r fe (ge : genv) fec fl a l1 l2 kl locals temps (s : LMemory p r) S E L' :
  s3_fragment (expr_of_lean a) ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_f ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_s ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros F nf ns M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (if_then_else_inv p r fe ge le m _ E L' H T Mm
    (s3_fragment_agree_lean p r ge s m _ Mm F) nf ns)) as I.
  destruct (eval_memory_free ge le m (expr_of_lean a)) as [v|] eqn:V; cbn beta iota in I;
    [| discriminate I].
  destruct (bool_val v (typeof (expr_of_lean a)) m) as [b|] eqn:B; cbn [option_map] in I;
    [injection I as -> -> | discriminate I].
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split; [eapply step_ifthenelse; [apply eval_memory_free_sound; exact V | exact B] |].
  refine (conj eq_refl (conj _ (conj Kc (conj Lc (conj T Mm))))). destruct b; reflexivity.
Qed.

(** * From Lean to CompCert: [Sgoto]

    The converse of [step_goto_match], under [state_match] alone, through
    [find_label_match_mutual], which has no hypothesis. *)

(** The Lean [Step] from [goto lbl] is silent and goes to the statement
    and continuation that [findLabel] finds in the body of the function at
    the call continuation, as a Lean equality in [SProp]. *)
Lemma goto_inv p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_goto lbl) k locals temps sm =>
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (match FL p r lbl (L.LeanCodegen_CompCert_V318_Clight_Function_body f) (LCallCont p r k) with
         | L.Option_some_inst1 _ (L.Prod_mk_inst3 _ _ s1 k1) => Some (LExec p r f s1 k1 locals temps sm)
         | L.Option_none_inst1 _ => None
         end))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  apply L.eq_to_leq. rewrite (L.leq_to_eq _ _ hfind).
  reflexivity.
Qed.

(** From Lean to CompCert at [Sgoto]: every Lean [Step] from a state
    related to [State f (Sgoto lbl) k e le m] is silent, and CompCert steps
    by [step_goto] to a state related to the Lean target. *)
Theorem step_goto_lean p r fe (ge : genv) fec fl lbl kl locals temps (s : LMemory p r) S E L' :
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_goto lbl) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_goto lbl) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm).
  pose proof (L.leq_to_eq _ _ (goto_inv p r fe _ E L' H)) as I.
  pose proof (proj1 (find_label_match_mutual p r lbl) (L.LeanCodegen_CompCert_V318_Clight_Function_body fl) _ _
    (cont_match_call_cont p r kl k Kc)) as R.
  destruct (FL p r lbl (L.LeanCodegen_CompCert_V318_Clight_Function_body fl) (LCallCont p r kl))
    as [|[ls lk]]; cbn beta iota zeta in I;
    [discriminate I |].
  injection I as -> ->. split; [reflexivity|].
  cbn [stmt_of_lean] in Es. subst f st.
  change (stmt_of_lean (L.LeanCodegen_CompCert_V318_Clight_Function_body fl))
    with (fn_body (function_of_lean fl)) in R.
  destruct (find_label (positive_of_lean lbl) (fn_body (function_of_lean fl)) (call_cont k))
    as [[s' k']|] eqn:F; cbn in R; [| contradiction].
  destruct R as [<- R].
  eexists; split; [apply step_goto; exact F |].
  exact (conj eq_refl (conj eq_refl (conj R (conj Lc (conj T Mm))))).
Qed.

(** * From Lean to CompCert: [Sreturn] and [Sskip] at a call continuation

    The converse of [step_return_0_match], [step_return_1_match] and
    [step_skip_call_match], with [Sreturn (Some a)] on [s3_fragment] and a
    cast that Scalar.v discharges.  The Lean memory after the return is
    [State.freeList] of [blocksOfLocals] ([freed]), which [return_inv] and
    [skip_call_inv] read off the Lean derivation.  The theorems do not
    assume [free_agree]: [free_lean] gives CompCert's [Mem.free_list] of
    [blocks_of_env] at a related memory through [free_agree_of_locals],
    whose premises [locals_match] and [mem_match] are parts of
    [state_match]; its third premise, [local_sizes_agree] at the CompCert
    environment, is not part of [state_match] and stays a hypothesis.
    [local_sizes_agree_flat] proves it when every local variable has a type
    of [flat_type], and [local_sizes_agree_of_entry] at the environment
    that [function_entry1] builds under [decl_sizes_agree]. *)

(** Lean's memory after freeing the blocks of [locals], as a Rocq option. *)
Definition freed p r (locals : LLocals p r) (sm : LMemory p r) : option (LMemory p r) :=
  option_of_lean (fun x => x)
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList sm
       (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_blocksOfLocals (CM p r) locals)).

(** When Lean frees the blocks of [locals], CompCert frees those of an
    agreeing environment [e] whose variable sizes agree, from a related
    memory to a related memory. *)
Lemma free_lean p r (ge : genv) locals e (s s' : LMemory p r) m :
  locals_match p r locals e -> local_sizes_agree p r ge e -> mem_match s m -> freed p r locals s = Some s' ->
  exists m', Mem.free_list m (blocks_of_env ge e) = Some m' /\ mem_match s' m'.
Proof.
  intros Lc Sz M F. pose proof (free_agree_of_locals p r ge locals e s m Lc Sz M) as A.
  unfold free_agree in A. unfold freed in F.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_freeList _ _) as [|x];
    cbn [option_of_lean] in F; [discriminate F|]. injection F as <-.
  destruct (Mem.free_list m (blocks_of_env ge e)) as [m'|]; cbn [option_match] in A; [|contradiction].
  exists m'. split; [reflexivity | exact A].
Qed.

(** Every local environment whose variables have types of [flat_type]
    satisfies [local_sizes_agree], at every global environment. *)
Lemma local_sizes_agree_flat p r (ge : genv) e :
  (forall id b t, e ! id = Some (b, t) -> flat_type t) -> local_sizes_agree p r ge e.
Proof. intros F id b t E. exact (sizeOf_flat p r ge t (F id b t E)). Qed.

(** The Lean [Step] from [return none] is silent and returns [undefined]
    to the call continuation in the memory [freed] gives; from
    [return (some a)] it is silent and returns, in that memory, the
    model's [cast] to the return type of the value [eval_memory_free]
    computes; as Lean equalities in [SProp]. *)
Lemma return_inv p r fe (ce : composite_env) le m : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      (L.LeanCodegen_CompCert_V318_Clight_Statement_return oa) k locals temps sm =>
      temps_match p r temps le ->
      match oa with
      | L.Option_none_inst1 _ =>
          Lean.eq (pair E (Some L')) (pair (LEmpty p r)
            (option_map (LReturning p r (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_undefined (CM p r))
               (LCallCont p r k)) (freed p r locals sm)))
      | L.Option_some_inst1 _ a =>
          scalar_agree_lean_at p r ce sm m (expr_of_lean a) ->
          Lean.eq (pair E (Some L')) (pair (LEmpty p r)
            (match eval_memory_free ce le m (expr_of_lean a), freed p r locals sm with
             | Some v, Some s' =>
                 option_map (fun c => LReturning p r c (LCallCont p r k) s')
                   (option_of_lean (fun x => x)
                      (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_cast (CM p r) (val_to_lean v)
                         (L.LeanCodegen_CompCert_V318_Clight_Expr_typeOf a)
                         (L.LeanCodegen_CompCert_V318_Clight_Function_returnType f) sm))
             | _, _ => None
             end))
      end
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  - intros _. apply L.eq_to_leq. unfold freed. rewrite (L.leq_to_eq _ _ hfree). reflexivity.
  - intros T A. apply L.eq_to_leq.
    destruct (option_to_lean_some _ _ _ (L.leq_to_eq _ _ (eval_expr_lean_leq p r ce le m _ _ _ T _ _ heval A)))
      as (v & E1 & <-).
    rewrite E1. unfold freed. rewrite (L.leq_to_eq _ _ hfree), (L.leq_to_eq _ _ hcast). reflexivity.
Qed.

(** The Lean [Step] from [skip] at a continuation that satisfies [IsCall]
    is silent and returns [undefined] to that continuation in the memory
    [freed] gives, as a Lean equality in [SProp]; at the other
    continuations [Step.skipCall] does not apply and [control_next]
    computes the step. *)
Lemma skip_call_inv p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f
      L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals temps sm =>
      L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_IsCall (CM p r) k ->
      Lean.eq (pair E (Some L')) (pair (LEmpty p r)
        (option_map (LReturning p r (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_undefined (CM p r)) k)
           (freed p r locals sm)))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro; try (intros h; destruct h).
  intros _. apply L.eq_to_leq. unfold freed. rewrite (L.leq_to_eq _ _ hfree). reflexivity.
Qed.

(** From Lean to CompCert at [Sreturn None]: every Lean [Step] from a state
    related to [State f st k e le m] at [return none] is silent, and
    CompCert steps by [step_return_0] to a state related to the Lean
    target, when the sizes of the variables of [e] agree. *)
Theorem step_return_0_lean p r fe (ge : genv) fec fl kl locals temps (s : LMemory p r) f st k e le m E L' :
  local_sizes_agree p r ge e ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_none_inst1 _))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_none_inst1 _))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof.
  intros Sz (Ef & Es & Kc & Lc & T & M) [H].
  pose proof (L.leq_to_eq _ _ (return_inv p r fe ge le m _ E L' H T)) as I.
  destruct (freed p r locals s) as [s'|] eqn:F; cbn [option_map] in I; [injection I as -> -> | discriminate I].
  destruct (free_lean p r ge locals e s s' m Lc Sz M F) as (m' & Fr & M').
  split; [reflexivity|]. cbn [stmt_of_lean option_of_lean] in Es. subst f st.
  eexists; split; [apply step_return_0; exact Fr |].
  exact (conj eq_refl (conj (cont_match_call_cont p r kl k Kc) M')).
Qed.

(** From Lean to CompCert at [Sreturn (Some a)], [a] in [s3_fragment] and
    a cast to the return type that Scalar.v discharges: every Lean [Step]
    is silent, and CompCert steps by [step_return_1] to a state related to
    the Lean target, when the sizes of the variables of [e] agree. *)
Theorem step_return_1_lean p r fe (ge : genv) fec fl a kl locals temps (s : LMemory p r) f st k e le m E L' :
  s3_fragment (expr_of_lean a) -> cast_float_free (classify_cast (typeof (expr_of_lean a)) (fn_return f)) ->
  local_sizes_agree p r ge e ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof.
  intros Fa C Sz (Ef & Es & Kc & Lc & T & M) [H]. subst f.
  pose proof (L.leq_to_eq _ _ (return_inv p r fe ge le m _ E L' H T (s3_fragment_agree_lean p r ge s m _ M Fa))) as I.
  destruct (eval_memory_free ge le m (expr_of_lean a)) as [v|] eqn:V; [|discriminate I].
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
  eexists; split; [eapply step_return_1; [apply eval_memory_free_sound; exact V | exact Hc | exact Fr] |].
  exact (conj (eq_sym (val_to_of c)) (conj (cont_match_call_cont p r kl k Kc) M')).
Qed.

(** From Lean to CompCert at [Sskip] in a call continuation: every Lean
    [Step] is silent, and CompCert steps by [step_skip_call] to a state
    related to the Lean target, when the sizes of the variables of [e]
    agree. *)
Theorem step_skip_call_lean p r fe (ge : genv) fec fl kl locals temps (s : LMemory p r) f st k e le m E L' :
  is_call_cont k -> local_sizes_agree p r ge e ->
  state_match p r (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s)
    (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step ge fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof.
  intros Ic Sz (Ef & Es & Kc & Lc & T & M) [H].
  pose proof (L.leq_to_eq _ _ (skip_call_inv p r fe _ E L' H (is_call_match p r kl k Kc Ic))) as I.
  destruct (freed p r locals s) as [s'|] eqn:F; cbn [option_map] in I; [injection I as -> -> | discriminate I].
  destruct (free_lean p r ge locals e s s' m Lc Sz M F) as (m' & Fr & M').
  split; [reflexivity|]. cbn [stmt_of_lean] in Es. subst f st.
  eexists; split; [apply step_skip_call; [exact Ic | exact Fr] |].
  exact (conj eq_refl (conj Kc M')).
Qed.
