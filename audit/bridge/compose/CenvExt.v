(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Extending a program's composite environment, and lean.h's composites and callees at the tone entry

  SetterMain.v's condition [SetterMain.setters_cond k cq] asks [cq] for lean.h's composites
  ([lean_object], [lean_ctor_object], [lean_closure_object]) and for the bodies of the
  setters' callees ([lean_to_ctor], [lean_to_closure], [lean_ctor_obj_cptr]); a translation
  of a Lean program has neither (SatisfiableSet.v).  This file appends them to [cq] and states
  when the program [cq_c] so built reads every size, alignment and field offset that [cq]
  reads as [cq] does: the step before a run transport from [cq] to [cq_c].

  - The relation.  [cenv_extends ce ce']: every composite of [ce] is in [ce'] with the same
    definition.  [agree_on ce ce' ids]: [ce] and [ce'] have the same entry at each identifier
    of [ids].
  - The positions where Clight reads a size or an alignment, as identifier lists:
    [size_ids t] (the struct or union of [t], through arrays), [ptr_ids t] (that of the
    pointee of [typeconv t]), [binop_ids op t1 t2] (the pointees of [Oadd] and [Osub]),
    [expr_size_ids], [stmt_size_ids] ([Esizeof], [Ealignof], [Ebinop], the left type of
    [Sassign]) and [fun_size_ids f] (also the parameters' and variables' types, which
    [alloc_variables], [bind_parameters] and [blocks_of_env] size).  Casts, unary and
    comparison operators, calls, builtins and [deref_loc] read no composite environment;
    [Efield] reads the composite of the struct or union, which [cenv_extends] keeps.
  - The agreement lemmas, at every [ce], [ce'] and type: [sizeof_agree], [alignof_agree] and
    [alignof_blockcopy_agree] where [agree_on] holds at [size_ids t];
    [sem_binary_operation_agree] where it holds at [binop_ids]; [field_offset_ext] and
    [union_field_offset_ext] at every composite of a consistent [ce], where [cenv_extends]
    holds (CompCert's [field_offset_stable]).
  - The boolean condition and its soundness.  [ext_cond ce added ids]: each identifier of
    [ids] is a composite of [ce] or is not one of the names [added].
    [ext_cond_sound]: after [add_composite_definitions ce l = OK ce'], [ext_cond ce (names
    of l) ids = true] gives [agree_on ce ce' ids].
  - The extension at every program and every list of composites and definitions:
    [extend_with ts ds cq] is [make_program] of [cq]'s composites followed by [ts], [cq]'s
    definitions followed by [ds], and [cq]'s public names and main.
    [extend_with_fields]: its fields, [cenv_extends], and [agree_on] wherever [ext_cond]
    holds.  The corollaries [extend_sizeof], [extend_alignof], [extend_alignof_blockcopy],
    [extend_binop], [extend_field_offset] and [extend_union_field_offset] state the
    agreements between [prog_comp_env cq] and [prog_comp_env cq_c]; [ext_ok ts cq] is
    [ext_cond] at every size position of [cq]'s internal functions, and [ext_ok_fun] gives
    [agree_on] at [fun_size_ids f] for each internal function [f] of [cq].
  - The construction of [cq_c], a function of [cq]: [lean_extend cq] is [extend_with] at
    lean.h's three composites ([leanh_composites], the members of HelperBodies.v's
    [obj_members] and [clo_members]) and the three callee bodies ([leanh_callees],
    HelperSetters1.v's [to_ctor1_fn] and [obj_cptr1_fn]), at the identifiers [k_of cq]:
    those of SatisfiableSet.v's [k_export] (ccomp-cert's export of Setters.c), except
    [lean_object], which is the struct of the first parameter of [cq]'s declaration of
    [lean_ctor_set_uint8], and each setter's symbol, which is that of [cq]'s external of the
    setter's name.  [ext_check cq]: [lean_extend cq] succeeds, [ext_ok] holds and
    [SetterMain.setters_cond] holds at the result.  [ext_check_sound]: then [cq_c] exists,
    with [setters_cond] and [SetterMain.setters_internal_of]'s conclusion (the nine setters
    internal in [SetterMain.setters_of (k_of cq) cq_c]); [lean_extend_premises]: [cq_c] has
    [cq]'s definitions followed by the callees, [cenv_extends], and [agree_on] at every
    internal function of [cq].
  - At the tone entry's translation ([BridgeShortPath.toneEntryInput], [toneOf(1)]):
    [tone_ext_check], [ext_check cq = true] by evaluation; [tone_setters_internal] and
    [tone_extension_satisfiable]: [cq_c] exists with [setters_cond (k_of cq) cq_c = true] and
    the nine setters internal.  This is the NON-VACUITY of the premise [ext_check cq = true]
    of [ext_check_sound] and of [lean_extend_premises]' premises: they hold at a concrete
    translation of a Lean program.

  The condition is not "every struct or union of [cq]'s syntax is a composite of [cq] or is
  not added": that fails at the tone entry, whose declared setters take [lean_object *] (so
  [lean_object] is in its syntax, is not one of its composites, and is added).  It is asked
  only at the positions where Clight reads a size or an alignment; at a pointer type
  ([Tpointer (Tstruct lean_object _) _]) nothing is read.

  Scope: the run transport from [cq] to [cq_c] (Transport.v's [CENV] generalized from
  equality to [cenv_extends] with [agree_on] at the size positions) is not in this file. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib Maps Errors AST Ctypes Cop Clight Clightdefs.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Program Bridge.BridgeCheck.
Require Import Bridge.HelperBodies Bridge.HelperSetters Bridge.HelperSetters1.
Require Bridge.ExportSetters Bridge.CheckSetters Bridge.KeepOpt Bridge.SetterMain.

Local Open Scope list_scope.

(** * The relation and the size positions *)

(** Every composite of [ce] is in [ce'] with the same definition. *)
Definition cenv_extends (ce ce': composite_env) : Prop :=
  forall id co, ce ! id = Some co -> ce' ! id = Some co.

(** [ce] and [ce'] have the same entry at each identifier of [ids]. *)
Definition agree_on (ce ce': composite_env) (ids: list ident) : Prop :=
  forall id, In id ids -> ce' ! id = ce ! id.

Lemma agree_on_incl ce ce' l1 l2 : incl l1 l2 -> agree_on ce ce' l2 -> agree_on ce ce' l1.
Proof. intros I A id J. exact (A id (I id J)). Qed.

Lemma agree_on_app_l ce ce' l1 l2 : agree_on ce ce' (l1 ++ l2) -> agree_on ce ce' l1.
Proof. intros A id J. exact (A id (in_or_app _ _ _ (or_introl J))). Qed.

Lemma agree_on_app_r ce ce' l1 l2 : agree_on ce ce' (l1 ++ l2) -> agree_on ce ce' l2.
Proof. intros A id J. exact (A id (in_or_app _ _ _ (or_intror J))). Qed.

Lemma agree_eq_l ce ce' l l1 l2 : l = l1 -> agree_on ce ce' (l1 ++ l2) -> agree_on ce ce' l.
Proof. intros ->. apply agree_on_app_l. Qed.

Lemma agree_eq_r ce ce' l l1 l2 : l = l2 -> agree_on ce ce' (l1 ++ l2) -> agree_on ce ce' l.
Proof. intros ->. apply agree_on_app_r. Qed.

(** The struct or union whose size and alignment the size and alignment of [t] are: that of
    [t], through array types. *)
Fixpoint size_ids (t: type) : list ident :=
  match t with
  | Tarray t' _ _ => size_ids t'
  | Tstruct id _ | Tunion id _ => id :: nil
  | _ => nil
  end.

(** The identifiers of [size_ids] at the pointee of [typeconv t]: the size that [Oadd] and
    [Osub] read at a pointer or array operand of type [t]. *)
Definition ptr_ids (t: type) : list ident :=
  match typeconv t with
  | Tpointer t' _ => size_ids t'
  | _ => nil
  end.

(** The size positions of a binary operator: the pointees of the operands of [Oadd] and
    [Osub]; no other operator reads the composite environment. *)
Definition binop_ids (op: binary_operation) (t1 t2: type) : list ident :=
  match op with
  | Oadd | Osub => ptr_ids t1 ++ ptr_ids t2
  | _ => nil
  end.

(** The size positions of an expression: [Esizeof], [Ealignof] and the operators of
    [binop_ids], in every subexpression. *)
Fixpoint expr_size_ids (a: expr) : list ident :=
  match a with
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ => expr_size_ids a1
  | Ebinop op a1 a2 _ => binop_ids op (typeof a1) (typeof a2) ++ expr_size_ids a1 ++ expr_size_ids a2
  | Esizeof t _ | Ealignof t _ => size_ids t
  | _ => nil
  end.

(** The size positions of a statement: those of its expressions and the left type of each
    [Sassign] (which [assign_loc] sizes and aligns when it copies). *)
Fixpoint stmt_size_ids (s: statement) : list ident :=
  match s with
  | Sassign a1 a2 => size_ids (typeof a1) ++ expr_size_ids a1 ++ expr_size_ids a2
  | Sset _ a => expr_size_ids a
  | Scall _ a al => expr_size_ids a ++ flat_map expr_size_ids al
  | Sbuiltin _ _ _ al => flat_map expr_size_ids al
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_size_ids s1 ++ stmt_size_ids s2
  | Sifthenelse a s1 s2 => expr_size_ids a ++ stmt_size_ids s1 ++ stmt_size_ids s2
  | Sreturn (Some a) => expr_size_ids a
  | Sswitch a ls => expr_size_ids a ++ lstmt_size_ids ls
  | Slabel _ s1 => stmt_size_ids s1
  | _ => nil
  end
with lstmt_size_ids (ls: labeled_statements) : list ident :=
  match ls with
  | LSnil => nil
  | LScons _ s ls' => stmt_size_ids s ++ lstmt_size_ids ls'
  end.

(** The size positions of a function: the types of its parameters and variables
    ([alloc_variables], [bind_parameters], [blocks_of_env]) and those of its body. *)
Definition fun_size_ids (f: function) : list ident :=
  flat_map (fun p => size_ids (snd p)) (fn_params f ++ fn_vars f) ++ stmt_size_ids (fn_body f).

(** The size positions of the internal functions of a list of definitions. *)
Definition defs_size_ids (defs: list (ident * globdef fundef type)) : list ident :=
  flat_map (fun d => match snd d with Gfun (Internal f) => fun_size_ids f | _ => nil end) defs.

Definition prog_size_ids (cq: program) : list ident := defs_size_ids (prog_defs cq).

(** * The agreement lemmas *)

(** [sizeof] agrees where the environments agree at [size_ids t].  Every [ce], [ce'], [t]. *)
Lemma sizeof_agree ce ce' t : agree_on ce ce' (size_ids t) -> sizeof ce' t = sizeof ce t.
Proof.
  induction t; cbn [size_ids]; intros A; cbn [sizeof]; try reflexivity;
    first [ rewrite (A _ (in_eq _ _)); reflexivity
          | match goal with IH : agree_on _ _ _ -> sizeof _ _ = _ |- _ => rewrite (IH A); reflexivity end ].
Qed.

(** [alignof] agrees where the environments agree at [size_ids t].  Every [ce], [ce'], [t]. *)
Lemma alignof_agree ce ce' t : agree_on ce ce' (size_ids t) -> alignof ce' t = alignof ce t.
Proof.
  induction t; cbn [size_ids]; intros A; cbn [alignof]; try reflexivity;
    first [ rewrite (A _ (in_eq _ _)); reflexivity
          | match goal with IH : agree_on _ _ _ -> alignof _ _ = _ |- _ => rewrite (IH A); reflexivity end ].
Qed.

(** [alignof_blockcopy] (the alignment of [assign_loc]'s copy) agrees where the environments
    agree at [size_ids t].  Every [ce], [ce'], [t]. *)
Lemma alignof_blockcopy_agree ce ce' t :
  agree_on ce ce' (size_ids t) -> alignof_blockcopy ce' t = alignof_blockcopy ce t.
Proof.
  induction t; cbn [size_ids]; intros A; cbn [alignof_blockcopy]; try reflexivity;
    first [ rewrite (A _ (in_eq _ _)); reflexivity
          | match goal with IH : agree_on _ _ _ -> alignof_blockcopy _ _ = _ |- _ => rewrite (IH A); reflexivity end ].
Qed.

Lemma classify_add_ids t1 t2 :
  match classify_add t1 t2 with
  | add_case_pi ty _ | add_case_pl ty => size_ids ty = ptr_ids t1
  | add_case_ip _ ty | add_case_lp ty => size_ids ty = ptr_ids t2
  | add_default => True
  end.
Proof.
  unfold classify_add, ptr_ids.
  destruct (typeconv t1); destruct (typeconv t2); first [exact I | reflexivity].
Qed.

Lemma classify_sub_ids t1 t2 :
  match classify_sub t1 t2 with
  | sub_case_pi ty _ | sub_case_pp ty | sub_case_pl ty => size_ids ty = ptr_ids t1
  | sub_default => True
  end.
Proof.
  unfold classify_sub, ptr_ids.
  destruct (typeconv t1); destruct (typeconv t2); first [exact I | reflexivity].
Qed.

(** [sem_binary_operation] agrees where the environments agree at [binop_ids op t1 t2].
    Every [ce], [ce'], operator, values, types and memory. *)
Lemma sem_binary_operation_agree ce ce' op v1 t1 v2 t2 m :
  agree_on ce ce' (binop_ids op t1 t2) ->
  sem_binary_operation ce' op v1 t1 v2 t2 m = sem_binary_operation ce op v1 t1 v2 t2 m.
Proof.
  intros A. destruct op; try reflexivity; cbn [binop_ids] in A; cbn [sem_binary_operation].
  - unfold sem_add. pose proof (classify_add_ids t1 t2) as I. revert I.
    destruct (classify_add t1 t2) as [ty si|ty|si ty|ty|]; intros I; try reflexivity;
      try unfold sem_add_ptr_int; try unfold sem_add_ptr_long;
      first [ rewrite (sizeof_agree ce ce' ty (agree_eq_l _ _ _ _ _ I A))
            | rewrite (sizeof_agree ce ce' ty (agree_eq_r _ _ _ _ _ I A)) ];
      reflexivity.
  - unfold sem_sub. pose proof (classify_sub_ids t1 t2) as I. revert I.
    destruct (classify_sub t1 t2) as [ty si|ty|ty|]; intros I; try reflexivity;
      rewrite (sizeof_agree ce ce' ty (agree_eq_l _ _ _ _ _ I A)); reflexivity.
Qed.

(** The offset of a field of a composite of a consistent [ce] is the same in every [ce'] that
    extends [ce] (CompCert's [field_offset_stable], the members complete by consistency).
    Every [ce], [ce'], composite and field. *)
Lemma field_offset_ext ce ce' id co f :
  composite_env_consistent ce -> cenv_extends ce ce' -> ce ! id = Some co ->
  field_offset ce' f (co_members co) = field_offset ce f (co_members co).
Proof.
  intros C X E. apply (field_offset_stable ce ce' X).
  exact (co_consistent_complete _ _ (C id co E)).
Qed.

(** The same at a union ([union_field_offset_stable]). *)
Lemma union_field_offset_ext ce ce' id co f :
  composite_env_consistent ce -> cenv_extends ce ce' -> ce ! id = Some co ->
  union_field_offset ce' f (co_members co) = union_field_offset ce f (co_members co).
Proof.
  intros C X E. apply (union_field_offset_stable ce ce' X).
  exact (co_consistent_complete _ _ (C id co E)).
Qed.

(** * The boolean condition *)

(** Each identifier of [ids] is a composite of [ce] or is not one of the names [added]. *)
Definition ext_cond (ce: composite_env) (added ids: list ident) : bool :=
  forallb (fun id => match ce ! id with
                     | Some _ => true
                     | None => negb (existsb (Pos.eqb id) added)
                     end) ids.

Lemma add_composite_definitions_app env l1 l2 env2 :
  add_composite_definitions env (l1 ++ l2) = OK env2 ->
  exists env1, add_composite_definitions env l1 = OK env1 /\ add_composite_definitions env1 l2 = OK env2.
Proof.
  revert env. induction l1 as [|[id su ms a] l1 IH]; intros env E.
  - exists env. split; [reflexivity | exact E].
  - cbn [app add_composite_definitions] in E |- *.
    destruct (composite_of_def env id su ms a) as [co|e]; cbn [bind] in E |- *;
      [exact (IH _ E) | discriminate E].
Qed.

Lemma add_composite_definitions_other env l env' id :
  add_composite_definitions env l = OK env' -> ~ In id (map name_composite_def l) ->
  env' ! id = env ! id.
Proof.
  revert env. induction l as [|[id' su ms a] l IH]; intros env E N.
  - cbn [add_composite_definitions] in E. injection E as E. subst env'. reflexivity.
  - cbn [add_composite_definitions] in E.
    destruct (composite_of_def env id' su ms a) as [co|e]; cbn [bind] in E; [|discriminate E].
    cbn [map name_composite_def In] in N.
    rewrite (IH _ E (fun J => N (or_intror J))).
    apply PTree.gso. intros Q. apply N. left. symmetry. exact Q.
Qed.

(** THE CONDITION IS SOUND: after [add_composite_definitions ce l = OK ce'], [ext_cond] at
    the names of [l] gives [agree_on ce ce'].  Every [ce], list [l] and identifiers. *)
Theorem ext_cond_sound ce l ce' ids :
  add_composite_definitions ce l = OK ce' ->
  ext_cond ce (map name_composite_def l) ids = true -> agree_on ce ce' ids.
Proof.
  unfold ext_cond. intros E X id I.
  pose proof (proj1 (forallb_forall _ _) X id I) as Y. cbv beta in Y. clear X.
  revert Y. destruct (ce ! id) as [co|] eqn:G; intros X.
  - exact (add_composite_definitions_incr id co l ce ce' E G).
  - assert (N: ~ In id (map name_composite_def l)).
    { intros J.
      assert (Z: existsb (Pos.eqb id) (map name_composite_def l) = true)
        by (apply existsb_exists; exists id; split; [exact J | apply Pos.eqb_refl]).
      rewrite Z in X. cbn [negb] in X. discriminate X. }
    rewrite (add_composite_definitions_other ce l ce' id E N). exact G.
Qed.

(** * The extension of a program *)

(** [cq] with the composites [ts] after its own and the definitions [ds] after its own. *)
Definition extend_with (ts: list composite_definition) (ds: list (ident * globdef fundef type))
    (cq: program) : res program :=
  make_program (prog_types cq ++ ts) (prog_defs cq ++ ds) (prog_public cq) (prog_main cq).

(** THE EXTENSION'S FIELDS: an extension has [cq]'s composites and definitions followed by
    the added ones, [cq]'s public names and main, a composite environment that extends
    [cq]'s, and agrees with [cq]'s wherever [ext_cond] holds at the added names.  Every
    program [cq], composites [ts] and definitions [ds]. *)
Theorem extend_with_fields ts ds cq cq_c :
  extend_with ts ds cq = OK cq_c ->
  prog_types cq_c = prog_types cq ++ ts /\ prog_defs cq_c = prog_defs cq ++ ds /\
  prog_public cq_c = prog_public cq /\ prog_main cq_c = prog_main cq /\
  cenv_extends (prog_comp_env cq) (prog_comp_env cq_c) /\
  (forall ids, ext_cond (prog_comp_env cq) (map name_composite_def ts) ids = true ->
     agree_on (prog_comp_env cq) (prog_comp_env cq_c) ids).
Proof.
  unfold extend_with. intros E. apply make_program_fields in E. destruct E as (T & D & Pb & M & B).
  unfold build_composite_env in B.
  destruct (add_composite_definitions_app _ _ _ _ B) as (env1 & E1 & E2).
  pose proof (prog_comp_env_eq cq) as B0. unfold build_composite_env in B0.
  rewrite E1 in B0. injection B0 as B0. subst env1.
  refine (conj T (conj D (conj Pb (conj M (conj _ _))))).
  - intros id co G. exact (add_composite_definitions_incr id co ts _ _ E2 G).
  - intros ids X. exact (ext_cond_sound _ _ _ _ E2 X).
Qed.

Lemma prog_cenv_consistent (cq: program) : composite_env_consistent (prog_comp_env cq).
Proof. exact (build_composite_env_consistent _ _ (prog_comp_env_eq cq)). Qed.

(** [sizeof] at [cq_c] is [sizeof] at [cq] where [ext_cond] holds at [size_ids t].  Every
    program, extension and type. *)
Corollary extend_sizeof ts ds cq cq_c t :
  extend_with ts ds cq = OK cq_c ->
  ext_cond (prog_comp_env cq) (map name_composite_def ts) (size_ids t) = true ->
  sizeof (prog_comp_env cq_c) t = sizeof (prog_comp_env cq) t.
Proof.
  intros E X. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & _ & A).
  exact (sizeof_agree _ _ t (A _ X)).
Qed.

(** [alignof] likewise.  Every program, extension and type. *)
Corollary extend_alignof ts ds cq cq_c t :
  extend_with ts ds cq = OK cq_c ->
  ext_cond (prog_comp_env cq) (map name_composite_def ts) (size_ids t) = true ->
  alignof (prog_comp_env cq_c) t = alignof (prog_comp_env cq) t.
Proof.
  intros E X. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & _ & A).
  exact (alignof_agree _ _ t (A _ X)).
Qed.

(** [alignof_blockcopy] likewise.  Every program, extension and type. *)
Corollary extend_alignof_blockcopy ts ds cq cq_c t :
  extend_with ts ds cq = OK cq_c ->
  ext_cond (prog_comp_env cq) (map name_composite_def ts) (size_ids t) = true ->
  alignof_blockcopy (prog_comp_env cq_c) t = alignof_blockcopy (prog_comp_env cq) t.
Proof.
  intros E X. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & _ & A).
  exact (alignof_blockcopy_agree _ _ t (A _ X)).
Qed.

(** [sem_binary_operation] likewise, where [ext_cond] holds at [binop_ids op t1 t2].  Every
    program, extension, operator, values, types and memory. *)
Corollary extend_binop ts ds cq cq_c op v1 t1 v2 t2 m :
  extend_with ts ds cq = OK cq_c ->
  ext_cond (prog_comp_env cq) (map name_composite_def ts) (binop_ids op t1 t2) = true ->
  sem_binary_operation (prog_comp_env cq_c) op v1 t1 v2 t2 m =
  sem_binary_operation (prog_comp_env cq) op v1 t1 v2 t2 m.
Proof.
  intros E X. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & _ & A).
  exact (sem_binary_operation_agree _ _ op v1 t1 v2 t2 m (A _ X)).
Qed.

(** Each composite of [cq] is a composite of [cq_c], with the same field offsets.  Every
    program, extension, composite and field (no condition). *)
Corollary extend_field_offset ts ds cq cq_c id co f :
  extend_with ts ds cq = OK cq_c -> (prog_comp_env cq) ! id = Some co ->
  (prog_comp_env cq_c) ! id = Some co /\
  field_offset (prog_comp_env cq_c) f (co_members co) = field_offset (prog_comp_env cq) f (co_members co).
Proof.
  intros E G. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & X & _).
  split; [exact (X id co G)|].
  exact (field_offset_ext _ _ id co f (prog_cenv_consistent cq) X G).
Qed.

(** The same at a union.  Every program, extension, composite and field. *)
Corollary extend_union_field_offset ts ds cq cq_c id co f :
  extend_with ts ds cq = OK cq_c -> (prog_comp_env cq) ! id = Some co ->
  (prog_comp_env cq_c) ! id = Some co /\
  union_field_offset (prog_comp_env cq_c) f (co_members co) =
  union_field_offset (prog_comp_env cq) f (co_members co).
Proof.
  intros E G. destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & X & _).
  split; [exact (X id co G)|].
  exact (union_field_offset_ext _ _ id co f (prog_cenv_consistent cq) X G).
Qed.

(** [ext_cond] at every size position of [cq]'s internal functions, at the names of [ts]. *)
Definition ext_ok (ts: list composite_definition) (cq: program) : bool :=
  ext_cond (prog_comp_env cq) (map name_composite_def ts) (prog_size_ids cq).

(** Where [ext_ok] holds, the environments agree at the size positions of each internal
    function of [cq].  Every program, extension and function. *)
Theorem ext_ok_fun ts ds cq cq_c id f :
  extend_with ts ds cq = OK cq_c -> ext_ok ts cq = true ->
  In (id, Gfun (Internal f)) (prog_defs cq) ->
  agree_on (prog_comp_env cq) (prog_comp_env cq_c) (fun_size_ids f).
Proof.
  intros E O I. unfold ext_ok in O.
  destruct (extend_with_fields _ _ _ _ E) as (_ & _ & _ & _ & _ & A).
  specialize (A _ O). intros x J. apply A.
  unfold prog_size_ids, defs_size_ids. apply in_flat_map.
  exists (id, Gfun (Internal f)). split; [exact I | exact J].
Qed.

(** * lean.h's composites and callees *)

(** lean.h's [lean_object], [lean_ctor_object] and [lean_closure_object] at the identifiers
    [k] (HelperBodies.v's [obj_members] and [clo_members], and the members that
    [HelperSetters.ctor_layout_ok] asks for). *)
Definition leanh_composites (k: SetterMain.setter_ids) : list composite_definition :=
  Composite (SetterMain.si_obj k) Struct
    (obj_members (SetterMain.si_rc k) (SetterMain.si_cs k) (SetterMain.si_other k) (SetterMain.si_tag k)) noattr ::
  Composite (SetterMain.si_cobj k) Struct
    (Member_plain (SetterMain.si_chdr k) (Tstruct (SetterMain.si_obj k) noattr) ::
     Member_plain (SetterMain.si_objs k) (tarray (tobj (SetterMain.si_obj k)) 0) :: nil) noattr ::
  Composite (SetterMain.si_clo k) Struct
    (clo_members (SetterMain.si_obj k) (SetterMain.si_hdr k) (SetterMain.si_fn k) (SetterMain.si_ar k)
       (SetterMain.si_nf k) (SetterMain.si_objs k)) noattr :: nil.

(** The bodies of [lean_to_ctor], [lean_to_closure] and [lean_ctor_obj_cptr] at their
    symbols of [k] (HelperSetters1.v, the definitions that [HelperSetters1.setters1_ok] asks
    for). *)
Definition leanh_callees (k: SetterMain.setter_ids) : list (ident * globdef fundef type) :=
  (SetterMain.si_tctor k, Gfun (Internal (to_ctor1_fn (SetterMain.si_po k) (SetterMain.si_obj k) (SetterMain.si_cobj k)))) ::
  (SetterMain.si_tc k, Gfun (Internal (to_ctor1_fn (SetterMain.si_po k) (SetterMain.si_obj k) (SetterMain.si_clo k)))) ::
  (SetterMain.si_cptr k, Gfun (Internal (obj_cptr1_fn (SetterMain.si_po k) (SetterMain.si_pt k)
     (SetterMain.si_obj k) (SetterMain.si_cobj k) (SetterMain.si_objs k) (SetterMain.si_tctor k)))) :: nil.

Definition leanh_extend (k: SetterMain.setter_ids) (cq: program) : res program :=
  extend_with (leanh_composites k) (leanh_callees k) cq.

(** The definition [d] is an external function of the name [name]. *)
Definition ext_named (name: string) (d: ident * globdef fundef type) : bool :=
  match snd d with
  | Gfun (External (EF_external n _) _ _ _) => String.eqb n name
  | _ => false
  end.

(** The symbol of the first external of the name [name] in [defs] (1 if there is none). *)
Definition setter_sym (defs: list (ident * globdef fundef type)) (name: string) : ident :=
  match List.find (ext_named name) defs with Some d => fst d | None => xH end.

(** The struct of the first parameter of the external [lean_ctor_set_uint8] in [defs]: the
    program's [lean_object] (1 if there is none). *)
Definition obj_of (defs: list (ident * globdef fundef type)) : ident :=
  match List.find (ext_named "lean_ctor_set_uint8"%string) defs with
  | Some (_, Gfun (External _ (Tpointer (Tstruct id _) _ :: _) _ _)) => id
  | _ => xH
  end.

(** The identifiers at the definitions [defs]: SatisfiableSet.v's [k_export] with the
    program's [lean_object] and the program's symbol of each setter of [lean_setters]. *)
Definition k_of_defs (defs: list (ident * globdef fundef type)) : SetterMain.setter_ids :=
  SetterMain.mk_setter_ids ExportSetters._o ExportSetters._t'1 (obj_of defs) ExportSetters.__891
    ExportSetters.__899 ExportSetters._m_rc ExportSetters._m_cs_sz ExportSetters._m_other ExportSetters._m_tag
    ExportSetters._m_header ExportSetters._m_header ExportSetters._m_fun ExportSetters._m_arity
    ExportSetters._m_num_fixed ExportSetters._m_objs ExportSetters._lean_ctor_obj_cptr
    ExportSetters._lean_to_closure ExportSetters._lean_to_ctor ExportSetters._o ExportSetters._t'1
    (map (fun p => let '(_, _, i, v) := snd p in (setter_sym defs (set_name (fst p)), i, v))
       (List.combine lean_setters CheckSetters.exported)).

Definition k_of (cq: program) : SetterMain.setter_ids := k_of_defs (prog_defs cq).

(** THE CONSTRUCTION OF [cq_c]: [cq] with lean.h's composites and the callees' bodies
    appended, at the identifiers [k_of cq].  A function of [cq]. *)
Definition lean_extend (cq: program) : res program := leanh_extend (k_of cq) cq.

(** The check: the extension succeeds, [ext_ok] holds and [SetterMain.setters_cond] holds at
    the extension. *)
Definition ext_check (cq: program) : bool :=
  match lean_extend cq with
  | OK cq_c => ext_ok (leanh_composites (k_of cq)) cq && SetterMain.setters_cond (k_of cq) cq_c
  | Error _ => false
  end.

(** THE CHECK IS SOUND: where [ext_check cq] holds, [cq_c] exists, [ext_ok] and
    [setters_cond] hold, and the nine setters are internal in [SetterMain.setters_of (k_of
    cq) cq_c] ([SetterMain.setters_internal_of]).  Every program. *)
Theorem ext_check_sound cq :
  ext_check cq = true ->
  exists cq_c, lean_extend cq = OK cq_c /\ ext_ok (leanh_composites (k_of cq)) cq = true /\
    SetterMain.setters_cond (k_of cq) cq_c = true /\
    SetterMain.setters_internal (fun _ => true) cq_c (SetterMain.setters_of (k_of cq) cq_c).
Proof.
  unfold ext_check. destruct (lean_extend cq) as [cq_c|e]; [|intros X; discriminate X].
  intros X. apply andb_prop in X as [O S]. exists cq_c.
  exact (conj eq_refl (conj O (conj S (SetterMain.setters_internal_of _ _ S)))).
Qed.

(** THE PREMISES OF A RUN TRANSPORT FROM [cq] TO [cq_c]: [cq_c] has [cq]'s definitions
    followed by the callees, [cq]'s public names and main, a composite environment that
    extends [cq]'s, and agrees with it at the size positions of every internal function of
    [cq].  Every program where the extension succeeds and [ext_ok] holds. *)
Theorem lean_extend_premises cq cq_c :
  lean_extend cq = OK cq_c -> ext_ok (leanh_composites (k_of cq)) cq = true ->
  prog_defs cq_c = prog_defs cq ++ leanh_callees (k_of cq) /\
  prog_public cq_c = prog_public cq /\ prog_main cq_c = prog_main cq /\
  cenv_extends (prog_comp_env cq) (prog_comp_env cq_c) /\
  (forall id f, In (id, Gfun (Internal f)) (prog_defs cq) ->
     agree_on (prog_comp_env cq) (prog_comp_env cq_c) (fun_size_ids f)).
Proof.
  intros E O. destruct (extend_with_fields _ _ _ _ E) as (_ & D & Pb & M & X & _).
  refine (conj D (conj Pb (conj M (conj X _)))).
  intros id f I. exact (ext_ok_fun _ _ _ _ id f E O I).
Qed.

(** * At the tone entry's translation *)

Lemma comp_env_of (cq: program) :
  prog_comp_env cq = match build_composite_env (prog_types cq) with OK ce => ce | Error _ => PTree.empty _ end.
Proof. rewrite (prog_comp_env_eq cq). reflexivity. Qed.

(** [ext_check] HOLDS AT THE TONE ENTRY's translation, by evaluation: the extension succeeds,
    [ext_ok] holds (no size position of the translation's functions is at an added
    composite) and [setters_cond (k_of cq) cq_c] holds.  One program. *)
Lemma tone_ext_check cq :
  program_of_lean Bridge.ImportStep.BridgeShortPath_toneEntryInput = OK cq -> ext_check cq = true.
Proof.
  intros Q. destruct (program_of_lean_fields _ _ Q) as (T & D & Pb & M).
  unfold ext_check, lean_extend, leanh_extend, extend_with, ext_ok, prog_size_ids, k_of.
  rewrite (comp_env_of cq), T, D, Pb, M.
  with_strategy transparent [Archi.ptr64 Archi.big_endian Archi.splitlong Integers.Int.repr Integers.Int64.repr
    Integers.Byte.repr Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq
    Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq
    calling_convention_eq signature_eq chunk_eq external_function_eq] lazy.
  first [reflexivity | vm_compute; reflexivity].
Qed.

(** [setters_internal_of] AT THE TONE ENTRY: at its translation [cq], [cq_c := lean_extend
    cq] exists, [ext_ok] and [setters_cond (k_of cq) cq_c] hold, and the nine setters are
    internal in [SetterMain.setters_of (k_of cq) cq_c].  One program. *)
Theorem tone_setters_internal cq :
  program_of_lean Bridge.ImportStep.BridgeShortPath_toneEntryInput = OK cq ->
  exists cq_c, lean_extend cq = OK cq_c /\ ext_ok (leanh_composites (k_of cq)) cq = true /\
    SetterMain.setters_cond (k_of cq) cq_c = true /\
    SetterMain.setters_internal (fun _ => true) cq_c (SetterMain.setters_of (k_of cq) cq_c).
Proof. intros Q. exact (ext_check_sound cq (tone_ext_check cq Q)). Qed.

(** NON-VACUITY of [ext_check_sound]'s premise and of [lean_extend_premises]' premises: the
    tone entry's input has a translation [cq], at which they hold, with [setters_cond] and the
    nine setters internal at [cq_c].  One program. *)
Corollary tone_extension_satisfiable :
  exists cq cq_c, program_of_lean Bridge.ImportStep.BridgeShortPath_toneEntryInput = OK cq /\
    ext_check cq = true /\ lean_extend cq = OK cq_c /\
    ext_ok (leanh_composites (k_of cq)) cq = true /\
    SetterMain.setters_cond (k_of cq) cq_c = true /\
    SetterMain.setters_internal (fun _ => true) cq_c (SetterMain.setters_of (k_of cq) cq_c).
Proof.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (Bridge.ImportStep.compositeTypes Bridge.ImportStep.BridgeShortPath_toneEntryInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  destruct C as (ce & B). destruct (checked_of_build _ ce B) as (cq & Q & _).
  pose proof (tone_ext_check cq Q) as X.
  destruct (ext_check_sound cq X) as (cq_c & R).
  exists cq, cq_c. exact (conj Q (conj X R)).
Qed.
