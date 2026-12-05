(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The main call at [sem_K] (K33)

    K33 is the premise MAIN of SemKExport: the runs of [FrontendTable.wrapof_swap cq] (the
    functions of the renamed export [wrapof_all] with the translation's field [main]) in
    [sem_K (kt_of wrapof_h)] are runs of [wrapof_all] (whose [main] is the export's: it calls
    [lean_ctor_get] and [lean_unbox], external in [wrapof_all], where the field main reads the
    field inline).  [FieldMain.field_main_terminates] is this step at Clight's semantics
    with [get] and [unbox] internal; here it is lifted to [sem_K] with the two helpers external
    and run by their contracts in the table.

    - [kfree_plug], [stepK_plug], [starN_plug_K], [stepK_unplug], [starN_unplug_K]:
      TransportCheck's [Plug] at [SemK.stepK KT function_entry1] (a contract step does not look
      at the continuation).  Every table, environment and call continuation.
    - [xmain_tail_K]: the tail of the export's [main] ([FieldMain.xmain_fn]) from the return of
      [g] runs in [sem_K KT] to the field word when [get] and [unbox] are externals whose
      contracts in [KT] allow [lean_ctor_get]'s load and [lean_unbox]'s shift ([get_ext_K],
      [unbox_ext_K]).  Every table and environment.
    - [field_main_sim_K]: the field main to the export's main at [sem_K KT]
      on both sides as a forward simulation ([lean_forward_simulation]), proved step by step
      with the index [nat] and [lt] (no inversion of a whole run): [fmk] matches [p]'s main
      frame from its entry to the call of [g] with [q]'s entry (index 4 to 0, [q] stutters),
      the call of [g] under the two main frames by [Transport.match_states] (each step of [p]
      one step of [q], [SemKFront.stepK_match] at [KT1 = KT2 = KT] under [Plug.plug]), the
      return of [g] to [p]'s main up to its [return] with [q] at the return of [g] (index 4
      to 1, [q] stutters), and [p]'s [return] with the run of [q]'s tail ([xmain_tail_K]).
      [BOK ef := In ef A /\ KT ef = None] (the builtins of [p] have no contract, [BK]),
      [XOK ef := In ef A]; an external of [A] with no contract meets [Transport.ext_sim] by
      [rows] ([INC]), and the contracts of [KT] inject ([KINJ]).  Every program pair and
      table meeting the section's premises.
    - [field_main_runs_K]: its run form ([runs_K KT p q]), a corollary by
      [lean_forward_simulation_preserves_termination].
    - [field_call_sim_K]: the same premises read off the two mains by
      [FieldMain.field_call_adm_b], in simulation form; [field_call_runs_K] is its run form,
      a corollary.  Every program pair and table.
    - [wrapof_main_runs_K] (K33): [field_call_runs_K] at [wrapof_swap cq] and [wrapof_all], the
      table [kt_of wrapof_h], [A = FrontendTable.wrapof_A] and no row (the three externals of
      [A] have contracts in [wrapof_h]), the check [wrapof_main_check] computed, and
      [lean_ctor_get] and [lean_unbox] external in [wrapof_all] at their types
      ([wrapof_ext_helpers], computed) with the contracts [HelperBodies.ctor_get_out] and
      [HelperBodies.unbox_out] ([wrapof_get_K], [wrapof_unbox_K]).  One program pair, no
      premise.
    - For SemKExport's field entry at a second table: [get_ext_K_incl] and
      [unbox_ext_K_incl] (every two tables, the second keeping the first's contracts),
      [kt_none_b_no_ext] (a list with no [EF_external], every table with no contract outside
      [EF_external]) and [wrapof_swap_builtins] (no builtin of [wrapof_swap cq] is an
      [EF_external], computed; one program). *)

From Stdlib Require Import List ZArith String Lia.
From Stdlib Require Wf_nat.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events Smallstep Errors.
From compcert Require Import Ctypes Cop Clight.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies.
Require Import Bridge.Program Bridge.BackendCertificateSemantics.
Require Bridge.Expr Bridge.SemK Bridge.SemKSimpl Bridge.SemKWrapOf Bridge.NamesWrapOfWrap Bridge.FrontendEntry
  Bridge.FrontendTable Bridge.LeanRuntimeContracts Bridge.SemKFront.
Require Import Bridge.FieldMain Bridge.SemKChain.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.SemKCallChain Bridge.CallChainImport Bridge.NamesCallChainWrap Bridge.CallChainTable
  HelperExports.ExportCallChainWrap.
From Frontend Require Inject Transport FrontendCompare Globals.
From Frontend Require Import TransportCheck.
Import TransportCheck.MainCall TransportCheck.MainCheck.
Module L := Bridge.ImportStep.
Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

Ltac kfree_tac := let E := fresh "E" in intros ? ? ? ? ? ? ? E; discriminate E.
Ltac kcl := eapply SemK.stepK_clight; [kfree_tac | unfold stepf].
Ltac fwdK :=
  match goal with
  | [ R : starN (SemK.stepK _ _) _ _ _ _ _, F : Clight.final_state _ _ |- _ ] =>
      inversion R; subst; clear R;
      [ solve [inversion F] | ];
      match goal with [ ST : SemK.stepK _ _ _ _ _ _ |- _ ] => inversion ST; subst; clear ST end;
      match goal with [ ST0 : stepf _ _ _ _ _ |- _ ] => unfold stepf in ST0; inversion ST0; subst; clear ST0 end;
      try match goal with [ H : is_call_cont _ |- _ ] => simpl in H; contradiction end
  end.

(** * A run inside a call at [sem_K], for every table *)

Section PLUG_K.

Variable KT : SemK.ktable.
Variable ge : genv.
Variable K : cont.
Hypothesis KC : is_call_cont K.

(** A state with no contract call has none under [plug K]. *)
Lemma kfree_plug : forall s, SemK.kfree KT s -> SemK.kfree KT (Plug.plug K s).
Proof.
  intros s KF. unfold SemK.kfree in *.
  destruct s as [f st c e le m0 | fd vs c m0 | v c m0]; intros ef targs tres cc vargs k m E;
    cbn [Plug.plug] in E; try discriminate E.
  injection E; intros; subst. eapply KF; reflexivity.
Time Qed.

(** A state with no contract call under [plug K] has none. *)
Lemma kfree_unplug : forall s, SemK.kfree KT (Plug.plug K s) -> SemK.kfree KT s.
Proof.
  intros s KF ef targs tres cc vargs k m E. subst s.
  exact (KF ef targs tres cc vargs (Plug.capp k K) m eq_refl).
Time Qed.

(** A step of [s] in [sem_K KT] is one of [plug K s] (Plug's [step_plug] for a Clight step;
    a contract step keeps the continuation). *)
Lemma stepK_plug : forall s t s', SemK.stepK KT function_entry1 ge s t s' ->
  SemK.stepK KT function_entry1 ge (Plug.plug K s) t (Plug.plug K s').
Proof.
  intros s t s' H. destruct H as [s0 t0 s0' KF ST | ef targs tres cc vargs k m K0 t0 v m' E C].
  - apply SemK.stepK_clight; [exact (kfree_plug s0 KF) | exact (Plug.step_plug ge K KC s0 t0 s0' ST)].
  - cbn [Plug.plug]. eapply SemK.stepK_contract; [exact E | exact C].
Time Qed.

(** A run of [s] in [sem_K KT] is one of [plug K s]. *)
Lemma starN_plug_K : forall n s t s', starN (SemK.stepK KT function_entry1) ge n s t s' ->
  starN (SemK.stepK KT function_entry1) ge n (Plug.plug K s) t (Plug.plug K s').
Proof. induction 1; econstructor; eauto using stepK_plug. Time Qed.

(** A step of [plug K s] in [sem_K KT] is one of [s], unless [s] returns to [Kstop]. *)
Lemma stepK_unplug : forall s t s2, SemK.stepK KT function_entry1 ge (Plug.plug K s) t s2 ->
  (exists v m, s = Returnstate v Kstop m) \/
  (exists s', s2 = Plug.plug K s' /\ SemK.stepK KT function_entry1 ge s t s').
Proof.
  intros s t s2 H. remember (Plug.plug K s) as ps eqn:PS. revert PS.
  destruct H as [s0 t0 s0' KF ST | ef targs tres cc vargs k m K0 t0 v m' E C]; intros PS; subst.
  - destruct (Plug.step_unplug ge K KC s t0 s0' ST) as [L | (s' & -> & ST')]; [left; exact L |].
    right. exists s'. split; [reflexivity |].
    apply SemK.stepK_clight; [exact (kfree_unplug s KF) | exact ST'].
  - right. destruct s as [f st c e le m0 | fd vs c m0 | v0 c m0]; cbn [Plug.plug] in PS; try discriminate PS.
    injection PS; intros; subst. exists (Returnstate v c m'). split; [reflexivity |].
    eapply SemK.stepK_contract; [exact E | exact C].
Time Qed.

(** A run of [plug K sg] in [sem_K KT] that ends outside [plug K] passes through a return to
    [K]; its part before that return is a run of [sg] to [Kstop] (Plug's [starN_unplug]). *)
Lemma starN_unplug_K : forall n s t s2, starN (SemK.stepK KT function_entry1) ge n s t s2 ->
  forall sg, s = Plug.plug K sg -> (forall sg', s2 <> Plug.plug K sg') ->
  exists n1 n2 t1 t2 v m, starN (SemK.stepK KT function_entry1) ge n1 sg t1 (Returnstate v Kstop m) /\
    starN (SemK.stepK KT function_entry1) ge n2 (Returnstate v K m) t2 s2 /\ t = t1 ** t2 /\
    n = (n1 + n2)%nat.
Proof.
  induction 1 as [s | n s t t1 s1 t2 s2 ST R IH TT]; intros sg PS NP; subst s.
  - exfalso. exact (NP sg eq_refl).
  - destruct (stepK_unplug _ _ _ ST) as [(v & m & ->) | (sg1 & -> & ST')].
    + exists O, (S n), E0, t, v, m. split; [constructor |].
      split; [econstructor; eauto |]. split; reflexivity.
    + destruct (IH sg1 eq_refl NP) as (n1 & n2 & u1 & u2 & v & m & A & B & -> & ->).
      exists (S n1), n2, (t1 ** u1), u2, v, m. split; [econstructor; eauto |].
      split; [exact B |]. split; [subst t; rewrite Eapp_assoc; reflexivity | lia].
Time Qed.

End PLUG_K.

(** * The helpers of the export's [main] as contracts *)

(** The builtins of the internal functions of [p]. *)
Definition prog_builtins (p : program) : list external_function :=
  flat_map (fun x => match snd x with Gfun (Internal f) => TransportCheck.builtins (fn_body f) | _ => nil end)
    (prog_defs p).

(** No external of [l] has a contract in [KT]. *)
Definition kt_none_b (KT : SemK.ktable) (l : list external_function) : bool :=
  forallb (fun ef => match KT ef with None => true | Some _ => false end) l.

Lemma kt_none_b_sound KT l : kt_none_b KT l = true -> forall ef, In ef l -> KT ef = None.
Proof.
  unfold kt_none_b. intros H ef I. rewrite forallb_forall in H. specialize (H ef I).
  destruct (KT ef); [discriminate H | reflexivity].
Time Qed.

(** [get] is an external at its symbol of [ge], at [lean_ctor_get]'s type, whose contract in
    [KT] allows the load of a pointer or a scalar at field [n]'s offset with no event and the
    memory unchanged. *)
Definition get_ext_K (KT : SemK.ktable) (ge : genv) (get obj : ident) : Prop :=
  exists b ef K, Genv.find_symbol ge get = Some b /\
    Genv.find_funct_ptr ge b = Some (External ef (tobj obj :: Tint I32 Unsigned noattr :: nil) (tobj obj) cc_default) /\
    KT ef = Some K /\
    forall b' ofs n v m,
      Mem.loadv Mptr m (Vptr b' (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
                                   (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n))))) = Some v ->
      ptr_val v -> K (Vptr b' ofs :: Vint n :: nil) m E0 v m.

(** [unbox] is an external at its symbol of [ge], at [lean_unbox]'s type, whose contract in
    [KT] allows [FieldMain.unbox1] with no event and the memory unchanged. *)
Definition unbox_ext_K (KT : SemK.ktable) (ge : genv) (unbox obj : ident) : Prop :=
  exists b ef K, Genv.find_symbol ge unbox = Some b /\
    Genv.find_funct_ptr ge b = Some (External ef (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) /\
    KT ef = Some K /\
    forall vargs v m, unbox1 vargs v -> K vargs m E0 v m.

(** [get_ext_K] and [unbox_ext_K] hold at a table that keeps every contract of the table
    where they hold.  Every two tables, global environment and identifiers. *)
Lemma get_ext_K_incl KT1 KT2 ge get obj : (forall ef K, KT1 ef = Some K -> KT2 ef = Some K) ->
  get_ext_K KT1 ge get obj -> get_ext_K KT2 ge get obj.
Proof.
  intros I (b & ef & K & FS & FF & E & H). exists b, ef, K.
  split; [exact FS |]. split; [exact FF |]. split; [exact (I _ _ E) | exact H].
Time Qed.

Lemma unbox_ext_K_incl KT1 KT2 ge unbox obj : (forall ef K, KT1 ef = Some K -> KT2 ef = Some K) ->
  unbox_ext_K KT1 ge unbox obj -> unbox_ext_K KT2 ge unbox obj.
Proof.
  intros I (b & ef & K & FS & FF & E & H). exists b, ef, K.
  split; [exact FS |]. split; [exact FF |]. split; [exact (I _ _ E) | exact H].
Time Qed.

(** An external function other than [EF_external]. *)
Definition ef_not_external (ef : external_function) : bool :=
  match ef with EF_external _ _ => false | _ => true end.

(** A list with no [EF_external] has no contract in a table with no contract outside
    [EF_external].  Every such table and list. *)
Lemma kt_none_b_no_ext KT l : (forall ef, (forall name sg, ef <> EF_external name sg) -> KT ef = None) ->
  forallb ef_not_external l = true -> kt_none_b KT l = true.
Proof.
  intros X. unfold kt_none_b. induction l as [| ef l IH]; [intros _; reflexivity |].
  cbn [forallb]. intros F. apply andb_prop in F as [F1 F2].
  rewrite (IH F2), andb_true_r.
  assert (N : KT ef = None).
  { apply X. intros name sg E. subst ef. discriminate F1. }
  rewrite N. reflexivity.
Time Qed.

(** At its symbol, [id] is the external [EF_external n _] of [p] at the types [targs] and
    [tres]. *)
Definition ext_named_b (p : program) (id : ident) (n : string) (targs : list type) (tres : type) : bool :=
  match Genv.find_symbol (globalenv p) id with
  | Some b =>
      match Genv.find_funct_ptr (globalenv p) b with
      | Some (External (EF_external n' _) targs' tres' cc) =>
          String.eqb n' n && proj_sumbool (list_eq_dec type_eq targs' targs) &&
          proj_sumbool (type_eq tres' tres) && proj_sumbool (calling_convention_eq cc cc_default)
      | _ => false
      end
  | None => false
  end.

Lemma ext_named_ok p id n targs tres : ext_named_b p id n targs tres = true ->
  exists b sg, Genv.find_symbol (globalenv p) id = Some b /\
    Genv.find_funct_ptr (globalenv p) b = Some (External (EF_external n sg) targs tres cc_default).
Proof.
  unfold ext_named_b.
  destruct (Genv.find_symbol (globalenv p) id) as [b|] eqn:FS; [| intros E; discriminate E].
  destruct (Genv.find_funct_ptr (globalenv p) b) as [[f | ef targs' tres' cc]|] eqn:FF;
    try (intros E; discriminate E).
  destruct ef; try (intros E; discriminate E).
  intros E; cbv beta iota in E.
  apply andb_prop in E as [E C]. apply andb_prop in E as [E T]. apply andb_prop in E as [E L].
  apply String.eqb_eq in E. apply proj_sumbool_true in L. apply proj_sumbool_true in T.
  apply proj_sumbool_true in C. subst.
  exists b; eexists; split; [reflexivity | exact FF].
Time Qed.

(** [LeanRuntimeContracts.field_offset n] is the offset of field [n] as the export computes it. *)
Lemma field_offset_eq ofs n :
  Ptrofs.add ofs (Bridge.LeanRuntimeContracts.field_offset n) =
  Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
    (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n))).
Proof.
  rewrite Ptrofs.add_assoc. f_equal.
  unfold Bridge.LeanRuntimeContracts.field_offset, Ptrofs.add, Ptrofs.mul.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_unsigned_repr |].
  eapply Ptrofs.eqm_trans; [| apply Ptrofs.eqm_unsigned_repr].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_unsigned_repr.
Time Qed.

(** THE TAIL OF THE EXPORT'S [main] AT [sem_K]: from the return of [g] with [Vptr b2 o2], where
    the word at [o2 + m_objs + 8 i] of [b2] is a boxed scalar [Vlong y], with [get] and [unbox]
    externals of [ge] as [get_ext_K] and [unbox_ext_K], the rest of [xmain_fn] runs in
    [sem_K KT] to [Returnstate (Vint (Int.repr (Int64.unsigned (y >> 1)))) Kstop] with no event
    and the memory unchanged.  Every table and [ge]. *)
Lemma xmain_tail_K : forall KT t1 t2 t3 get i unbox obj z (ge : genv) fq le0 b2 o2 tm y,
  Mem.loadv Mptr tm (Vptr b2 (Ptrofs.add (Ptrofs.add o2 (Ptrofs.repr lean_ctor_object_m_objs_offset))
                               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))))) = Some (Vlong y) ->
  get_ext_K KT ge get obj -> unbox_ext_K KT ge unbox obj ->
  fn_return fq = Tint I32 Signed noattr ->
  star (SemK.stepK KT function_entry1) ge
    (Returnstate (Vptr b2 o2) (Kcall (Some t1) fq empty_env le0
       (Kseq (xcall2 t1 t2 get i obj) (Kseq (xcall3 t2 t3 unbox obj) (Kseq (xret1 t3) (Kseq (xret0 z) Kstop))))) tm)
    E0 (Returnstate (Vint (Int.repr (Int64.unsigned (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))))))
          Kstop tm).
Proof.
  intros until y. intros LD (bg & efg & Kg & FSG & FFG & KG & CG) (bu & efu & Ku & FSU & FFU & KU & CU) FR.
  eapply star_left; [kcl; apply step_returnstate | | reflexivity].
  eapply star_left; [kcl; apply step_skip_seq | | reflexivity].
  eapply star_left;
    [ kcl; eapply step_call with (vargs := Vptr b2 o2 :: Vint i :: nil);
      [ reflexivity
      | apply evar_fun_eval; [exact FSG | reflexivity]
      | econstructor; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity |];
        econstructor; [apply eval_Econst_int | reflexivity | constructor]
      | rewrite Genv.find_funct_find_funct_ptr; exact FFG
      | reflexivity ]
    | | reflexivity ].
  eapply star_left; [eapply SemK.stepK_contract; [exact KG | exact (CG b2 o2 i (Vlong y) tm LD I)] | | reflexivity].
  eapply star_left; [kcl; apply step_returnstate | | reflexivity].
  eapply star_left; [kcl; apply step_skip_seq | | reflexivity].
  eapply star_left;
    [ kcl; eapply step_call with (vargs := Vlong y :: nil);
      [ reflexivity
      | apply evar_fun_eval; [exact FSU | reflexivity]
      | econstructor; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity | constructor]
      | rewrite Genv.find_funct_find_funct_ptr; exact FFU
      | reflexivity ]
    | | reflexivity ].
  eapply star_left;
    [ eapply SemK.stepK_contract;
      [ exact KU
      | exact (CU (Vlong y :: nil) (Vlong (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1))))) tm
                 (ex_intro _ y (conj eq_refl eq_refl))) ]
    | | reflexivity ].
  eapply star_left; [kcl; apply step_returnstate | | reflexivity].
  eapply star_left; [kcl; apply step_skip_seq | | reflexivity].
  apply star_one. kcl. eapply step_return_1;
    [ eapply eval_Ecast; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity]
    | rewrite FR; reflexivity
    | reflexivity ].
Time Qed.

(** * The field main to the export's main at [sem_K], for every program pair *)

Section FIELDMAIN_K.

Variable eqd : globdef fundef type -> globdef fundef type -> bool.
Hypothesis EQD : forall d d', eqd d d' = true -> d = d'.
Variable KT : SemK.ktable.
Variables p q : program.
Variables (g tp t1 t2 t3 get unbox obj : ident) (targs : list type) (cc : calling_convention)
  (alp alq : list expr) (k i z : int).
Hypothesis SIDE : Inject.side_b (set_main p g) (set_main q g) = true.
Hypothesis COMMON : common_reach_b eqd (set_main p g) (set_main q g) = true.
Variable A : list external_function.
Variable rows : list (external_function * extcall_sem).
Hypothesis ADM : adm_ext_b A (set_main p g) = true.
Hypothesis ROWS : Forall (Transport.row_ok (set_main p g) (set_main q g)) rows.
Hypothesis INC : forall ef, In ef A -> KT ef = None -> In ef (map fst rows).
Hypothesis BK : forall ef, In ef (prog_builtins p) -> KT ef = None.
Hypothesis KINJ : forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K.
Hypothesis CENV : prog_comp_env q = prog_comp_env p.
Hypothesis TIM : exists tm0, Genv.init_mem q = Some tm0.
Hypothesis PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (field_fn tp g targs (tobj obj) cc alp k))).
Hypothesis QMAIN : (prog_defmap q) ! (prog_main q) =
  Some (Gfun (Internal (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z))).
Hypothesis ARGS : forall (ge : genv) e le m vs, eval_exprlist ge e le m alp targs vs ->
  (forall v, In v vs -> forall j, Val.inject j v v) /\
  forall (ge' : genv) e' le' m', eval_exprlist ge' e' le' m' alq targs vs.
Hypothesis KOFF : Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k) =
  Ptrofs.add (Ptrofs.repr lean_ctor_object_m_objs_offset) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))).
Hypothesis GET : get_ext_K KT (Clight.globalenv q) get obj.
Hypothesis UNBOX : unbox_ext_K KT (Clight.globalenv q) unbox obj.

Let pc := set_main p g.
Let qc := set_main q g.
Let Sr := Inject.mem_t (Inject.reach g (prog_defs p)).
Let BOK := fun ef => In ef A /\ KT ef = None.
Let XOK := fun ef => In ef A.

(** The match of [field_main_sim_K]: [MS] matches the states of the call of [g], [tm0] is
    [q]'s initial memory.  The index decreases at each step of [p] that [q] does not take.
    - [fmk_init] to [fmk_call]: [p]'s main from its entry up to the call of [g] (index 4
      down to 0), [q] at its entry;
    - [fmk_in]: [p] inside the call of [g] ([Plug.plug] under [p]'s main frame), [q] inside
      the same call under its main frame, the two inner states in [MS] (index 5);
    - [fmk_r4] to [fmk_r1]: [p]'s main from the return of [g] up to its [return] (index 4
      down to 1), [q] at the return of [g] to its main, the results and memories injected;
    - [fmk_fin]: both returned to [Kstop] with the same value (index 0). *)
Local Notation fm_fnp := (field_fn tp g targs (tobj obj) cc alp k).
Local Notation fm_fnq := (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z).
Local Notation fm_callp := (Scall (Some tp) (Evar g (Tfunction targs (tobj obj) cc)) alp).
Local Notation fm_readp := (Sreturn (Some (field_read tp (tobj obj) k))).
Local Notation fm_restp := (Ssequence Sskip fm_readp).
Local Notation fm_kq := (Kcall (Some t1) fm_fnq empty_env (create_undef_temps (fn_temps fm_fnq))
  (Kseq (xcall2 t1 t2 get i obj) (Kseq (xcall3 t2 t3 unbox obj) (Kseq (xret1 t3) (Kseq (xret0 z) Kstop))))).

Inductive fmk (MS : Clight.state -> Clight.state -> Prop) (tm0 : mem) : nat -> Clight.state -> Clight.state -> Prop :=
  | fmk_init : forall m, Genv.init_mem p = Some m ->
      fmk MS tm0 4 (Callstate (Internal fm_fnp) nil Kstop m) (Callstate (Internal fm_fnq) nil Kstop tm0)
  | fmk_body : forall le m, Genv.init_mem p = Some m ->
      fmk MS tm0 3 (State fm_fnp (Ssequence (Ssequence Sskip fm_callp) fm_restp) Kstop empty_env le m)
        (Callstate (Internal fm_fnq) nil Kstop tm0)
  | fmk_seq : forall le m, Genv.init_mem p = Some m ->
      fmk MS tm0 2 (State fm_fnp (Ssequence Sskip fm_callp) (Kseq fm_restp Kstop) empty_env le m)
        (Callstate (Internal fm_fnq) nil Kstop tm0)
  | fmk_skip : forall le m, Genv.init_mem p = Some m ->
      fmk MS tm0 1 (State fm_fnp Sskip (Kseq fm_callp (Kseq fm_restp Kstop)) empty_env le m)
        (Callstate (Internal fm_fnq) nil Kstop tm0)
  | fmk_call : forall le m, Genv.init_mem p = Some m ->
      fmk MS tm0 0 (State fm_fnp fm_callp (Kseq fm_restp Kstop) empty_env le m)
        (Callstate (Internal fm_fnq) nil Kstop tm0)
  | fmk_in : forall e le s ts, MS s ts ->
      fmk MS tm0 5 (Plug.plug (Kcall (Some tp) fm_fnp e le (Kseq fm_restp Kstop)) s) (Plug.plug fm_kq ts)
  | fmk_r4 : forall e le j v tv m tm, Mem.inject j m tm -> Val.inject j v tv ->
      fmk MS tm0 4 (State fm_fnp Sskip (Kseq fm_restp Kstop) e (PTree.set tp v le) m) (Returnstate tv fm_kq tm)
  | fmk_r3 : forall e le j v tv m tm, Mem.inject j m tm -> Val.inject j v tv ->
      fmk MS tm0 3 (State fm_fnp fm_restp Kstop e (PTree.set tp v le) m) (Returnstate tv fm_kq tm)
  | fmk_r2 : forall e le j v tv m tm, Mem.inject j m tm -> Val.inject j v tv ->
      fmk MS tm0 2 (State fm_fnp Sskip (Kseq fm_readp Kstop) e (PTree.set tp v le) m) (Returnstate tv fm_kq tm)
  | fmk_r1 : forall e le j v tv m tm, Mem.inject j m tm -> Val.inject j v tv ->
      fmk MS tm0 1 (State fm_fnp fm_readp Kstop e (PTree.set tp v le) m) (Returnstate tv fm_kq tm)
  | fmk_fin : forall v m tm, fmk MS tm0 0 (Returnstate v Kstop m) (Returnstate v Kstop tm).

Local Ltac invK :=
  match goal with [ ST : SemK.stepK _ _ _ _ _ _ |- _ ] => inversion ST; subst; clear ST end;
  match goal with [ ST0 : stepf _ _ _ _ _ |- _ ] => unfold stepf in ST0; inversion ST0; subst; clear ST0 end;
  try match goal with [ H : is_call_cont _ |- _ ] => simpl in H; contradiction end.

(** THE FIELD MAIN TO THE EXPORT'S MAIN AT [sem_K], IN SIMULATION FORM: a forward simulation
    from [sem_K KT p] to [sem_K KT q] with the index [nat] and [lt] and the match [fmk], each
    step of [p] matched by a run of [q] ([q] stutters while [p] enters its main and after [g]
    returns; the call of [g] step by step by [SemKFront.stepK_match] under the two main
    frames; [p]'s [return] by the run of [q]'s tail, [xmain_tail_K]).  Every program pair
    and table meeting the section's premises. *)
Theorem field_main_sim_K :
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 q).
Proof.
  destruct TIM as [tm0 TM].
  pose proof (check_def eqd EQD pc qc SIDE COMMON) as DEF.
  pose proof (check_fun_adm pc qc SIDE A ADM) as FUN0.
  pose proof (check_ext_adm pc A ADM) as EXT.
  pose proof (check_var pc qc SIDE) as VAR.
  pose proof (check_main pc qc SIDE) as SG.
  assert (FUN : forall id f, Sr id = true -> (prog_defmap pc) ! id = Some (Gfun (Internal f)) ->
    Transport.fun_ok BOK Sr f).
  { intros id f Sid Df.
    assert (RB : forall ef, In ef (TransportCheck.builtins (fn_body f)) -> In ef (prog_builtins p)).
    { intros ef Ib. unfold prog_builtins. apply in_flat_map. exists (id, Gfun (Internal f)).
      split; [| exact Ib]. pose proof Df as Dl. apply in_prog_defmap in Dl. exact Dl. }
    pose proof (FUN0 id f Sid Df) as F0. unfold Transport.fun_ok in *.
    exact (proj1 (TransportCheck.stmt_ok_builtins (fun ef => In ef A) BOK _) _ F0
      (fun ef Ib => conj (proj2 (TransportCheck.adm_ext_sound A pc id ADM Sid) f Df ef Ib) (BK ef (RB ef Ib)))). }
  pose proof (Transport.gmatch_j0 BOK XOK pc qc Sr DEF FUN EXT) as GM.
  assert (SIM : forall ef, In ef A -> KT ef = None -> Transport.ext_sim BOK XOK pc qc Sr ef)
    by (intros efa Hin N; eapply Transport.ext_sim_rows; try exact ROWS; try exact CENV; exact (INC efa Hin N)).
  apply (@Lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 q)
    nat lt (fmk (Transport.match_states BOK XOK pc qc Sr) tm0)).
  - exact Wf_nat.lt_wf.
  - (* the initial states *)
    intros s0 I0. change (Clight.initial_state p s0) in I0.
    inversion I0 as [b f m0 ge0 IM FS FF TY]; subst. clear I0.
    unfold ge0 in FS, FF.
    destruct (proj1 (Genv.find_def_symbol _ _ _) PMAIN) as (b' & FS' & FD').
    assert (b' = b) as -> by congruence.
    apply Genv.find_funct_ptr_iff in FF.
    assert (f = Internal fm_fnp) as -> by congruence.
    destruct (proj1 (Genv.find_def_symbol _ _ _) QMAIN) as (bq & FSQ & FDQ).
    exists 4%nat, (Callstate (Internal fm_fnq) nil Kstop tm0). split.
    + change (Clight.initial_state q (Callstate (Internal fm_fnq) nil Kstop tm0)).
      eapply Clight.initial_state_intro; [exact TM | exact FSQ | apply Genv.find_funct_ptr_iff; exact FDQ | reflexivity].
    + exact (fmk_init _ _ m0 IM).
  - (* the final states *)
    intros n s ts r M F. change (Clight.final_state s r) in F. change (Clight.final_state ts r).
    revert F.
    destruct M as [m IM | le m IM | le m IM | le m IM | le m IM | e le s0 ts0 MS
                  | e le j v tv m tm MI VI | e le j v tv m tm MI VI | e le j v tv m tm MI VI
                  | e le j v tv m tm MI VI | v m tm]; intros F.
    all: try solve [inversion F].
    + exfalso.
      assert (NPL : forall s1, Clight.final_state s1 r ->
          forall sg', s1 <> Plug.plug (Kcall (Some tp) fm_fnp e le (Kseq fm_restp Kstop)) sg')
        by (intros s1 F1; inversion F1; subst; apply returnstate_not_plug; discriminate).
      exact (NPL _ F s0 eq_refl).
    + inversion F; subst. constructor.
  - (* the steps *)
    intros n s s' ts t ST M.
    change (SemK.stepK KT function_entry1 (Clight.globalenv p) s t s') in ST.
    change (exists n' : nat, exists ts' : Clight.state, exists count : nat,
      starN (SemK.stepK KT function_entry1) (Clight.globalenv q) count ts t ts' /\
      ((0 < count)%nat \/ (n' < n)%nat) /\ fmk (Transport.match_states BOK XOK pc qc Sr) tm0 n' s' ts').
    revert ST.
    destruct M as [m IM | le m IM | le m IM | le m IM | le m IM | e le s0 ts0 MS
                  | e le j v tv m tm MI VI | e le j v tv m tm MI VI | e le j v tv m tm MI VI
                  | e le j v tv m tm MI VI | v m tm]; intros ST.
    + (* the entry of [p]'s main *)
      invK.
      match goal with [ FE : function_entry1 _ _ _ _ _ _ _ |- _ ] => inversion FE; subst; clear FE end.
      match goal with [ A0 : alloc_variables _ _ _ _ _ _ |- _ ] =>
        cbn [field_fn fn_vars] in A0; inversion A0; subst; clear A0 end.
      match goal with [ B0 : bind_parameters _ _ _ _ _ _ |- _ ] =>
        cbn [field_fn fn_params] in B0; inversion B0; subst; clear B0 end.
      exists 3%nat, (Callstate (Internal fm_fnq) nil Kstop tm0), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_body _ _ _ _ IM)]].
    + invK. exists 2%nat, (Callstate (Internal fm_fnq) nil Kstop tm0), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_seq _ _ _ _ IM)]].
    + invK. exists 1%nat, (Callstate (Internal fm_fnq) nil Kstop tm0), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_skip _ _ _ _ IM)]].
    + invK. exists O, (Callstate (Internal fm_fnq) nil Kstop tm0), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_call _ _ _ _ IM)]].
    + (* the call of [g]: [q]'s main runs to the same call *)
      invK.
      match goal with [ C : classify_fun _ = _ |- _ ] => simpl in C; injection C as <- <- <- end.
      match goal with [ V : eval_expr _ _ _ _ (Evar _ _) _ |- _ ] =>
        destruct (evar_fun _ _ _ _ _ _ _ _ V) as (l & FL & ->); clear V end.
      rewrite Genv.find_funct_find_funct_ptr in *.
      match goal with [ AL : eval_exprlist _ _ _ _ alp _ _ |- _ ] => destruct (ARGS _ _ _ _ _ AL) as [NP AQ] end.
      match goal with [ FD : Genv.find_funct_ptr _ l = Some ?fd |- _ ] => rename FD into FDl end.
      destruct (Transport.gm_symb _ _ _ _ _ _ GM g l SG FL) as (l' & FL' & J).
      destruct (Transport.gm_funct _ _ _ _ _ _ GM _ _ _ _ J FDl) as (_ & FDl' & OK).
      assert (MS0 : Transport.match_states BOK XOK pc qc Sr (Callstate fd vargs Kstop m) (Callstate fd vargs Kstop tm0)).
      { eapply Transport.ms_call with (j := Transport.j0 pc qc Sr) (e := empty_env).
        all: first
          [ exact GM | exact OK | exact (Transport.init_inject BOK XOK pc qc Sr DEF FUN EXT VAR m tm0 IM TM)
          | (rewrite <- (Genv.init_mem_genv_next _ IM); apply Ple_refl)
          | (apply inject_list_self; exact NP) | exact I | constructor ]. }
      exists 5%nat, (Callstate fd vargs fm_kq tm0), 6%nat. split.
      { eapply starN_step; [ kcl; eapply step_internal_function; eapply function_entry1_intro with (m1 := tm0);
          [ constructor | constructor | constructor | reflexivity ] | | reflexivity ].
        eapply starN_step; [ kcl; apply step_seq | | reflexivity ].
        eapply starN_step; [ kcl; apply step_seq | | reflexivity ].
        eapply starN_step; [ kcl; apply step_seq | | reflexivity ].
        eapply starN_step; [ kcl; apply step_seq | | reflexivity ].
        apply starN_one. kcl.
        eapply step_call; [ reflexivity | apply evar_fun_eval; [exact FL' | reflexivity] | apply AQ
                          | rewrite Genv.find_funct_find_funct_ptr; exact FDl' | assumption ]. }
      split; [left; lia |].
      exact (fmk_in _ _ empty_env le (Callstate fd vargs Kstop m) (Callstate fd vargs Kstop tm0) MS0).
    + (* inside the call of [g] *)
      destruct (stepK_unplug KT (Clight.globalenv p) (Kcall (Some tp) fm_fnp e le (Kseq fm_restp Kstop)) I
                  s0 t s' ST) as [(v & m & ->) | (s2 & -> & ST')].
      * (* [g] returns to [p]'s main; [q] is at the return of [g] to its main *)
        cbn [Plug.plug Plug.capp] in ST. invK.
        inversion MS; subst.
        match goal with [ MC : Transport.match_cont _ _ _ _ Kstop _ |- _ ] => inversion MC; subst end.
        cbn [Plug.plug Plug.capp].
        match goal with [ MI : Mem.inject ?j _ ?tm, VI : Val.inject ?j _ ?tv |- _ ] =>
          exists 4%nat, (Returnstate tv fm_kq tm), O;
          split; [apply starN_refl | split; [right; lia | exact (fmk_r4 _ _ e le j _ tv _ tm MI VI)]]
        end.
      * (* a step of [g]: one step of [q] *)
        assert (X : exists ts2, SemK.stepK KT function_entry1 (Clight.globalenv qc) ts0 t ts2 /\
            Transport.match_states BOK XOK pc qc Sr s2 ts2).
        { eapply (Bridge.SemKFront.stepK_match BOK XOK pc qc Sr KT KT (fun _ => True)).
          all: first
            [ exact MS | exact I | exact ST' | exact CENV | exact KINJ | exact SIM | exact (fun _ N => N)
            | exact (fun _ _ _ _ _ _ _ K1 _ _ _ _ E1 C1 => ex_intro _ K1 (conj E1 C1))
            | exact (fun ef H => SIM ef (proj1 H) (proj2 H)) ]. }
        destruct X as (ts2 & ST2 & MS2).
        exists 5%nat, (Plug.plug fm_kq ts2), 1%nat. split.
        { eapply starN_step;
            [ exact (stepK_plug KT (Clight.globalenv q) fm_kq I ts0 t ts2 ST2) | apply starN_refl
            | symmetry; apply E0_right ]. }
        split; [left; lia | exact (fmk_in _ _ e le s2 ts2 MS2)].
    + invK. exists 3%nat, (Returnstate tv fm_kq tm), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_r3 _ _ e le j v tv m tm MI VI)]].
    + invK. exists 2%nat, (Returnstate tv fm_kq tm), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_r2 _ _ e le j v tv m tm MI VI)]].
    + invK. exists 1%nat, (Returnstate tv fm_kq tm), O.
      split; [apply starN_refl | split; [right; lia | exact (fmk_r1 _ _ e le j v tv m tm MI VI)]].
    + (* [p]'s [return]: the run of [q]'s tail *)
      invK.
      match goal with [ V : eval_expr _ _ _ _ (field_read _ _ _) _ |- _ ] =>
        destruct (field_read_inv _ _ _ _ _ _ _ _ V) as (bv & ov & y & LT & LY & ->); clear V end.
      rewrite PTree.gss in LT. injection LT; intros ->.
      match goal with [ SC : sem_cast _ _ _ _ = Some _ |- _ ] => apply sem_cast_u2s in SC; subst end.
      destruct (field_load_inject _ _ _ _ _ _ _ i k MI VI LY KOFF) as (b2 & o2 & -> & LOAD).
      destruct (Smallstep.star_starN (xmain_tail_K KT t1 t2 t3 get i unbox obj z (Clight.globalenv q) fm_fnq
        (create_undef_temps (fn_temps fm_fnq)) b2 o2 tm y LOAD GET UNBOX eq_refl)) as (n3 & Q3).
      exists O, (Returnstate (Vint (Int.repr (Int64.unsigned (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))))))
        Kstop tm), n3.
      split; [exact Q3 | split; [right; lia | apply fmk_fin]].
    + (* no step from a return to [Kstop] *)
      invK.
Time Qed.

(** THE FIELD MAIN TO THE EXPORT'S MAIN AT [sem_K], RUN FORM: every terminating run of [p]
    in [sem_K KT] is one of [q] with the same trace and result; the corollary of
    [field_main_sim_K] by [lean_forward_simulation_preserves_termination].  Every program
    pair and table meeting the section's premises. *)
Corollary field_main_runs_K : runs_K KT p q.
Proof. intros t r. exact (lean_forward_simulation_preserves_termination _ _ field_main_sim_K t r). Qed.

End FIELDMAIN_K.

(** THE FIELD MAIN BY THE CHECK AT [sem_K], IN SIMULATION FORM: when
    [FieldMain.field_call_adm_b] holds, the composite tables are equal, a list [rows] meets
    [Transport.row_ok] from [p] to [q] and lists each external of [A] with no contract in
    [KT], no builtin of [p] has a contract, the contracts of [KT] inject, and [get] and
    [unbox] are externals of [q] run by contracts of [KT] as [get_ext_K] and [unbox_ext_K],
    [sem_K KT p] has a forward simulation into [sem_K KT q] ([field_main_sim_K]).  Every
    program pair and table. *)
Theorem field_call_sim_K (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') (KT : SemK.ktable) obj get unbox p q :
  field_call_adm_b A eqd obj get unbox p q = true -> prog_comp_env q = prog_comp_env p ->
  Forall (Transport.row_ok p q) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (prog_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  get_ext_K KT (Clight.globalenv q) get obj -> unbox_ext_K KT (Clight.globalenv q) unbox obj ->
  lean_forward_simulation (SemK.sem_K KT function_entry1 p) (SemK.sem_K KT function_entry1 q).
Proof.
  unfold field_call_adm_b. intros B CENV ROWS INC BK KINJ GET UNBOX.
  destruct (main_fn p) as [fp|] eqn:MP; [|discriminate].
  destruct (main_fn q) as [fq|] eqn:MQ; [|discriminate].
  destruct (field_parts fp) as [[[[[[[tp g] targs] tres] cc] alp] k]|]; [|discriminate].
  destruct (xmain_parts fq) as [[[[[[t1 t2] t3] alq] i] z]|]; [|discriminate].
  apply andb_prop in B as [B KO]. apply andb_prop in B as [B ARGS].
  apply andb_prop in B as [B INIT]. apply andb_prop in B as [B NOEXT].
  apply andb_prop in B as [B COMMON]. apply andb_prop in B as [B SIDE].
  apply andb_prop in B as [FP FQ]. apply EQD in FP. apply EQD in FQ.
  apply Ptrofs.same_if_eq in KO.
  assert (PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (field_fn tp g targs (tobj obj) cc alp k)))).
  { unfold main_fn in MP. destruct ((prog_defmap p) ! (prog_main p)) as [[[f|]|]|]; try discriminate.
    injection MP; intros ->. rewrite FP. reflexivity. }
  assert (QMAIN : (prog_defmap q) ! (prog_main q) =
    Some (Gfun (Internal (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z)))).
  { unfold main_fn in MQ. destruct ((prog_defmap q) ! (prog_main q)) as [[[f|]|]|]; try discriminate.
    injection MQ; intros ->. rewrite FQ. reflexivity. }
  exact (field_main_sim_K eqd EQD KT p q g tp t1 t2 t3 get unbox obj targs cc alp alq k i z SIDE COMMON A rows
    NOEXT ROWS INC BK KINJ CENV (init_ok_b_sound q INIT) PMAIN QMAIN (args_b_sound _ _ _ ARGS) KO GET UNBOX).
Time Qed.

(** THE FIELD MAIN BY THE CHECK AT [sem_K], RUN FORM: under the premises of
    [field_call_sim_K], every terminating run of [p] in [sem_K KT] is one of [q] with the same
    trace and result; its corollary by [lean_forward_simulation_preserves_termination].
    Every program pair and table. *)
Corollary field_call_runs_K (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') (KT : SemK.ktable) obj get unbox p q :
  field_call_adm_b A eqd obj get unbox p q = true -> prog_comp_env q = prog_comp_env p ->
  Forall (Transport.row_ok p q) rows ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef (prog_builtins p) -> KT ef = None) ->
  (forall ef K, KT ef = Some K -> Bridge.SemKSimpl.k_inject K) ->
  get_ext_K KT (Clight.globalenv q) get obj -> unbox_ext_K KT (Clight.globalenv q) unbox obj ->
  runs_K KT p q.
Proof.
  intros B CENV ROWS INC BK KINJ GET UNBOX t r.
  exact (lean_forward_simulation_preserves_termination _ _
    (field_call_sim_K A rows eqd EQD KT obj get unbox p q B CENV ROWS INC BK KINJ GET UNBOX) t r).
Qed.

(** [lean_ctor_get] of a program [e] that has it as the external [EF_external "lean_ctor_get" _]
    at the type of the export's calls ([ext_named_b], computed per program) is run by its
    contract [HelperBodies.ctor_get_out] in every table of the family [SemKCallChain.field_h]
    (the five helpers at any identifiers and symbol environment) as [get_ext_K].  Every program, identifier
    pair and member of the family. *)
Lemma field_get_K bu ac cs cg ub se (e : program) get obj :
  ext_named_b e get "lean_ctor_get"%string (tobj obj :: Tint I32 Unsigned noattr :: nil) (tobj obj) = true ->
  get_ext_K (SemK.kt_of (Bridge.SemKCallChain.field_h bu ac cs cg ub se)) (Clight.globalenv e) get obj.
Proof.
  intros G. destruct (ext_named_ok _ _ _ _ _ G) as (b & sg & FS & FF).
  exists b, (EF_external "lean_ctor_get"%string sg), Bridge.HelperBodies.ctor_get_out.
  split; [exact FS |]. split; [exact FF |]. split; [reflexivity |].
  intros b' ofs n v m L PV. exists b', ofs, n.
  split; [reflexivity |]. split; [rewrite field_offset_eq; exact L |]. split; [exact PV |].
  split; reflexivity.
Time Qed.

(** [lean_unbox] of a program [e] that has it as the external [EF_external "lean_unbox" _] at
    the type of the export's calls is run by its contract [HelperBodies.unbox_out] in every table
    of the family [SemKCallChain.field_h] as [unbox_ext_K].  Every
    program, identifier pair and member of the family. *)
Lemma field_unbox_K bu ac cs cg ub se (e : program) unbox obj :
  ext_named_b e unbox "lean_unbox"%string (tobj obj :: nil) (Tlong Unsigned noattr) = true ->
  unbox_ext_K (SemK.kt_of (Bridge.SemKCallChain.field_h bu ac cs cg ub se)) (Clight.globalenv e) unbox obj.
Proof.
  intros U. destruct (ext_named_ok _ _ _ _ _ U) as (b & sg & FS & FF).
  exists b, (EF_external "lean_unbox"%string sg), Bridge.HelperBodies.unbox_out.
  split; [exact FS |]. split; [exact FF |]. split; [reflexivity |].
  intros vargs v m (y & -> & ->). exists y.
  split; [reflexivity |]. split; [reflexivity |]. split; [| reflexivity].
  change (Int.repr 1) with Int.one. rewrite Int.unsigned_one. reflexivity.
Time Qed.

(** * K33 at ccomp's export of WrapOfWrap.c *)

(** FrontendTable's [table_lazy] (c5.sh's transparent constants and [lazy]). *)
Local Ltac wrapof_lazy := Bridge.FrontendTable.table_lazy.

Local Abbreviation wr := (Frontend.FrontendCompare.export_renaming Bridge.NamesWrapOfWrap.names).
Local Abbreviation X_obj := HelperExports.ExportWrapOfWrap.__884.
Local Abbreviation X_get := HelperExports.ExportWrapOfWrap._lean_ctor_get.
Local Abbreviation X_unbox := HelperExports.ExportWrapOfWrap._lean_unbox.
Local Abbreviation LW_input := Bridge.ImportStep.BridgeWrapOf_wrapOfInput.
Local Abbreviation LW_main := Bridge.ImportStep.BridgeWrapOf_wrapOfFieldMain.
Local Abbreviation LW_id := Bridge.ImportStep.BridgeShortPath_entryIdentifier.
Local Abbreviation LW_x7 := (Bridge.Expr.uint32_to_lean (Integers.Int.repr 7)).

(** In [wrapof_all], [lean_ctor_get] and [lean_unbox] are the externals [EF_external
    "lean_ctor_get" _] and [EF_external "lean_unbox" _] at the types of the export's calls
    (computed).  One program. *)
Lemma wrapof_ext_helpers :
  ext_named_b Bridge.FrontendTable.wrapof_all (wr X_get) "lean_ctor_get"%string
    (tobj (wr X_obj) :: Tint I32 Unsigned noattr :: nil) (tobj (wr X_obj)) &&
  ext_named_b Bridge.FrontendTable.wrapof_all (wr X_unbox) "lean_unbox"%string
    (tobj (wr X_obj) :: nil) (Tlong Unsigned noattr) = true.
Proof. vm_compute. reflexivity. Time Qed.

(** [lean_ctor_get] of [wrapof_all] is run by its contract [HelperBodies.ctor_get_out] in
    [kt_of wrapof_h] as [get_ext_K]: [field_get_K] at [SemKCallChain.wrapof_h_field] and
    [wrapof_ext_helpers].  One program. *)
Lemma wrapof_get_K :
  get_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr X_get) (wr X_obj).
Proof.
  rewrite Bridge.SemKCallChain.wrapof_h_field.
  exact (field_get_K _ _ _ _ _ _ _ _ _ (proj1 (andb_prop _ _ wrapof_ext_helpers))).
Time Qed.

(** [lean_unbox] of [wrapof_all] is run by its contract [HelperBodies.unbox_out] in
    [kt_of wrapof_h] as [unbox_ext_K]: [field_unbox_K] at [SemKCallChain.wrapof_h_field] and
    [wrapof_ext_helpers].  One program. *)
Lemma wrapof_unbox_K :
  unbox_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr X_unbox) (wr X_obj).
Proof.
  rewrite Bridge.SemKCallChain.wrapof_h_field.
  exact (field_unbox_K _ _ _ _ _ _ _ _ _ (proj2 (andb_prop _ _ wrapof_ext_helpers))).
Time Qed.

(** THE MAIN CHECK AT [wrapof_all] (computed): [FieldMain.field_call_adm_b] from
    [wrapof_swap cq] (the translation's field main) to [wrapof_all] (the export's [main]) at the
    object tag and the helpers [lean_ctor_get] and [lean_unbox] of the renamed export, and no
    builtin of [wrapof_swap cq] has a contract in [kt_of wrapof_h].  One program. *)
Lemma wrapof_main_check cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.FieldMain.field_call_adm_b Bridge.FrontendTable.wrapof_A Frontend.FrontendCompare.globdef_b (wr X_obj)
    (wr X_get) (wr X_unbox) (Bridge.FrontendTable.wrapof_swap cq) Bridge.FrontendTable.wrapof_all &&
  kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (prog_builtins (Bridge.FrontendTable.wrapof_swap cq)) = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) with
    | Errors.OK cq' =>
        Bridge.FieldMain.field_call_adm_b Bridge.FrontendTable.wrapof_A Frontend.FrontendCompare.globdef_b
          (wr X_obj) (wr X_get) (wr X_unbox) (Bridge.FrontendTable.wrapof_swap cq') Bridge.FrontendTable.wrapof_all &&
        kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (prog_builtins (Bridge.FrontendTable.wrapof_swap cq'))
    | Errors.Error _ => false end = true) by wrapof_lazy.
  rewrite P in H. exact H.
Time Qed.

(** No builtin of [wrapof_swap cq] is an [EF_external] (computed), so none has a contract in
    a table with no contract outside [EF_external] ([kt_none_b_no_ext]).  One program. *)
Lemma wrapof_swap_builtins cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  forallb ef_not_external (prog_builtins (Bridge.FrontendTable.wrapof_swap cq)) = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) with
    | Errors.OK cq' => forallb ef_not_external (prog_builtins (Bridge.FrontendTable.wrapof_swap cq'))
    | Errors.Error _ => false end = true) by wrapof_lazy.
  rewrite P in H. exact H.
Time Qed.

(** K33, THE MAIN CALL AT [sem_K] AT CCOMP'S EXPORT: for each translation [cq] of wrapOf's
    field main at the word 7, every terminating run of [FrontendTable.wrapof_swap cq] in
    [sem_K (kt_of wrapof_h)] is a run of [FrontendTable.wrapof_all] with the same trace and
    result: [field_call_runs_K] at [wrapof_main_check], [A = FrontendTable.wrapof_A], no row
    (the three externals of [A] have contracts in [wrapof_h]), [SemKWrapOf.wrapof_inject],
    [wrapof_get_K] and [wrapof_unbox_K].  SemKExport's MAIN, with no premise.  One program
    pair. *)
Theorem wrapof_main_runs_K : forall cq,
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
      (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))) = OK cq ->
  runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Bridge.FrontendTable.wrapof_swap cq) Bridge.FrontendTable.wrapof_all.
Proof.
  intros cq P. pose proof (wrapof_main_check cq P) as H. apply andb_prop in H as [C B].
  apply (field_call_runs_K Bridge.FrontendTable.wrapof_A nil Frontend.FrontendCompare.globdef_b
    Frontend.Globals.globdef_b_eq (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (wr X_obj) (wr X_get) (wr X_unbox)
    (Bridge.FrontendTable.wrapof_swap cq) Bridge.FrontendTable.wrapof_all C
    (eq_sym (Bridge.FrontendTable.swap_comp_env cq Bridge.FrontendTable.wrapof_all)) (Forall_nil _)).
  - intros ef I N. exfalso. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - exact (kt_none_b_sound _ _ B).
  - exact Bridge.SemKWrapOf.wrapof_inject.
  - exact wrapof_get_K.
  - exact wrapof_unbox_K.
Time Qed.

(** * At ccomp's export of CallChainWrap.c *)

Local Abbreviation cr := (Frontend.FrontendCompare.export_renaming Bridge.NamesCallChainWrap.names).
Local Abbreviation C_obj := HelperExports.ExportCallChainWrap.__884.
Local Abbreviation C_get := HelperExports.ExportCallChainWrap._lean_ctor_get.
Local Abbreviation C_unbox := HelperExports.ExportCallChainWrap._lean_unbox.
Local Abbreviation CC_input := Bridge.CallChainImport.BridgeCallChain_callChainInput.
Local Abbreviation CC_main := Bridge.CallChainImport.BridgeCallChain_topFieldMain.
Local Abbreviation CC_x7 := (Bridge.ImportStep.UInt8_ofNat (Lean.Nat_of_N 7%N)).

(** In [CallChainTable.callchain_all_K] (ccomp's export of CallChainWrap.c with the four helpers of
    [SemKCallChain.callchain_h] external, renamed), [lean_ctor_get] and [lean_unbox] are the
    externals [EF_external "lean_ctor_get" _] and [EF_external "lean_unbox" _] at the types of the
    export's calls (computed).  One program. *)
Lemma callchain_ext_helpers :
  ext_named_b Bridge.CallChainTable.callchain_all_K (cr C_get) "lean_ctor_get"%string
    (tobj (cr C_obj) :: Tint I32 Unsigned noattr :: nil) (tobj (cr C_obj)) &&
  ext_named_b Bridge.CallChainTable.callchain_all_K (cr C_unbox) "lean_unbox"%string
    (tobj (cr C_obj) :: nil) (Tlong Unsigned noattr) = true.
Proof. vm_compute. reflexivity. Time Qed.

(** [lean_ctor_get] of [callchain_all_K] is run by its contract [HelperBodies.ctor_get_out] in
    [kt_of callchain_h] as [get_ext_K]: [field_get_K] at [callchain_ext_helpers].  One program. *)
Corollary callchain_get_K :
  get_ext_K (SemK.kt_of Bridge.SemKCallChain.callchain_h) (Clight.globalenv Bridge.CallChainTable.callchain_all_K)
    (cr C_get) (cr C_obj).
Proof. exact (field_get_K _ _ _ _ _ _ _ _ _ (proj1 (andb_prop _ _ callchain_ext_helpers))). Qed.

(** [lean_unbox] of [callchain_all_K] is run by its contract [HelperBodies.unbox_out] in
    [kt_of callchain_h] as [unbox_ext_K]: [field_unbox_K] at [callchain_ext_helpers].  One
    program. *)
Corollary callchain_unbox_K :
  unbox_ext_K (SemK.kt_of Bridge.SemKCallChain.callchain_h) (Clight.globalenv Bridge.CallChainTable.callchain_all_K)
    (cr C_unbox) (cr C_obj).
Proof. exact (field_unbox_K _ _ _ _ _ _ _ _ _ (proj2 (andb_prop _ _ callchain_ext_helpers))). Qed.

(** THE MAIN CHECK AT [callchain_all_K] (computed, as [wrapof_main_check]): [FieldMain.field_call_adm_b]
    from [CallChainTable.callchain_swap_K cq] (the translation's field main of [top] at the byte 7)
    to [callchain_all_K] (the export's [main] [lean_unbox (lean_ctor_get (top 7, 0))]) at the
    object tag and the helpers [lean_ctor_get] and [lean_unbox] of the renamed export, and no
    builtin of [callchain_swap_K cq] has a contract in [kt_of callchain_h].  One program. *)
Lemma callchain_main_check cq : Bridge.FrontendEntry.main_program CC_input LW_id (CC_main CC_x7) = Errors.OK cq ->
  Bridge.FieldMain.field_call_adm_b Bridge.CallChainTable.callchain_A Frontend.FrontendCompare.globdef_b (cr C_obj)
    (cr C_get) (cr C_unbox) (Bridge.CallChainTable.callchain_swap_K cq) Bridge.CallChainTable.callchain_all_K &&
  kt_none_b (SemK.kt_of Bridge.SemKCallChain.callchain_h) (prog_builtins (Bridge.CallChainTable.callchain_swap_K cq)) = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program CC_input LW_id (CC_main CC_x7) with
    | Errors.OK cq' =>
        Bridge.FieldMain.field_call_adm_b Bridge.CallChainTable.callchain_A Frontend.FrontendCompare.globdef_b
          (cr C_obj) (cr C_get) (cr C_unbox) (Bridge.CallChainTable.callchain_swap_K cq') Bridge.CallChainTable.callchain_all_K &&
        kt_none_b (SemK.kt_of Bridge.SemKCallChain.callchain_h) (prog_builtins (Bridge.CallChainTable.callchain_swap_K cq'))
    | Errors.Error _ => false end = true) by Bridge.FrontendTable.table_lazy.
  rewrite P in H. exact H.
Time Qed.
