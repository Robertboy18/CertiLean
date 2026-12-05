(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Step 3 of the setters, (c): the Lean run of a translation is a real run of the program with the setters it calls internal

  SetterK.v proves [SetterK.stepK_run_terminates]: a run of [SemK.stepK KT] at [cq] to a final
  state is a [Clight.step1] run of [cq'] (the program with the store setters of lean.h
  ([HelperSetters.lean_setters]) selected by [P] internal) to a final state with the same
  word, at every table [KT] with a contract at each setter ([KT_SET]) whose outcomes at a
  selected setter are its Clight assignment and elsewhere external calls ([KT_OUT]), along an
  invariant of the run at whose external call states every setter called is selected.
  SemKLean.v proves [SemKLean.main_runs_terminates_lean]: the translation [cq] of every
  zero-parameter [main] terminates in [SemK.sem_K (SemKLean.kt_lean T (globalenv cq))
  function_entry1 cq] at every contract table [T].  This file joins them at [T :=
  ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem], with no
  external [SetterContracts] premise (that [external_functions_sem] allows the setters'
  assignments); conditional on [setters_internal
  P cq cq'] at the translation [cq], a premise on the bodies in [cq'] of the setters the run
  calls:

  - (c1) [runtime_table_out]: [SemKLean.kt_lean] of that table meets [KT_OUT] at every program
    pair, from the three records at [external_functions_sem] and no setter name in [inits]:
    [ContractEntry.runtime_table_allows] at [external_functions_sem] ([SetterK.setter_of]
    finds the setter at its name, [setter_of_name]).  [runtime_table_set]: it meets [KT_SET].
    [runtime_premises_es]: the premises of [ContractEntry.runtime_table_allows] hold at once at
    the semantics [Satisfiable.ES inits], with CompCert's [extcall_properties], at every list
    [inits] of initializer names ([ContractEntry.setter_not_init]).
  - (c2) [setters_internal P cq cq']: some body family [cb] runs as the setters selected by
    [P] in [cq'] ([HelperSetters1.setter_runs1]) and [cq'] is [cq] with the selected setters'
    externals replaced by bodies that run as [cb s] does ([SemK.internalized_K] at
    [SetterK.setter_kv P]).  [setters_internal_export]: at all nine ([P = fun _ => true]) it
    holds at ccomp-cert's Clight export of Setters.c ([ExportSetters.prog], before SimplLocals,
    the nine bodies of lean.h) and [export_cq], that program with the nine setters as
    externals ([CallsAdmitted.ext_prog]), from [CheckSetters1.setters_export_run1];
    [export_not_volatile]: the export has no volatile global variable.
  - (c2') [setters_internal_of]: at all nine, at [cq' = setters_of k cq] (the
    program [cq] with lean.h's bodies at the setters' symbols [k]) wherever the boolean
    [setters_cond k cq] holds; SatisfiableSet.v evaluates it to [true] at the export pair.
  - (c2'') THE SETTERS A RUN CALLS: [setters_internal_none],
    every program has the empty selection internal in itself ([cq' = cq]);
    [wrapof_adm_no_setter], wrapOf's check [SemKFront.wrapof_field_adm] admits no setter; THE
    WITNESS AT THE TRANSLATION [wrapof_setters_internal]: at wrapOf's field entry (every word
    [x]; its [main] calls [lean_alloc_ctor] and [lean_ctor_set], no setter), [bridge_check]
    at [wrapof_field_adm], the empty selection at every setter it admits, [setters_internal
    (fun _ => false) cq cq] and no volatile global variable.
  - (c3) [main_runs_terminates_setters]: for every zero-parameter [main] whose translation [cq]
    passes [bridge_check] at [R] and runs ([MainRunsAt]) at the contract runtime of that
    table, and every selection [P] that holds at every setter [R] admits, at every [cq'] with
    [setters_internal P cq cq'] and no volatile global variable, [cq'] has a [Clight.step1]
    run from an initial state, with no event, to a final state with Lean's word (the run's
    invariant is [SemKFront.run_inv cq]).
  - (c4) THE REAL RUN AT A TRANSLATION: [contract_runtime_mono] and
    [runtime_table_rules], wrapOf's three rules at [runtime_table] from those at
    [HelperAlloc.record_table]; [wrapof_field_terminates_setters], at every word [x] the
    translation of wrapOf's field entry has a [Clight.step1] run, with no event, to a final
    state with the word [x]: (c3) at [cq' = cq], its premise on the setters discharged there
    by [wrapof_setters_internal], from the imported statement [Box FieldRunsOfRules];
    [tone_entry_terminates_setters], the same at the tone entry's translation (which declares
    the nine setters and whose check admits no external), to the word [20], from [Box
    ToneEntryRuns].

  Scope: (c1) every initializer list with no setter name, helper relation and program pair;
  [runtime_premises_es] one semantics at every list of initializer names; (c2')
  [setters_internal_of] every program and identifiers; (c2'') [setters_internal_none] every
  program, [wrapof_setters_internal] one program (wrapOf's field entry), every word; (c3)
  every zero-parameter program, check, selection, such list and every [cq'] with
  [setters_internal] and no volatile definition; [setters_internal_export] and
  [export_not_volatile] one program pair (the export); (c4) [wrapof_field_terminates_setters]
  one program (wrapOf's field entry), every word, and [tone_entry_terminates_setters] one
  program, both conditional on the three records, no setter name in [inits] and
  [SetterInject.es_inject] at [external_functions_sem] and [inline_assembly_sem] (satisfiable
  together at [Satisfiable.ES inits], [runtime_premises_es]) and on an imported Lean statement
  that Lean's kernel proves.  The premise [setters_internal P cq
  cq'] of (c3) is satisfiable at a translation: at wrapOf's field entry, at [P = fun _ =>
  false] and [cq' = cq] ([wrapof_setters_internal]).  Not proved: at a translation whose run
  calls a setter (its [cq'] needs the setters' callees [lean_ctor_obj_cptr], [lean_to_ctor]
  and [lean_to_closure] and lean.h's composites as definitions of [cq], which a translation
  does not have, since [internalized_K] keeps the definitions and composites of [cq]).
  [main_runs_terminates_setters] takes the premises
  [SetterInject.es_inject external_functions_sem] and [SetterInject.es_inject
  inline_assembly_sem] (the clauses ec_mem_inject and ec_valid_block, at
  [SetterInject.ext_sim_self] through [SetterK.stepK_run_terminates]) in place of CompCert's
  axioms [Events.external_functions_properties] and [Events.inline_assembly_properties];
  [runtime_premises_es] gives the first at [Satisfiable.ES inits] with the other premises,
  [SetterInject.es_inject_exists] both at a concrete family.  Every result of this file is
  checked against compose/trusted-assumptions.txt. *)

From Stdlib Require Import String List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Globalenvs Events.
From compcert Require Import Smallstep Ctypes Cop Clight.
From compcert Require Behaviors Asm SimplLocals Compiler.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory Bridge.Statement Bridge.Layout Bridge.External Bridge.Initial Bridge.BackendCertificateSemantics Bridge.BridgeCheck Bridge.ShortPath Bridge.ContractEntry.
Require Import Bridge.HelperSetters Bridge.HelperSetters1.
Require Bridge.SemK Bridge.CallsAdmitted Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.SetterK Bridge.SemKLean Bridge.KeepOpt Bridge.EntryCheck Bridge.SemKFront Bridge.ToneEntry.
Require Bridge.ExportSetters Bridge.CheckSetters Bridge.CheckSetters1 Bridge.Satisfiable.

Module L := Bridge.ImportStep.
Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * (c1) The runtime's table at the setters *)

(** [SetterK.setter_of] finds every setter of [lean_setters] at its name, at every signature. *)
Lemma setter_of_name s sg : In s lean_setters -> SetterK.setter_of (EF_external (set_name s) sg) = Some s.
Proof.
  intros I.
  change (SetterK.setter_of (EF_external (set_name s) sg))
    with (find (fun s' => String.eqb (set_name s') (set_name s)) lean_setters).
  destruct (find (fun s' => String.eqb (set_name s') (set_name s)) lean_setters) as [s'|] eqn:F.
  - apply find_some in F as [I' E]. cbv beta in E. apply String.eqb_eq in E. f_equal.
    exact (setter_name_inj s' s I' I E).
  - exfalso. pose proof (find_none _ _ F s I) as N. cbv beta in N. rewrite String.eqb_refl in N.
    discriminate N.
Qed.

(** [SetterK]'s premise [KT_SET] at [SemKLean.kt_lean]: a contract at each setter, at every
    contract table and symbol environment. *)
Lemma runtime_table_set T se : forall ef s, SetterK.setter_of ef = Some s -> SemKLean.kt_lean T se ef <> None.
Proof.
  intros ef s SO. destruct (SetterK.setter_of_some ef s SO) as [_ [sg ->]].
  cbv [SemKLean.kt_lean]. discriminate.
Qed.

(** (c1) [SetterK]'s premise [KT_OUT] AT THE RUNTIME's TABLE: at [SemKLean.kt_lean] of
    [ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem] in
    [globalenv cq], every outcome of the contract of a setter is the setter's Clight assignment
    in [globalenv cq'], and every outcome of another contract is an outcome of the external
    call in [globalenv cq]: [ContractEntry.runtime_table_allows] at [external_functions_sem],
    from its premises, the three records there and no setter name in [inits].  Every
    initializer list, helper relation and program pair. *)
Lemma runtime_table_out inits init_run mark_run io_error (cq cq': Clight.program) :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall s, In s lean_setters -> ~ In (set_name s) inits) ->
  forall ef K vargs m t v m',
  SemKLean.kt_lean (ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem)
    (Clight.globalenv cq) ef = Some K ->
  K vargs m t v m' ->
  match SetterK.setter_of ef with
  | Some s => exists b o i x, vargs = set_args s (Vptr b o) i x /\ val_casted x (set_vty s) /\
      t = E0 /\ v = Vundef /\
      assign_loc (Clight.globalenv cq') (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m'
  | None => external_call ef (Clight.globalenv cq) vargs m t v m'
  end.
Proof.
  intros Rc Mi Rh NI ef K vargs m t v m' KE KV.
  assert (X: exists n sg, ef = EF_external n sg)
    by (destruct ef; cbv [SemKLean.kt_lean] in KE; try discriminate KE; do 2 eexists; reflexivity).
  destruct X as (n & sg & ->). cbv [SemKLean.kt_lean] in KE. injection KE as <-.
  destruct (runtime_table_allows inits init_run mark_run io_error external_functions_sem Rc Mi Rh NI n sg _
    vargs m t v m' KV) as [(s & b & o & i & x & I & <- & <- & VA & VC & T & V & AS)|(NS & E)].
  - rewrite (setter_of_name s (set_sig s) I). exists b, o, i, x.
    exact (conj VA (conj VC (conj T (conj V (AS _))))).
  - destruct (SetterK.setter_of (EF_external n sg)) as [s|] eqn:SO; [|exact E].
    exfalso. destruct (SetterK.setter_of_some _ _ SO) as [I [sg' E']]. apply (NS s I). congruence.
Qed.

(** THE PREMISES OF [ContractEntry.runtime_table_allows] HOLD AT ONE SEMANTICS: at every list
    [inits] of initializer names (each begins with [initialize_]), the semantics
    [Satisfiable.ES inits] has CompCert's [extcall_properties] at every name and signature
    ([Satisfiable.es_properties]), so the injection property of the setter route
    ([SetterInject.es_inject], by [SetterInject.es_inject_of]), and the three records, with [init_box0] and [mark_scalar] at
    every [io_error] ([Satisfiable.es_runtime_contracts], [es_initializer_contracts],
    [es_helper_contracts]), and no setter name is in [inits] ([ContractEntry.setter_not_init]).
    One semantics at every such list; it is not [external_functions_sem], the Parameter at
    which (c1) and (c3) state the records. *)
Corollary runtime_premises_es inits : Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  (forall name sg, extcall_properties (Satisfiable.ES inits name sg) sg) /\
  SetterInject.es_inject (Satisfiable.ES inits) /\
  LeanRuntimeContracts.LeanRuntimeContracts (Satisfiable.ES inits) /\
  LeanRuntimeContracts.ModuleInitializerContracts inits (Satisfiable.ES inits) /\
  (forall io_error, LeanRuntimeHelpers.LeanRuntimeHelperContracts LeanRuntimeHelpers.init_box0
     LeanRuntimeHelpers.mark_scalar io_error (Satisfiable.ES inits)) /\
  (forall s, In s lean_setters -> ~ In (set_name s) inits).
Proof.
  intros F. exact (conj (Satisfiable.es_properties inits)
    (conj (SetterInject.es_inject_of _ (Satisfiable.es_properties inits))
    (conj (Satisfiable.es_runtime_contracts inits)
    (conj (Satisfiable.es_initializer_contracts inits F)
      (conj (Satisfiable.es_helper_contracts inits) (setter_not_init inits F)))))).
Qed.

(** * (c2) The program with the setters internal *)

(** [cq'] is [cq] with the setters selected by [P] internal: some body family [cb] runs as the
    selected setters in [cq'] ([HelperSetters1.setter_runs1]), and every definition of [cq'] is
    the one of [cq], except that an external of a selected setter [s] may be a function of its
    type whose body runs as [cb s] does ([SemK.internalized_K] at [SetterK.setter_kv P]).
    [P] is the selection of the setters a run calls ([main_runs_terminates_setters]);
    [fun _ => true] selects all nine. *)
Definition setters_internal (P: setter -> bool) (cq cq': Clight.program) : Prop :=
  exists cb: setter -> Clight.function,
    (forall s, In s lean_setters -> P s = true -> setter_runs1 (Clight.globalenv cq') s (cb s)) /\
    SemK.internalized_K function_entry1 (SetterK.setter_kv P (Clight.globalenv cq') cb) cq cq'.

Lemma forall2_combine_in {A B: Type} (P: A -> B -> Prop) l l' :
  Forall2 P l l' -> forall a b, In (a, b) (combine l l') -> P a b.
Proof.
  induction 1 as [|x y l1 l2 Pxy F IH]; cbn; [intros a b []|].
  intros a b [E|I]; [injection E as <- <-; exact Pxy | exact (IH a b I)].
Qed.

Lemma forall2_combine_left {A B: Type} (P: A -> B -> Prop) l l' :
  Forall2 P l l' -> forall a, In a l -> exists b, In (a, b) (combine l l').
Proof.
  induction 1 as [|x y l1 l2 Pxy F IH]; cbn; [intros a []|].
  intros a [<-|I]; [exists y; left; reflexivity | destruct (IH a I) as (b & IB); exists b; right; exact IB].
Qed.

Lemma ext_find_in: forall t id fd, CallsAdmitted.ext_find t id = Some fd -> In (id, fd) t.
Proof.
  induction t as [|[j g] t IH]; cbn; intros id fd F; [discriminate F|].
  destruct (Pos.eqb id j) eqn:E.
  - apply Pos.eqb_eq in E. subst j. injection F as <-. left. reflexivity.
  - right. exact (IH _ _ F).
Qed.

(** The export's entries, each setter of [lean_setters] with the identifiers of
    [CheckSetters.exported] (symbol, index and value parameters). *)
Definition export_pairs : list (setter * (ident * ident * ident)) :=
  combine lean_setters (map entry_ids CheckSetters.exported).

Definition export_ids (s: setter) : ident * ident * ident :=
  match find (fun p => String.eqb (set_name (fst p)) (set_name s)) export_pairs with
  | Some (_, e) => e
  | None => (xH, xH, xH)
  end.

(** The body of each setter at the export: [HelperSetters1.setter1_fn] at its identifiers. *)
Definition export_cb (s: setter) : Clight.function :=
  let '(_, i, v) := export_ids s in
  setter1_fn s ExportSetters._o i v ExportSetters._t'1 ExportSetters.__884 ExportSetters._lean_ctor_obj_cptr
    ExportSetters._lean_to_closure ExportSetters.__899 ExportSetters._m_objs ExportSetters._m_tag.

(** The table of the nine setters' externals at their symbols. *)
Definition export_table : list (ident * fundef) :=
  map (fun s => (fst (fst (export_ids s)),
    CallsAdmitted.ext_fd (EF_external (set_name s) (set_sig s)) (export_cb s))) lean_setters.

(** The export with the nine setters as externals of their signatures. *)
Definition export_cq : Clight.program := CallsAdmitted.ext_prog export_table ExportSetters.prog.

Lemma export_ids_in s : In s lean_setters -> In (s, export_ids s) export_pairs.
Proof.
  intros I. unfold export_ids.
  destruct (find (fun p => String.eqb (set_name (fst p)) (set_name s)) export_pairs) as [[s' e]|] eqn:F.
  - apply find_some in F as [I' E]. cbv beta in E. cbn [fst] in E. apply String.eqb_eq in E.
    assert (s' = s) as ->
      by exact (setter_name_inj s' s (in_combine_l lean_setters (map entry_ids CheckSetters.exported) s' e I') I E).
    exact I'.
  - exfalso. destruct (forall2_combine_left _ _ _ CheckSetters1.setters_export_run1 s I) as (b & IB).
    pose proof (find_none _ _ F (s, b) IB) as N. cbv beta in N. cbn [fst] in N.
    rewrite String.eqb_refl in N. discriminate N.
Qed.

Lemma export_run s : In s lean_setters ->
  at_sym (Clight.globalenv ExportSetters.prog) (fst (fst (export_ids s))) (export_cb s) /\
  setter_runs1 (Clight.globalenv ExportSetters.prog) s (export_cb s).
Proof.
  intros I.
  pose proof (forall2_combine_in _ _ _ CheckSetters1.setters_export_run1 s (export_ids s) (export_ids_in s I)) as R.
  revert R. unfold export_cb. destruct (export_ids s) as [[id i] v]. intros R. exact R.
Qed.

Lemma export_norepet : list_norepet (prog_defs_names ExportSetters.prog).
Proof.
  assert (B: proj_sumbool (list_norepet_dec ident_eq (prog_defs_names ExportSetters.prog)) = true)
    by (vm_compute; reflexivity).
  destruct (list_norepet_dec ident_eq (prog_defs_names ExportSetters.prog)); [assumption | discriminate B].
Qed.

(** At a program whose definitions have distinct names, a function that [at_sym] finds at the
    symbol [id] is the definition of [p] at [id].  Every program (stated at a variable program,
    so that no conversion unfolds the global environment of the export). *)
Lemma at_sym_def (p: Clight.program) id f g :
  list_norepet (prog_defs_names p) -> at_sym (Clight.globalenv p) id f -> In (id, g) (prog_defs p) ->
  g = Gfun (Internal f).
Proof.
  intros NR (b & S & FP) IG.
  assert (D1: (prog_defmap p) ! id = Some (Gfun (Internal f))).
  { apply Genv.find_def_symbol. exists b. split; [exact S|]. apply Genv.find_funct_ptr_iff. exact FP. }
  rewrite (prog_defmap_norepet _ _ _ NR IG) in D1. congruence.
Qed.

Lemma export_bodies :
  SemK.ext_bodies_K function_entry1 (SetterK.setter_kv (fun _ => true) (Clight.globalenv ExportSetters.prog) export_cb)
    export_table ExportSetters.prog.
Proof.
  intros id fd g F IG.
  apply ext_find_in in F. unfold export_table in F. apply in_map_iff in F as (s & E & I).
  injection E as <- <-.
  destruct (export_run s I) as [A _].
  exists (export_cb s). split.
  - exact (at_sym_def ExportSetters.prog _ _ g export_norepet A IG).
  - unfold CallsAdmitted.ext_fd. eapply SemK.ik_body.
    + unfold SetterK.setter_kv. rewrite (setter_of_name s (set_sig s) I). cbv beta iota. reflexivity.
    + reflexivity.
    + intros vargs m t v m' k (-> & -> & RUN) KC. exact (RUN k KC).
Qed.

Lemma export_kt_none :
  SemK.kt_none (SetterK.setter_kv (fun _ => true) (Clight.globalenv ExportSetters.prog) export_cb)
    (Ctypes.prog_defs ExportSetters.prog) = true.
Proof. vm_compute. reflexivity. Qed.

(** (c2) AT THE EXPORT: [setters_internal] at all nine holds at [export_cq] and ccomp-cert's Clight export of
    Setters.c ([ExportSetters.prog], the program before SimplLocals, whose nine setters are the
    bodies of lean.h): the bodies [export_cb] run as the setters there
    ([CheckSetters1.setters_export_run1]) and the export is [export_cq] with the nine externals
    replaced by them ([SemK.ext_internalized_K]).  One program pair. *)
Theorem setters_internal_export : setters_internal (fun _ => true) export_cq ExportSetters.prog.
Proof.
  exists export_cb. split.
  - intros s I _. exact (proj2 (export_run s I)).
  - unfold export_cq. exact (SemK.ext_internalized_K function_entry1 _ ExportSetters.prog export_table export_bodies export_kt_none).
Qed.

(** The export has no volatile global variable (the premise of (c3) on [cq']), by evaluation.
    One program. *)
Lemma export_not_volatile :
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs ExportSetters.prog) = true.
Proof. vm_compute. reflexivity. Qed.

(** * (c2') The program with the nine setters internal, constructed from a program

    [setters_of k cq] is [cq] with the definition at each setter's symbol of [k] replaced by
    that setter's body before SimplLocals ([HelperSetters1.setter1_fn] at the identifiers
    [k]); [setters_internal_of]: [setters_internal (fun _ => true) cq (setters_of k cq)] holds
    at every [cq] and [k] where the boolean [setters_cond k cq] is [true] (satisfiable:
    [SatisfiableSet.setters_cond_export], at ccomp-cert's export pair).  The condition asks
    [setters1_ok] at [setters_of k cq], so lean.h's composites and the setters' callees
    [lean_ctor_obj_cptr], [lean_to_ctor] and [lean_to_closure] as definitions of [cq]; a
    translation has neither (WrapOf's has only the OnceCell composite), so at a translation the
    selection of the setters a run calls ((c2''), [setters_internal_none]) is the route. *)

(** [internalized_K] from a program [p] with externals to [CallsAdmitted.ext_prog t p], the
    program with the table's functions in their place: at each identifier of [t] the definition
    of [p] is an external that the table's internal function [internalizes_K] in the global
    environment of [ext_prog t p], and every other definition has no contract in [KT].  The
    reverse of [SemK.ext_internalized_K]; every entry, table of contracts, program and table. *)
Lemma int_internalized_K fe KT (p: Clight.program) t :
  (forall id fd g, CallsAdmitted.ext_find t id = Some fd -> In (id, g) (prog_defs p) ->
     exists ef targs tres cc f, g = Gfun (External ef targs tres cc) /\ fd = Internal f /\
       SemK.internalizes_K fe KT (Clight.globalenv (CallsAdmitted.ext_prog t p))
         (External ef targs tres cc) (Internal f)) ->
  (forall d, In d (prog_defs p) -> CallsAdmitted.ext_find t (fst d) = None -> SemK.kt_none_def KT d = true) ->
  SemK.internalized_K fe KT p (CallsAdmitted.ext_prog t p).
Proof.
  intros D KN. split; [|reflexivity].
  unfold Linking.match_program, Linking.match_program_gen.
  split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program p)) with (prog_defs p).
  change (AST.prog_defs (program_of_program (CallsAdmitted.ext_prog t p)))
    with (map (CallsAdmitted.ext_def t) (prog_defs p)).
  revert D KN. generalize (prog_defs p) as l.
  induction l as [|[i g] l IH]; intros D KN; cbn [map]; constructor.
  - unfold CallsAdmitted.ext_def; cbn [fst snd]. destruct (CallsAdmitted.ext_find t i) as [fd|] eqn:E.
    + destruct (D i fd g E (or_introl eq_refl)) as (ef & targs & tres & cc & f & -> & -> & I).
      split; [reflexivity|]. econstructor; [apply Linking.linkorder_refl | exact I].
    + pose proof (KN (i, g) (or_introl eq_refl) E) as K1.
      split; [reflexivity|]. destruct g as [[f|ef targs tres cc]|v].
      * econstructor; [apply Linking.linkorder_refl|]. apply SemK.ik_same. intros ? ? ? ? EQ. discriminate EQ.
      * econstructor; [apply Linking.linkorder_refl|]. apply SemK.ik_same. intros ef' ? ? ? EQ.
        injection EQ as <- _ _ _. cbn [SemK.kt_none_def snd] in K1.
        revert K1. destruct (KT ef); intros K1; [discriminate K1 | reflexivity].
      * constructor. destruct v; constructor; reflexivity.
  - apply IH.
    + intros id fd g' E H. exact (D id fd g' E (or_intror H)).
    + intros d H E. exact (KN d (or_intror H) E).
Qed.

(** The identifiers of [HelperSetters1.setters1_ok], in its order, and the list of the nine
    setters' symbols with their index and value parameters ([si_l], in the order of
    [lean_setters]). *)
Record setter_ids := mk_setter_ids {
  si_o: ident; si_t1: ident; si_obj: ident; si_cobj: ident; si_clo: ident; si_rc: ident;
  si_cs: ident; si_other: ident; si_tag: ident; si_chdr: ident; si_hdr: ident; si_fn: ident;
  si_ar: ident; si_nf: ident; si_objs: ident; si_cptr: ident; si_tc: ident; si_tctor: ident;
  si_po: ident; si_pt: ident; si_l: list (ident * ident * ident) }.

(** The entry of the setter [s] in [si_l k] (symbol, index and value parameters). *)
Definition ids_of (k: setter_ids) (s: setter) : ident * ident * ident :=
  match find (fun p => String.eqb (set_name (fst p)) (set_name s)) (combine lean_setters (si_l k)) with
  | Some (_, e) => e
  | None => (xH, xH, xH)
  end.

(** The body of each setter at [k]: [HelperSetters1.setter1_fn] at its identifiers. *)
Definition ids_cb (k: setter_ids) (s: setter) : Clight.function :=
  let '(_, i, v) := ids_of k s in
  setter1_fn s (si_o k) i v (si_t1 k) (si_obj k) (si_cptr k) (si_tc k) (si_clo k) (si_objs k) (si_tag k).

(** The table of the nine bodies at their symbols. *)
Definition ids_table (k: setter_ids) : list (ident * fundef) :=
  map (fun s => (fst (fst (ids_of k s)), Internal (ids_cb k s))) lean_setters.

(** THE CONSTRUCTION: [cq] with the definition at each setter's symbol replaced by its body. *)
Definition setters_of (k: setter_ids) (cq: Clight.program) : Clight.program :=
  CallsAdmitted.ext_prog (ids_table k) cq.

(** The definition [d] is not an external of a setter ([SetterK.setter_of]). *)
Definition no_setter_def (d: ident * globdef fundef type) : bool :=
  match snd d with
  | Gfun (External ef _ _ _) => match SetterK.setter_of ef with Some _ => false | None => true end
  | _ => true
  end.

(** The definition of [cq] at [id] is the external of [s] at a signature, of the type of [f]. *)
Definition setter_ext_ok (cq: Clight.program) (s: setter) (f: Clight.function) (id: ident) : bool :=
  match (prog_defmap cq) ! id with
  | Some (Gfun (External (EF_external n _) targs tres cc)) =>
      String.eqb n (set_name s) &&
      (if type_eq (type_of_function f) (Tfunction targs tres cc) then true else false)
  | _ => false
  end.

(** THE CONDITION (checkable by evaluation at a given [cq] and [k]): [setters1_ok] at
    [setters_of k cq] (lean.h's composites, the callees [lean_to_ctor], [lean_to_closure] and
    [lean_ctor_obj_cptr] as their bodies, and the nine bodies at their symbols); the definition
    of [cq] at each setter's symbol is the setter's external, of the body's type; the
    definitions of [cq] have distinct names; and no other definition of [cq] is an external of
    a setter. *)
Definition setters_cond (k: setter_ids) (cq: Clight.program) : bool :=
  setters1_ok (setters_of k cq) (si_o k) (si_t1 k) (si_obj k) (si_cobj k) (si_clo k) (si_rc k)
    (si_cs k) (si_other k) (si_tag k) (si_chdr k) (si_hdr k) (si_fn k) (si_ar k) (si_nf k)
    (si_objs k) (si_cptr k) (si_tc k) (si_tctor k) (si_po k) (si_pt k) (si_l k) &&
  forallb (fun s => setter_ext_ok cq s (ids_cb k s) (fst (fst (ids_of k s)))) lean_setters &&
  proj_sumbool (list_norepet_dec ident_eq (prog_defs_names cq)) &&
  forallb (fun d => match CallsAdmitted.ext_find (ids_table k) (fst d) with
                    | Some _ => true | None => no_setter_def d end) (prog_defs cq).

Lemma ids_of_in (P: setter -> ident * ident * ident -> Prop) k s :
  Forall2 P lean_setters (si_l k) -> In s lean_setters ->
  In (s, ids_of k s) (combine lean_setters (si_l k)).
Proof.
  intros F I. unfold ids_of.
  destruct (find (fun p => String.eqb (set_name (fst p)) (set_name s)) (combine lean_setters (si_l k)))
    as [[s' e]|] eqn:FD.
  - apply find_some in FD as [I' E]. cbv beta in E. cbn [fst] in E. apply String.eqb_eq in E.
    assert (s' = s) as -> by exact (setter_name_inj s' s (in_combine_l lean_setters (si_l k) s' e I') I E).
    exact I'.
  - exfalso. destruct (forall2_combine_left _ _ _ F s I) as (b & IB).
    pose proof (find_none _ _ FD (s, b) IB) as N. cbv beta in N. cbn [fst] in N.
    rewrite String.eqb_refl in N. discriminate N.
Qed.

Lemma ids_run k (p: Clight.program) s :
  Forall2 (setter1_at p (si_o k) (si_t1 k) (si_obj k) (si_cptr k) (si_tc k) (si_clo k) (si_objs k) (si_tag k))
    lean_setters (si_l k) ->
  In s lean_setters ->
  at_sym (Clight.globalenv p) (fst (fst (ids_of k s))) (ids_cb k s) /\
  setter_runs1 (Clight.globalenv p) s (ids_cb k s).
Proof.
  intros F I.
  pose proof (forall2_combine_in _ _ _ F s (ids_of k s) (ids_of_in _ k s F I)) as R.
  revert R. unfold ids_cb. destruct (ids_of k s) as [[id i] v]. intros R. exact R.
Qed.

Lemma no_setter_def_none P tge cb d :
  no_setter_def d = true -> SemK.kt_none_def (SetterK.setter_kv P tge cb) d = true.
Proof.
  unfold no_setter_def, SemK.kt_none_def, SetterK.setter_kv. cbv beta.
  destruct (snd d) as [[f|ef targs tres cc]|v]; cbv beta iota; try (intros; reflexivity).
  destruct (SetterK.setter_of ef); intros N; [discriminate N | reflexivity].
Qed.

(** (c2') THE CONSTRUCTED PROGRAM HAS THE NINE SETTERS INTERNAL: at every program [cq] and
    identifiers [k] where [setters_cond k cq] is [true], [setters_internal (fun _ => true) cq
    (setters_of k cq)], at the body family [ids_cb k] ([HelperSetters1.setters1_ok_runs] for
    the runs, then [int_internalized_K] at [SetterK.setter_kv]).  Every program and
    identifiers. *)
Theorem setters_internal_of k cq :
  setters_cond k cq = true -> setters_internal (fun _ => true) cq (setters_of k cq).
Proof.
  unfold setters_cond. intros E.
  apply andb_prop in E as [E KN]. apply andb_prop in E as [E NR]. apply andb_prop in E as [OK EXTS].
  pose proof (setters1_ok_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OK) as F2.
  assert (NR': list_norepet (prog_defs_names cq))
    by (destruct (list_norepet_dec ident_eq (prog_defs_names cq)); [assumption | discriminate NR]).
  exists (ids_cb k). split.
  - intros s I _. exact (proj2 (ids_run k _ s F2 I)).
  - unfold setters_of. apply int_internalized_K.
    + intros id fd g F IG.
      apply ext_find_in in F. unfold ids_table in F. apply in_map_iff in F as (s & EQ & I).
      injection EQ as <- <-.
      pose proof (proj1 (forallb_forall _ _) EXTS s I) as X. cbv beta in X.
      unfold setter_ext_ok in X. rewrite (prog_defmap_norepet _ _ _ NR' IG) in X.
      destruct g as [[f'|ef targs tres cc]|v]; try discriminate X.
      destruct ef; try discriminate X. cbv beta iota in X.
      apply andb_prop in X as [N T]. apply String.eqb_eq in N. subst name.
      revert T. destruct (type_eq (type_of_function (ids_cb k s)) (Tfunction targs tres cc)) as [T'|];
        intros T; [|discriminate T].
      exists (EF_external (set_name s) sg), targs, tres, cc, (ids_cb k s).
      split; [reflexivity|]. split; [reflexivity|].
      eapply SemK.ik_body.
      * unfold SetterK.setter_kv. rewrite (setter_of_name s sg I). cbv beta iota. reflexivity.
      * exact T'.
      * intros vargs m t v m' k0 (-> & -> & RUN) KC. exact (RUN k0 KC).
    + intros d I N.
      pose proof (proj1 (forallb_forall _ _) KN d I) as X. cbv beta in X.
      match type of X with context [CallsAdmitted.ext_find ?t' ?i'] =>
        assert (N2: CallsAdmitted.ext_find t' i' = None) by exact N; rewrite N2 in X end.
      exact (no_setter_def_none _ _ _ d X).
Qed.


(** * (c2'') The setters a run calls

    [main_runs_terminates_setters] (c3) asks [setters_internal P cq cq'] only at a selection
    [P] that holds at every setter the translation's [bridge_check] admits: a run of [cq] calls
    only externals the check admits ([SemKFront.run_inv_call]), so the other setters keep
    their externals.  Where the check admits no setter, the empty selection is such a [P] and
    [setters_internal_none] gives [cq' = cq]: so at wrapOf's field entry
    ([wrapof_setters_internal]), whose [main] calls [lean_alloc_ctor] and [lean_ctor_set], none
    of them a setter. *)

(** NO SETTER SELECTED: at the empty selection every program has the selected setters internal
    in itself: [SetterK.setter_kv (fun _ => false)] has no contract, so every definition is
    kept ([SemK.ik_same]).  Every program. *)
Lemma setters_internal_none (cq: Clight.program) : setters_internal (fun _ => false) cq cq.
Proof.
  exists export_cb. split; [intros s _ N; discriminate N|].
  split; [|reflexivity].
  unfold Linking.match_program, Linking.match_program_gen.
  split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program cq)) with (Ctypes.prog_defs cq).
  generalize (Ctypes.prog_defs cq) as l.
  induction l as [|[i g] l IH]; [constructor|].
  constructor; [|exact IH].
  split; [reflexivity|]. cbn [snd]. destruct g as [fd|v].
  - econstructor; [apply Linking.linkorder_refl|]. apply SemK.ik_same.
    intros ef targs tres cc _. unfold SetterK.setter_kv. destruct (SetterK.setter_of ef); reflexivity.
  - constructor. destruct v; constructor; reflexivity.
Qed.

(** The check of wrapOf's field entry admits no setter: [SemKFront.wrapof_field_adm] admits
    [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set], and none of the three names a
    setter of [lean_setters] ([lean_ctor_set] stores an object field; the nine are the scalar,
    [usize] and tag setters and [lean_closure_set]).  Every external, type list, type and
    calling convention. *)
Lemma wrapof_adm_no_setter ef tys ty cc :
  SemKFront.wrapof_field_adm ef tys ty cc = true -> SetterK.setter_of ef = None.
Proof.
  intros A. destruct ef; try discriminate A.
  unfold SemKFront.wrapof_field_adm in A. cbv beta iota in A.
  apply orb_true_iff in A as [A|A]; [apply orb_true_iff in A as [A|A] | apply andb_prop in A as [A _]];
    apply String.eqb_eq in A; subst name; reflexivity.
Qed.

(** (c2'') THE WITNESS AT WRAPOF'S FIELD ENTRY (at the translation, not at the export pair):
    at every word [x] and the translation [cq] of wrapOf's field entry
    ([LZero wrapOfInput entryIdentifier (wrapOfFieldMain x)], the program of the export
    route, whose [main] calls [lean_alloc_ctor] and [lean_ctor_set]), [cq] passes
    [bridge_check] at [SemKFront.wrapof_field_adm] (by evaluation), the empty selection holds
    at every setter that check admits ([wrapof_adm_no_setter]: none), [cq] has the selected
    setters internal in itself ([setters_internal_none], [cq' = cq]) and no volatile global
    variable (by evaluation): every premise of [main_runs_terminates_setters] on the setters,
    at [R = wrapof_field_adm], [P = fun _ => false] and [cq' = cq].  One program, every
    word. *)
Theorem wrapof_setters_internal x cq :
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq ->
  bridge_check cq SemKFront.wrapof_field_adm = true /\
  (forall ef tys ty cc s, SemKFront.wrapof_field_adm ef tys ty cc = true ->
     SetterK.setter_of ef = Some s -> (fun _ : setter => false) s = true) /\
  setters_internal (fun _ => false) cq cq /\
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true.
Proof.
  intros Q.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  split; [|split; [|split]].
  - destruct (Bridge.KeepOpt.checked_program _ C) as [cp CP].
    refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
      L.BridgeShortPath_entryIdentifier (L.BridgeWrapOf_wrapOfFieldMain x) cq CP _ Q).
    unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity.
  - intros ef tys ty cc s A SO. rewrite (wrapof_adm_no_setter ef tys ty cc A) in SO. discriminate SO.
  - exact (setters_internal_none cq).
  - destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
    cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.

(** * (c3) The real run *)

(** (c3) THE LEAN RUN OF A TRANSLATION IS A REAL RUN OF THE PROGRAM WITH THE SETTERS IT CALLS
    INTERNAL: for every zero-parameter [main] whose translation [cq] passes [bridge_check] at
    [R] and runs to Lean's word [w] ([MainRunsAt]) at the contract runtime of
    [ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem], and
    every selection [P] of setters that holds at every setter [R] admits (the setters
    a run of [cq] calls, [SemKFront.run_inv_call]), from the three records at
    [external_functions_sem], the injection property ([SetterInject.es_inject]) at
    [external_functions_sem] and [inline_assembly_sem] and no setter name in [inits], at every
    [cq'] with [setters_internal P cq cq'] and no volatile global variable, [cq'] has a
    [Clight.step1] run from an initial state, with no event, to a final state with the word [w]
    ([SemKLean.main_runs_terminates_lean], then [SetterK.stepK_run_terminates] at
    [runtime_table_set], [runtime_table_out] and the invariant [SemKFront.run_inv cq]).  No
    external [SetterContracts] premise; conditional on [setters_internal P cq cq'] at the
    translation [cq].  Every such program, check, selection, initializer list, helper relation
    and [cq'].  The premise is satisfiable at a translation: at wrapOf's field entry at [R =
    SemKFront.wrapof_field_adm], [P = fun _ => false] and [cq' = cq]
    ([wrapof_setters_internal]); at all nine setters ([P = fun _ => true]) only at the export
    pair ([setters_internal_export], [SatisfiableSet.setters_of_export_internal]). *)
Corollary main_runs_terminates_setters i x main w R P inits init_run mark_run io_error
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall ef tys ty cc s, R ef tys ty cc = true -> SetterK.setter_of ef = Some s -> P s = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w
     (contract_runtime (ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem)
       (Clight.globalenv cq)))) ->
  SetterInject.es_inject external_functions_sem -> SetterInject.es_inject inline_assembly_sem ->
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall s, In s lean_setters -> ~ In (set_name s) inits) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
    forall cq', setters_internal P cq cq' ->
    forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq') = true ->
    exists ts0 ts', Clight.initial_state cq' ts0 /\ star Clight.step1 (Clight.globalenv cq') ts0 E0 ts' /\
      Clight.final_state ts' (Bridge.Expr.uint32_of_lean w).
Proof.
  intros B RP H EXT ASM Rc Mi Rh NI.
  destruct (SemKLean.main_runs_terminates_lean i x main w R
    (ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem) C B H)
    as (cq & Q & T).
  exists cq. split; [exact Q|]. intros cq' (cb & CB & INT) NV.
  destruct T as [s0 s' n I0 RUN F].
  pose proof (B cq Q) as BC.
  pose proof (runtime_table_out inits init_run mark_run io_error cq cq' Rc Mi Rh NI) as OUT.
  refine (SetterK.stepK_run_terminates cq cq' P cb CB INT
    (SemKLean.kt_lean (ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem)
      (Clight.globalenv cq))
    (runtime_table_set _ _) _ (SemKFront.run_inv cq)
    (fun s1 I1 => SemKFront.run_inv_initial cq R s1 BC I1)
    (fun s1 t1 s2 IV ST => SemKFront.run_inv_step cq R _ s1 t1 s2 BC IV ST)
    (fun ef targs tres cc vargs k m s1 IV SO =>
       RP ef targs tres cc s1 (proj1 (SemKFront.run_inv_call cq R ef targs tres cc vargs k m BC IV)) SO)
    EXT ASM NV s0 E0 s' _ I0 (starN_star RUN) F).
  intros ef K vargs m t v m' KE KV. pose proof (OUT ef K vargs m t v m' KE KV) as O.
  destruct (SetterK.setter_of ef); [intros _; exact O | exact O].
Qed.

(** * (c4) The real run at wrapOf's field entry and at the tone entry *)

(** A TABLE WITH MORE OUTCOMES HAS EVERY CALL OF ONE WITH FEWER: where every outcome of [T] in
    [se] with no event is an outcome of [T'], every call of [contract_runtime T se] is a call of
    [contract_runtime T' se] (a call of the runtime is an outcome of the table at the call's
    name and signature, [ContractEntry.table_at]).  Every pair of tables, symbol environment,
    external, argument list, result and pair of memories. *)
Lemma contract_runtime_mono (T T' : contract_table) se ef args s v s' :
  (forall name sg vargs m vres m', T name sg se vargs m E0 vres m' -> T' name sg se vargs m E0 vres m') ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime T se) ef args s tt v s') ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime T' se) ef args s tt v s').
Proof.
  intros M [X]. apply box. cbn. apply StrictProp.squash. intros m vargs MM A.
  destruct (box_squash _ (box _ X) m vargs MM A) as (vres & m' & Tm & V & M').
  exists vres, m'. split; [|split; [exact V | exact M']].
  unfold table_at in Tm |- *. destruct (ef_of_lean ef); try contradiction.
  exact (M _ _ _ _ _ _ Tm).
Qed.

(** [runtime_table] HAS WRAPOF'S THREE RULES: [BoxRule], [AllocRule] and [SetRule] (the last
    where no block of [se] is volatile) at [contract_runtime (runtime_table ...) se], from
    [ContractEntry.contract_box_rule], [contract_alloc_rule] and [contract_set_rule] at
    [record_table] by [contract_runtime_mono] (every outcome of [record_table] is one of
    [runtime_table], its first disjunct).  Every initializer list, helper relation, semantics
    and symbol environment. *)
Lemma runtime_table_rules inits init_run mark_run io_error sem (se : Senv.t) :
  (forall b, Senv.block_is_volatile se b = false) ->
  Box (L.BridgeWrapOf_BoxRule
    (contract_runtime (ContractEntry.runtime_table inits init_run mark_run io_error sem) se)) /\
  Box (L.BridgeWrapOf_AllocRule
    (contract_runtime (ContractEntry.runtime_table inits init_run mark_run io_error sem) se)) /\
  Box (L.BridgeWrapOf_SetRule
    (contract_runtime (ContractEntry.runtime_table inits init_run mark_run io_error sem) se)).
Proof.
  intros V.
  assert (M : forall name sg vargs m vres m',
    Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem name sg se vargs m E0 vres m' ->
    ContractEntry.runtime_table inits init_run mark_run io_error sem name sg se vargs m E0 vres m')
    by (intros ? ? ? ? ? ? O; left; exact O).
  destruct (contract_box_rule inits init_run mark_run io_error sem se) as [Bx].
  destruct (contract_alloc_rule inits init_run mark_run io_error sem se) as [Al].
  destruct (contract_set_rule inits init_run mark_run io_error sem se V) as [St].
  split; [|split]; apply box.
  - intros value s.
    destruct (contract_runtime_mono (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (ContractEntry.runtime_table inits init_run mark_run io_error sem) se _ _ _ _ _ M
      (box _ (Bx value s))) as [E].
    exact E.
  - intros tagN noN uf sb s rcm s' carrier Ht Hn Hs R1 Ld Sh.
    destruct (contract_runtime_mono (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (ContractEntry.runtime_table inits init_run mark_run io_error sem) se _ _ _ _ _ M
      (box _ (Al tagN noN uf sb s rcm s' carrier Ht Hn Hs R1 Ld Sh))) as [E]. exact E.
  - intros comp oc blk idx arg s s' As.
    destruct (contract_runtime_mono (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (ContractEntry.runtime_table inits init_run mark_run io_error sem) se _ _ _ _ _ M
      (box _ (St comp oc blk idx arg s s' As))) as [E].
    exact E.
Qed.

(** (c4) THE REAL RUN AT WRAPOF'S FIELD ENTRY (the program of the export route): at every
    word [x], the translation [cq] of [LZero wrapOfInput
    entryIdentifier (wrapOfFieldMain x)] (whose [main] calls [lean_box_uint32],
    [lean_alloc_ctor] and [lean_ctor_set]) has a [Clight.step1] run from an initial state, with
    no event, to a final state with the word [x]: [main_runs_terminates_setters] at [R =
    SemKFront.wrapof_field_adm], [P = fun _ => false] and [cq' = cq], its premise on the
    setters discharged at the translation ([wrapof_setters_internal]), [MainRunsAt] at the
    runtime's table from the imported statement [Box FieldRunsOfRules] at
    [runtime_table_rules].  Conditional on the three records at [external_functions_sem], no
    setter name in [inits], [SetterInject.es_inject] at [external_functions_sem] and
    [inline_assembly_sem], and [Box FieldRunsOfRules] (Lean's kernel proves
    [BridgeWrapOf.fieldRunsOfRules]; a premise here, unimported).  One program, every word. *)
Theorem wrapof_field_terminates_setters x inits init_run mark_run io_error :
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  SetterInject.es_inject external_functions_sem -> SetterInject.es_inject inline_assembly_sem ->
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall s, In s lean_setters -> ~ In (set_name s) inits) ->
  exists cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq /\
  exists ts0 ts', Clight.initial_state cq ts0 /\ star Clight.step1 (Clight.globalenv cq) ts0 E0 ts' /\
    Clight.final_state ts' (Bridge.Expr.uint32_of_lean x).
Proof.
  intros [F] EXT ASM Rc Mi Rh NI.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  assert (RP : forall ef tys ty cc s, SemKFront.wrapof_field_adm ef tys ty cc = true ->
    SetterK.setter_of ef = Some s -> (fun _ : setter => false) s = true).
  { intros ef tys ty cc s A SO. rewrite (wrapof_adm_no_setter ef tys ty cc A) in SO. discriminate SO. }
  assert (H : forall cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
      (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq ->
    Box (L.BridgeGeneralEntry_MainRunsAt L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
      (L.BridgeWrapOf_wrapOfFieldMain x) x
      (contract_runtime (ContractEntry.runtime_table inits init_run mark_run io_error external_functions_sem)
        (Clight.globalenv cq)))).
  { intros cq Q.
    destruct (runtime_table_rules inits init_run mark_run io_error external_functions_sem (Clight.globalenv cq)
      (program_of_lean_not_volatile _ _ Q ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity)))
      as ([Bx] & [Al] & [St]).
    exact (box _ (F _ Bx Al St x)). }
  destruct (main_runs_terminates_setters L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x) x SemKFront.wrapof_field_adm (fun _ => false)
    inits init_run mark_run io_error C (fun cq Q => proj1 (wrapof_setters_internal x cq Q)) RP H
    EXT ASM Rc Mi Rh NI) as (cq & Q & RUN).
  exists cq. split; [exact Q|].
  destruct (wrapof_setters_internal x cq Q) as (_ & _ & SI & NV).
  exact (RUN cq SI NV).
Qed.

(** (c4) THE REAL RUN AT THE TONE ENTRY: [main_runs_terminates_setters] at the tone entry's
    program ([toneOf(1)], [BridgeShortPath.toneEntryInput]), whose translation declares all nine
    setters (the restriction to the declared setters fails there) and whose check
    admits no external ([R = fun _ _ _ _ => false], [entry_check] by evaluation as in
    ToneEntry.v), so the run calls no setter: the empty selection and [cq' = cq]
    ([setters_internal_none]; no volatile global variable, by evaluation).  Its translation has
    a [Clight.step1] run from an initial state, with no event, to a final state with the word
    [20], with [MainRunsAt] at the runtime's table from the imported statement [Box
    ToneEntryRuns] ([Entry.Runs toneEntry], the premise of
    [ToneEntry.tone_entry_runs_asm_behaves_unique]).  Conditional on the premises of
    [main_runs_terminates_setters] at the external functions, which this run never calls
    (ShortPath.v's [entry_runs_behaves] gives the run with no such premise).  One program. *)
Corollary tone_entry_terminates_setters inits init_run mark_run io_error :
  Box L.BridgeShortPath_ToneEntryRuns ->
  SetterInject.es_inject external_functions_sem -> SetterInject.es_inject inline_assembly_sem ->
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall s, In s lean_setters -> ~ In (set_name s) inits) ->
  exists cq, program_of_lean L.BridgeShortPath_toneEntryInput = OK cq /\
  exists ts0 ts', Clight.initial_state cq ts0 /\ star Clight.step1 (Clight.globalenv cq) ts0 E0 ts' /\
    Clight.final_state ts' (Int.repr 20).
Proof.
  intros [H] EXT ASM Rc Mi Rh NI.
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes
      (L.BridgeGeneralEntry_Entry_input L.BridgeShortPath_toneEntry))) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  assert (E : Bridge.EntryCheck.entry_check (fun _ _ _ _ => false)
    (L.BridgeGeneralEntry_Entry_input L.BridgeShortPath_toneEntry)
    (entry_function L.BridgeShortPath_toneEntry) = true).
  { unfold Bridge.EntryCheck.entry_check. with_strategy transparent [Archi.ptr64] lazy. reflexivity. }
  destruct (main_runs_terminates_setters (L.BridgeGeneralEntry_Entry_input L.BridgeShortPath_toneEntry)
    (L.BridgeGeneralEntry_Entry_entry L.BridgeShortPath_toneEntry)
    (entry_function L.BridgeShortPath_toneEntry)
    (L.BridgeGeneralEntry_Entry_word L.BridgeShortPath_toneEntry)
    (fun _ _ _ _ => false) (fun _ => false) inits init_run mark_run io_error C
    (fun cq Q => let (cp, CP) := Bridge.KeepOpt.checked_program _ C in
       Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
         (L.BridgeGeneralEntry_Entry_entry L.BridgeShortPath_toneEntry)
         (entry_function L.BridgeShortPath_toneEntry)
         cq CP E Q)
    ltac:(intros ? ? ? ? ? A; cbv beta in A; discriminate A)
    (fun _ _ => box _ (fun q QE => H q QE _)) EXT ASM Rc Mi Rh NI) as (cq & Q & RUN).
  exists cq. split; [exact Q|].
  rewrite <- Bridge.ToneEntry.tone_entry_word. refine (RUN cq (setters_internal_none cq) _).
  destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
  cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
  with_strategy transparent [Archi.ptr64] lazy. reflexivity.
Qed.
