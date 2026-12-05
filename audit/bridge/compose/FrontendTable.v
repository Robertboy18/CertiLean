(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The front end at the contract runtime of a table of contracts

  compose/FrontendEntry.v proves the front-end theorem [entry_compiled_adm] at every table [A]
  of admitted externals and every family [rt] of Lean runtimes that meets [A]
  ([FrontendEntry.runtime_meets A rt]).  This file gives the runtime: the contract runtime
  [ContractEntry.contract_runtime T] of a table [T] of contracts, at the symbol environment of
  each Clight program (compose/ContractEntry.v).  All instances, not one example:

  - [table_runtime_meets]: at every [T] and [A], the contract runtime of [T] meets [A] when
    CompCert's semantics of the external functions allows the outcomes of [T] at each external
    of [A] ([ContractEntry.table_allows T], through [ContractEntry.step1_lean_matched_table]);
  - [entry_compiled_table]: [entry_compiled_adm] at that runtime, at every entry [e], table of
    contracts [T], table [A], three Clight programs, assembly [tp] and list [rows]: the added
    premise is [table_allows T] at each external of [A]; the Lean run is [Entry.RunsAt e] at
    [contract_runtime T (Clight.globalenv cq)] (Lean's kernel proves such a statement; here it
    is a premise, unimported);
  - [entry_compiled_records]: [entry_compiled_table] at HelperAlloc.v's [record_table] of the
    three contract records at CompCert's semantics, where [table_allows] holds at every
    external function ([HelperAlloc.record_table_allows]): the table premise is the three
    records ([LeanRuntimeContracts], [ModuleInitializerContracts inits],
    [LeanRuntimeHelperContracts init_run mark_run io_error]), at every [A];
  - [table_premises_satisfiable], the non-vacuity of the added premise (in the form of
    compose/Satisfiable.v: stated over a semantics [ES] of the external functions, with its
    use at [external_functions_sem] by [Satisfiable.table_allows_at_use]): one semantics with
    CompCert's [extcall_properties] at every name and signature, [table_allows_at] at the
    record table at each external of the concrete nonempty table [A0] (the two externals of
    [Transport.alloc_box_rows], [lean_alloc_ctor] and [lean_box_uint32]), and at the same
    semantics the other premises of [entry_compiled_table] that name the external semantics
    ([Transport.row_ok] at [alloc_box_rows], the inclusion, [Globals.ext_rename_at] at [A0]).
    The witness is Satisfiable.v's [ES nil] ([Satisfiable.satisfiable] at no initializer);
  - [helper_rows_satisfiable]: [Transport.row_ok] at the three rows of
    [Transport.helper_rows] (the two above and [lean_ctor_set] at [Transport.ctor_store_sem],
    the store of its body), at every pair of programs, and [Globals.ext_rename_at] at their
    three functions, at one semantics with CompCert's [extcall_properties] at every name and
    signature: [es_store inits], Satisfiable.v's [ES inits] with [lean_ctor_set] at
    [ctor_store_sem] (CtorStore.v's [ctor_store_ok], from [LeanRuntimeContracts.ctor_set_sem_ok]
    at a symbol environment with no volatile block, [ctor_store_set]).  The record premises
    ([LeanRuntimeContracts] and the others) are not proved at [es_store].

  The internalize stage: ccomp's export of a C file defines the helpers
  that the translation admits as externals.  [main_compiled_ext] is
  [FrontendEntry.main_export_behaves] at [CallsAdmitted.ext_prog t E] (the export [E] with the
  functions of a table [t] replaced by externals) and the assembly of [E], through
  [CallsAdmitted.ext_route]: the chain and the renaming checks are at [ext_prog t E], and the
  added premises are [CallsAdmitted.ext_only t], SimplLocals' output [E2] of [E] and a forward
  simulation from [ext_prog t E2] to [E2] at [Clight.semantics2].  [ext_stage_satisfiable]
  meets the added premises at every [E] that CompCert compiles, at the empty table ([t = nil],
  where [ext_prog nil E = E]); a nonempty [t] is not shown here.

  A table that admits [lean_big_usize_to_nat]:

  - [big_nat_satisfiable]: the premises of [FrontendEntry.entry_compiled_at] and
    [main_compiled_ext] that name the external semantics ([Transport.row_ok] at [big_rows],
    the inclusion of [big_A] in its externals, [Globals.ext_rename_at] at [big_A]), at one
    semantics with CompCert's [extcall_properties] at every name and signature
    ([es_big inits], Satisfiable.v's [ES inits] with [lean_big_usize_to_nat] at
    [alloc_init_sem big_nat_spec]), at the nonempty table [big_A] of that one external.
    [FrontendEntry.runtime_meets] holds at every table at [External.no_runtime], so
    [main_compiled_ext] at [big_A] has no other premise over the external semantics.

  WrapOf's field main ([BridgeWrapOf.wrapOfFieldMain x] at [BridgeWrapOf.wrapOfInput], a C0
  main that calls the runtime, not an [Entry]) at its table:

  - [wrapof_check_adm]: [FrontendEntry.main_check_adm_b wrapof_A] holds at every word [x]
    (computed), where [wrapof_A] lists the three externals the field main reaches,
    [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set]; at the empty table
    ([entry_check_b]'s check) it is false;
  - [wrapof_table_terminates]: [FrontendEntry.main_check_terminates] there, at the contract
    runtime of the record table: under the three contract records at CompCert's semantics and
    the imported Lean statement [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported), the
    translation of the field main terminates with [x] and the empty trace.

  The chain to ccomp's export of WrapOfWrap.c (one program, one table, the
  word 7).  The export names its globals by ccomp's sequential positives and the translation
  by [lean_source_ident], so at the export itself [Inject.side_b] refuses the chain (every
  global the field main reaches except [main] is missing from [mid]); the chain is to the
  export renamed by its name table, at every export and table ([export_all], [export_rn],
  [export_pairs], as c4.sh builds [E_all] and [E_rn]).  The table names the composites
  that ccomp numbers ([lean_object] and [lean_ctor_object], declared without a tag in lean.h,
  are [__884] and [__891] in the export) by their typedefs, as the translation names them
  (typedef_names.py; at c4.py's table, which keeps the numbers, the chain is refused):

  - [wrapof_chain_adm]: [TransportCheck.chain_adm_b wrapof_A] from the translation of the
    field main at the word 7 to [wrapof_all], ccomp's export with the five helpers of
    [SemKWrapOf.wrapof_h] external, renamed (computed);
  - [wrapof_rename_checks]: [Tags.check_tags] and [Globals.check_rn] from [wrapof_all] back to
    the export with the helpers external, and [Inject.side_b] at the renamed export (computed);
  - [wrapof_swap_terminates]: the run of [wrapof_table_terminates] at the word 7 carried by
    [TransportCheck.chain_terminates_adm] to [wrapof_swap cq], the functions of the renamed
    export with the translation's [main], under the premises of [wrapof_table_terminates] and
    [Transport.row_ok] at [Transport.helper_rows] ([helper_rows_satisfiable]).

  Not in these three lemmas: the step from [wrapof_swap cq] to the export's own [main]
  ([lean_unbox] of [lean_ctor_get] of [wrapOf 7]; the field main reads the field inline), the
  renaming step back to the export, and a nonempty internalization at the helpers.
  [wrapof_main_compiled] (below) takes the three steps, at the three helpers of
  [ExportStage.wrapof_t3]; an internalization at all five is not shown.

  E11 at WrapOf's field main: [main_compiled_ext] takes FrontendEntry.v's
  either-main check at a second check [fb]; at [fb := FieldMain.field_call_adm_b] (the object
  tag and the helpers [lean_ctor_get] and [lean_unbox] of the renamed export) and the
  three-helper table [ExportStage.wrapof_t3]:

  - [main_chain_adm_b_second]: [FrontendEntry.main_chain_adm_b] from the chain and the second
    check, at every second check and program;
  - [wrapof_main_chain]: [FrontendEntry.main_chain_adm_b] there (from [wrapof_chain_adm3] and
    [wrapof_main3_check] by [main_chain_adm_b_second]); one program;
  - [wrapof_main_compiled]: [main_compiled_ext] there: under the three contract records at
    CompCert's semantics, [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported), the rows at
    [Transport.helper_rows] and [Globals.ext_rename_at] at [wrapof_A], every compilation of
    ccomp's export of WrapOfWrap.c behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour; the same statement as WrapOfExport.v's [wrapof_export_compiled].  One program.

  The rows from the runtime contract, at non-volatile blocks and at the contract's own
  arguments only: [contract_rows_allow] (the lower-bound half of the three rows of
  [Transport.helper_rows] from [LeanRuntimeContracts]; at [lean_ctor_set] only at a block
  that is not volatile) and [contract_rows_meet_at] (the upper-bound half, only at the
  contract's own arguments, by CompCert's [ec_determ]), every semantics and environment.  So
  the contract does not give [Transport.row_ok] at [helper_rows]; the rows stay a premise.

  What stays a premise of [entry_compiled_table]: the Lean run, the boolean checks at [A]
  ([FrontendEntry.entry_check_adm_b A], [entry_chain_adm_b A], [TransportCheck.adm_ext_b A]),
  [table_allows T] at [A], the rows and [ext_rename_at] at [A], and CompCert's compilation
  equation; compose/run.sh checks the assumptions of each theorem in fail mode (those of
  [entry_compiled_table] and [entry_compiled_records] against compose/trusted-assumptions.txt
  and audit/bridge/frontend/compiler-statement.txt together). *)

From Stdlib Require Import String List.
From compcert Require Import Integers Values Memory.
From compcert Require Import Coqlib AST Globalenvs Events Smallstep Behaviors Clight.
From compcert Require Errors Integers Clight Asm Compiler Ctypes SimplLocals.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.ContractEntry Bridge.HelperAlloc Bridge.Satisfiable Bridge.FrontendEntry Bridge.CtorStore.
Require Bridge.CallsAdmitted Bridge.ClightBackendSemantics Bridge.SemK Bridge.SemKWrapOf Bridge.NamesWrapOfWrap Bridge.ShortPath.
Require HelperExports.ExportWrapOfWrap HelperExports.AdmWrapOfWrap.
From Frontend Require Tags Globals Temps Transport Inject TransportCheck FrontendCompare.
Require Bridge.HelperBodies Bridge.HelperSetters Bridge.HelperSetters1 Bridge.FieldMain Bridge.ExportStage.

(** The contract runtime of [T] meets every table [A] at whose externals CompCert's semantics
    allows the outcomes of [T]. *)
Lemma table_runtime_meets (T : Bridge.ContractEntry.contract_table) (A : list external_function) :
  (forall ef, In ef A -> Bridge.ContractEntry.table_allows T ef) ->
  Bridge.FrontendEntry.runtime_meets A (fun cq => Bridge.ContractEntry.contract_runtime T (Clight.globalenv cq)).
Proof.
  intros H p cq ef tys ty cc vargs k m I.
  exact (Bridge.ContractEntry.step1_lean_matched_table p cq T ef tys ty cc vargs k m (H ef I)).
Qed.

(** THE FRONT END DOWN TO ASSEMBLY AT A TABLE OF CONTRACTS: [FrontendEntry.entry_compiled_adm]
    at the contract runtime of [T] ([table_runtime_meets]).  Every entry, three Clight programs,
    assembly [tp], table of contracts [T], table [A] with [table_allows T] at each of its
    externals and list [rows]. *)
Corollary entry_compiled_table e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (T : Bridge.ContractEntry.contract_table) (A : list external_function)
  (rows : list (external_function * Events.extcall_sem)) :
  (forall ef, In ef A -> Bridge.ContractEntry.table_allows T ef) ->
  (forall cq, Bridge.FrontendEntry.entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e
     (Bridge.ContractEntry.contract_runtime T (Clight.globalenv cq)))) ->
  Bridge.FrontendEntry.entry_check_adm_b A e = true -> Bridge.FrontendEntry.entry_chain_adm_b A e Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true -> Frontend.Globals.check_rn m Ern E = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) (fun ef => In ef A) ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)).
Proof.
  intros TA.
  exact (Bridge.FrontendEntry.entry_compiled_adm e Eall Ern E mt m tp A _ rows (table_runtime_meets T A TA)).
Qed.

(** [entry_compiled_table] at the record table of the three contract records at CompCert's
    semantics (HelperAlloc.v), at every list of initializers [inits], helper relations and
    table [A]: [table_allows] holds there at every external function. *)
Corollary entry_compiled_records e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  inits init_run mark_run io_error (A : list external_function)
  (rows : list (external_function * Events.extcall_sem)) :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall cq, Bridge.FrontendEntry.entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e
     (Bridge.ContractEntry.contract_runtime
       (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
       (Clight.globalenv cq)))) ->
  Bridge.FrontendEntry.entry_check_adm_b A e = true -> Bridge.FrontendEntry.entry_chain_adm_b A e Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true -> Frontend.Globals.check_rn m Ern E = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) (fun ef => In ef A) ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)).
Proof.
  intros Rc Mi Rh.
  refine (entry_compiled_table e Eall Ern E mt m tp _ A rows _).
  intros ef _. destruct ef; cbn [Bridge.ContractEntry.table_allows]; try exact I.
  exact (Bridge.HelperAlloc.record_table_allows _ _ _ _ _ Rc Mi Rh _ _).
Qed.

(** The concrete nonempty table of the non-vacuity theorem: the externals of
    [Transport.alloc_box_rows], [lean_alloc_ctor] and [lean_box_uint32]. *)
Definition A0 : list external_function := map fst Frontend.Transport.alloc_box_rows.

(** THE NEW TABLE PREMISE IS SATISFIABLE: at one semantics [ES] with CompCert's
    [extcall_properties] at every name and signature, [table_allows_at] (the premise
    [table_allows] of [entry_compiled_table] over [ES]) at the record table of [ES] at each
    external of the nonempty [A0], every [io_error], with [Transport.row_ok] (over [ES]) at
    [alloc_box_rows] at every pair of programs, the inclusion of [A0] in its externals and
    [Globals.ext_rename_at] (over [ES]) at [A0] at every renaming.  [ES nil] of
    Satisfiable.v. *)
Theorem table_premises_satisfiable : exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  A0 <> nil /\
  (forall io_error ef, In ef A0 ->
     Bridge.Satisfiable.table_allows_at ES
       (Bridge.HelperAlloc.record_table nil init_box0 mark_scalar io_error ES) ef) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) Frontend.Transport.alloc_box_rows) /\
  incl A0 (map fst Frontend.Transport.alloc_box_rows) /\
  (forall g, Bridge.Satisfiable.rename_at ES g (fun ef => In ef A0)).
Proof.
  destruct (Bridge.Satisfiable.satisfiable nil (Forall_nil _)) as (sem & Pr & _ & _ & _ & TA & RW & RN).
  exists sem. split; [exact Pr|]. split; [unfold A0, Frontend.Transport.alloc_box_rows; cbn [map fst]; discriminate|].
  split; [intros io_error ef _; exact (TA io_error ef)|].
  split; [exact RW|]. split; [exact (incl_refl _) | exact RN].
Qed.

(** ** The row of [lean_ctor_set] *)

(** [ctor_store_ok] ([Transport.ctor_store_sem] meets CompCert's [extcall_properties] at
    [lean_ctor_set]'s signature) is in CtorStore.v, loaded here and by FrontendApproved.v. *)

(** Satisfiable.v's [ES inits] with [lean_ctor_set] at its signature at
    [Transport.ctor_store_sem]. *)
Definition es_store (inits : list string) : string -> signature -> extcall_sem := fun name sg =>
  runtime_entry name "lean_ctor_set"%string sg sig_ctor_set Frontend.Transport.ctor_store_sem
    (Bridge.Satisfiable.ES inits name sg).

Lemma es_store_miss inits name sg : String.eqb name "lean_ctor_set"%string = false ->
  es_store inits name sg = Bridge.Satisfiable.ES inits name sg.
Proof. intros N. unfold es_store. apply runtime_entry_miss. exact N. Qed.

Lemma es_store_hit inits :
  es_store inits "lean_ctor_set"%string sig_ctor_set = Frontend.Transport.ctor_store_sem.
Proof. unfold es_store. apply runtime_entry_hit. Qed.

(** At the two functions of [Transport.alloc_box_rows], [es_store inits] is [ES inits]. *)
Lemma es_store_ab inits ef : In ef (map fst Frontend.Transport.alloc_box_rows) ->
  Bridge.Satisfiable.ext_sem (es_store inits) ef = Bridge.Satisfiable.ext_sem (Bridge.Satisfiable.ES inits) ef.
Proof.
  unfold Frontend.Transport.alloc_box_rows. cbn [map fst In].
  intros [<- | [<- | []]]; cbn [Bridge.Satisfiable.ext_sem]; apply es_store_miss; reflexivity.
Qed.

(** THE THREE ROWS ARE SATISFIABLE: at every list [inits], one semantics with CompCert's
    [extcall_properties] at every name and signature ([es_store inits]) meets
    [Transport.row_ok] (stated over it, [Satisfiable.row_at]) at the three rows of
    [Transport.helper_rows] at every pair of programs, and [Globals.ext_rename_at] (stated over
    it, [Satisfiable.rename_at]) at their three functions at every renaming: the two rows of
    [alloc_box_rows] as at [ES inits] ([Satisfiable.es_helper_rows], [Satisfiable.es_rename]),
    [lean_ctor_set] by [ctor_store_ok] and [Transport.ctor_store_inj]. *)
Lemma es_store_rows (inits : list string) :
  (forall name sg, extcall_properties (es_store inits name sg) sg) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at (es_store inits) p q) Frontend.Transport.helper_rows) /\
  (forall g, Bridge.Satisfiable.rename_at (es_store inits) g
               (fun ef => In ef (map fst Frontend.Transport.helper_rows))).
Proof.
  split; [|split].
  - intros name sg. unfold es_store. cbv beta.
    apply runtime_entry_ok; [exact Bridge.CtorStore.ctor_store_ok | apply Bridge.Satisfiable.es_properties].
  - intros p q. unfold Frontend.Transport.helper_rows. apply Forall_app. split.
    + apply Forall_forall. intros r I.
      pose proof (Bridge.Satisfiable.es_helper_rows inits p q) as R. rewrite Forall_forall in R.
      specialize (R r I).
      assert (Ex: Bridge.Satisfiable.ext_sem (es_store inits) (fst r) =
                  Bridge.Satisfiable.ext_sem (Bridge.Satisfiable.ES inits) (fst r))
        by (apply es_store_ab; apply in_map; exact I).
      unfold Bridge.Satisfiable.row_at, Bridge.Satisfiable.meets_at, Bridge.Satisfiable.allows_at in R |- *.
      rewrite Ex. exact R.
    + apply Forall_cons; [|apply Forall_nil].
      unfold Bridge.Satisfiable.row_at, Bridge.Satisfiable.meets_at, Bridge.Satisfiable.allows_at.
      cbn [fst snd Bridge.Satisfiable.ext_sem]. rewrite es_store_hit.
      split; [intros ? ? ? ? ? H; exact H|].
      split; [intros ? ? ? ? ? H; exact H | apply Frontend.Transport.ctor_store_inj].
  - intros g se se' SR ef I vargs m t vres m' C.
    unfold Frontend.Transport.helper_rows in I. rewrite map_app, in_app_iff in I.
    destruct I as [I | I].
    + rewrite (es_store_ab inits ef I) in C |- *.
      exact (Bridge.Satisfiable.es_rename inits g se se' SR ef I vargs m t vres m' C).
    + cbn [map fst In] in I. destruct I as [<- | []].
      cbn [Bridge.Satisfiable.ext_sem] in C |- *. rewrite es_store_hit in C |- *.
      destruct C as (b & o & i & x & -> & ST & -> & ->). rewrite Frontend.Globals.rtr_E0.
      exists b, o, i, x. split; [reflexivity|]. split; [exact ST|]. split; reflexivity.
Qed.

(** [es_store_rows] as the existence of one semantics (E21's witness, every list [inits]). *)
Theorem helper_rows_satisfiable : forall inits : list string, exists sem : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (sem name sg) sg) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at sem p q) Frontend.Transport.helper_rows) /\
  (forall g, Bridge.Satisfiable.rename_at sem g (fun ef => In ef (map fst Frontend.Transport.helper_rows))).
Proof. intros inits. exists (es_store inits). exact (es_store_rows inits). Qed.

(** THE THREE CONTRACT RECORDS AT [es_store inits]: [es_store inits] is
    Satisfiable.v's [ES inits] at every name but [lean_ctor_set] ([es_store_miss]), so every
    field of the runtime record but [contract_ctor_set], every field of the helper record and the
    initializer record hold as at [ES inits] ([Satisfiable.es_runtime_contracts],
    [Satisfiable.es_helper_contracts], [Satisfiable.es_initializer_contracts]): no scalar
    function of [uint_functions] ([uint_not_ctor_set]), no helper and no Lean initializer (the
    prefix [initialize_]) is named [lean_ctor_set].  [contract_ctor_set] holds at
    [Transport.ctor_store_sem] ([es_store_hit]), which stores at every block, volatile or not.
    With [es_store_rows], WrapOfExport.v's [wrapof_rename_satisfiable] meets all premises of
    [wrapof_main_compiled] that name the external semantics at one semantics. *)
Lemma uint_not_ctor_set name f : uint_function_of name = Some f ->
  String.eqb name "lean_ctor_set"%string = false.
Proof.
  intros U. destruct (String.eqb name "lean_ctor_set"%string) eqn:E; [|reflexivity].
  apply String.eqb_eq in E. subst name. vm_compute in U. discriminate.
Qed.

Theorem es_store_runtime_contracts (inits : list string) : LeanRuntimeContracts (es_store inits).
Proof.
  destruct (Bridge.Satisfiable.es_runtime_contracts inits).
  constructor; intros;
    first [ rewrite es_store_hit; do 4 eexists; split; [reflexivity|];
            split; [eassumption | split; reflexivity]
          | rewrite es_store_miss; [eauto | first [reflexivity | eapply uint_not_ctor_set; eassumption]] ].
Qed.

Theorem es_store_initializer_contracts (inits : list string) :
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  ModuleInitializerContracts inits (es_store inits).
Proof.
  intros I. destruct (Bridge.Satisfiable.es_initializer_contracts inits I) as [C].
  constructor. intros name ge builtin m b m' IN F.
  rewrite es_store_miss; [exact (C name ge builtin m b m' IN F)|].
  destruct (String.eqb name "lean_ctor_set"%string) eqn:E; [|reflexivity].
  apply String.eqb_eq in E. subst name. rewrite Forall_forall in I. specialize (I _ IN).
  vm_compute in I. discriminate.
Qed.

Theorem es_store_helper_contracts (inits : list string) io_error :
  LeanRuntimeHelperContracts init_box0 mark_scalar io_error (es_store inits).
Proof.
  destruct (Bridge.Satisfiable.es_helper_contracts inits io_error).
  constructor;
    first
      [ unfold noreturn; intro sg; rewrite es_store_miss by reflexivity;
        match goal with H : noreturn _ _ |- _ => solve [exact (H sg)] end
      | try unfold alloc_object_layout in *; try unfold small_core_layout in *;
        try unfold mi_malloc_layout in *;
        intros; rewrite es_store_miss by reflexivity;
        first [ solve [eauto] | match goal with H : _ |- _ => solve [eapply H; eauto] end ] ].
Qed.

(** ** The internalize stage *)

(** THE FRONT END DOWN TO AN ASSEMBLY SEMANTICS THAT SIMULATES SIMPLLOCALS' OUTPUT:
    [main_compiled_ext]'s statement with its compilation
    equation [Compiler.transf_clight_program Ex = OK tp] replaced by what the route uses of it, a
    forward simulation of [Clight.semantics2 Ex2] (SimplLocals' output of [Ex]) by
    [Asm.semantics tp].  The route: CompCert's SimplLocals proof
    ([ClightBackendSemantics.simpl_correct]) at [CallsAdmitted.simpl_ext_prog], the simulation
    from [ext_prog t Ex2] to [Ex2], and that backend simulation, then
    [FrontendEntry.main_export_behaves].  Every compiler whose backend from SimplLocals' output on
    is such a simulation gives the conclusion: CompCert's ([main_compiled_ext], by
    [ClightBackendSemantics.back_correct]) and Make(P)'s for every [P : CompCertP7.Params7]
    (WrapOfBridge.v, by BackAt.v's [back_correct_at]).  Every input, program, table and
    assembly, as [main_compiled_ext]. *)
Theorem main_compiled_fsim (fb : Clight.program -> Clight.program -> bool) i x main w (Eall Ern Ex Ex2 : Clight.program) (mt m : list (ident * ident))
  (t : list (ident * Clight.fundef)) (tp : Asm.program) (A : list external_function)
  (rt : Clight.program -> Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface)
  (rows : list (external_function * Events.extcall_sem)) :
  Bridge.FrontendEntry.runtime_meets A rt ->
  (forall cq, Bridge.FrontendEntry.main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  Bridge.FrontendEntry.main_check_adm_b A i main = true ->
  Bridge.FrontendEntry.main_chain_adm_b fb A i x main Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true ->
  Frontend.Globals.check_rn m Ern (Bridge.CallsAdmitted.ext_prog t Ex) = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Bridge.FrontendEntry.main_sound_at fb A rows Eall ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) (fun ef => In ef A) ->
  Bridge.CallsAdmitted.ext_only t -> SimplLocals.transf_program Ex = Errors.OK Ex2 ->
  forward_simulation (Clight.semantics2 (Bridge.CallsAdmitted.ext_prog t Ex2)) (Clight.semantics2 Ex2) ->
  forward_simulation (Clight.semantics2 Ex2) (Asm.semantics tp) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros MT R EC K T N SA ROWS INC FB EX X S I BK.
  exact (Bridge.FrontendEntry.main_export_behaves fb i x main w Eall Ern _ mt m tp A rt rows MT R EC K T N SA
    ROWS INC FB EX
    (compose_forward_simulations
       (Bridge.ClightBackendSemantics.simpl_correct _ _ (Bridge.CallsAdmitted.simpl_ext_prog t Ex Ex2 X S))
       (compose_forward_simulations I BK))
    (Asm.semantics_determinate tp)).
Qed.

(** THE FRONT END DOWN TO THE ASSEMBLY OF AN EXPORT THAT DEFINES ITS HELPERS:
    [FrontendEntry.main_export_behaves] at [CallsAdmitted.ext_prog t Ex] (the export [Ex] with
    the functions of the table [t] replaced by externals, so the chain and the renaming checks
    are at the program with the helpers admitted) and the assembly [tp] of [Ex], the forward
    simulation by [CallsAdmitted.ext_route].  It is
    [main_compiled_fsim] at CompCert's backend, [ClightBackendSemantics.back_correct].  Every input [i], identifier [x], C0 [main], word
    [w], programs [Eall], [Ern], [Ex], [Ex2], table [t], assembly [tp], table [A], runtime
    family [rt] and list [rows].  The premises beyond those of [main_compiled_adm] at
    [ext_prog t Ex]: [CallsAdmitted.ext_only t] (every function of [t] is external), SimplLocals'
    output [Ex2] of [Ex] and a forward simulation from [ext_prog t Ex2] to [Ex2] at
    [Clight.semantics2] (the helpers' bodies in [Ex2] internalize the externals of [t]).  It holds
    at every second main check [fb] of FrontendEntry.v's either-main
    check, sound at [Eall] ([FrontendEntry.main_sound_at fb A rows Eall]): C0's main at
    [fb := fun _ _ => false] ([FrontendEntry.main_sound_at_false]), WrapOf's field main at
    FieldMain.v's [field_call_adm_b] ([wrapof_main_sound]). *)
Theorem main_compiled_ext (fb : Clight.program -> Clight.program -> bool) i x main w (Eall Ern Ex Ex2 : Clight.program) (mt m : list (ident * ident))
  (t : list (ident * Clight.fundef)) (tp : Asm.program) (A : list external_function)
  (rt : Clight.program -> Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface)
  (rows : list (external_function * Events.extcall_sem)) :
  Bridge.FrontendEntry.runtime_meets A rt ->
  (forall cq, Bridge.FrontendEntry.main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  Bridge.FrontendEntry.main_check_adm_b A i main = true ->
  Bridge.FrontendEntry.main_chain_adm_b fb A i x main Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true ->
  Frontend.Globals.check_rn m Ern (Bridge.CallsAdmitted.ext_prog t Ex) = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Bridge.FrontendEntry.main_sound_at fb A rows Eall ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) (fun ef => In ef A) ->
  Bridge.CallsAdmitted.ext_only t -> SimplLocals.transf_program Ex = Errors.OK Ex2 ->
  forward_simulation (Clight.semantics2 (Bridge.CallsAdmitted.ext_prog t Ex2)) (Clight.semantics2 Ex2) ->
  Compiler.transf_clight_program Ex = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros MT R EC K T N SA ROWS INC FB EX X S I C.
  exact (main_compiled_fsim fb i x main w Eall Ern Ex Ex2 mt m t tp A rt rows MT R EC K T N SA ROWS INC FB EX X S I
    (Bridge.ClightBackendSemantics.back_correct Ex Ex2 tp S C)).
Qed.

(** RUNTIME INCLUSION AT A FIELD MAIN: [main_compiled_fsim] with its
    simulation from [ext_prog t P2] to [P2] given by the runtime's own Clight bodies.  When the
    bodies in SimplLocals' output [P2] of the linked program [P] of the functions of the helper
    table [t] meet the rows [T] ([ExportStage.table_bodies T t P2]) and the rows hold at
    CompCert's semantics, [ExportStage.table_ext_bodies] and [ExportStage.casted_internalize]
    give that simulation; the checks are at [ext_prog t P] (the linked program with the
    runtime functions of [t] replaced by externals).  Then the assembly [tp] of every backend
    simulation of [P2] behaves as [Terminates E0 w] and has no other behaviour.  Every second
    main check [fb], input [i], identifier [x], C0 [main], word [w], programs [Eall], [Ern],
    [P], [P2], table [A] of admitted externals listed by the rows [T], helper table [t],
    assembly [tp] and runtime family [rt].  Its corollaries: [entry_linked_table] (an entry,
    [fb := fun _ _ => false], CompCert's backend) and [wrapof_main_fsim] (WrapOf's field main at
    [T := Transport.helper_rows] and [t := ExportStage.wrapof_t3], ExportStage.v's
    [wrapof_t3_table]), so WrapOfBridge.v's [wrapof_main_compiled_at] and WrapOfRowC.v's
    [wrapof_main_compiled_rowC] (Make(Row)'s equation proved at RowC) go through it. *)
Theorem main_linked_fsim (fb : Clight.program -> Clight.program -> bool) i x main w (Eall Ern P P2 : Clight.program) (mt m : list (ident * ident))
  (t : list (ident * Clight.fundef)) (tp : Asm.program) (A : list external_function)
  (rt : Clight.program -> Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface)
  (T : list (external_function * Events.extcall_sem)) :
  Bridge.FrontendEntry.runtime_meets A rt ->
  (forall cq, Bridge.FrontendEntry.main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  Bridge.FrontendEntry.main_check_adm_b A i main = true ->
  Bridge.FrontendEntry.main_chain_adm_b fb A i x main Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true ->
  Frontend.Globals.check_rn m Ern (Bridge.CallsAdmitted.ext_prog t P) = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) T) -> incl A (map fst T) ->
  Bridge.FrontendEntry.main_sound_at fb A T Eall ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) (fun ef => In ef A) ->
  Bridge.CallsAdmitted.ext_only t -> SimplLocals.transf_program P = Errors.OK P2 ->
  Bridge.ExportStage.table_bodies T t P2 ->
  forward_simulation (Clight.semantics2 P2) (Asm.semantics tp) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros MT R EC K Tg Rn SA ROWS INC FB EX X S B BK.
  exact (main_compiled_fsim fb i x main w Eall Ern P P2 mt m t tp A rt T MT R EC K Tg Rn SA ROWS INC FB EX X S
    (Bridge.ExportStage.casted_internalize P2 t (Bridge.ExportStage.table_ext_bodies T t P2 ROWS B)) BK).
Qed.

(** Every semantics simulates itself (lock-step, at equal states). *)
Lemma fsim_refl (L : semantics) : forward_simulation L L.
Proof.
  apply forward_simulation_step with (match_states := eq).
  - intros id. reflexivity.
  - intros s1 I0. exists s1. split; [exact I0 | reflexivity].
  - intros s1 s2 r <- F. exact F.
  - intros s1 tr s1' St s2 <-. exists s1'. split; [exact St | reflexivity].
Qed.

(** The empty table replaces nothing. *)
Lemma ext_prog_nil p : Bridge.CallsAdmitted.ext_prog nil p = p.
Proof.
  assert (M: forall l, map (Bridge.CallsAdmitted.ext_def nil) l = l).
  { induction l as [|[i g] l IH]; [reflexivity|]. cbn [map]. rewrite IH. reflexivity. }
  destruct p. unfold Bridge.CallsAdmitted.ext_prog. cbn [Ctypes.prog_defs Ctypes.prog_public
    Ctypes.prog_main Ctypes.prog_types Ctypes.prog_comp_env Ctypes.prog_comp_env_eq].
  rewrite M. reflexivity.
Qed.

(** THE NEW PREMISES OF [main_compiled_ext] ARE SATISFIABLE: at every Clight program [Ex] that
    CompCert compiles, the empty table meets [ext_only], SimplLocals translates [Ex], and the
    forward simulation holds ([fsim_refl]); the empty table replaces nothing, so
    [main_compiled_ext] there is [main_compiled_adm].  A nonempty table is not shown here. *)
Theorem ext_stage_satisfiable Ex tp : Compiler.transf_clight_program Ex = Errors.OK tp ->
  exists t Ex2, Bridge.CallsAdmitted.ext_only t /\ SimplLocals.transf_program Ex = Errors.OK Ex2 /\
    forward_simulation (Clight.semantics2 (Bridge.CallsAdmitted.ext_prog t Ex2)) (Clight.semantics2 Ex2) /\
    Bridge.CallsAdmitted.ext_prog t Ex = Ex.
Proof.
  intros C. destruct (SimplLocals.transf_program Ex) as [Ex2|e] eqn:T.
  - exists nil, Ex2. split; [intros i fd F; discriminate F|]. split; [reflexivity|].
    rewrite !ext_prog_nil. split; [apply fsim_refl | reflexivity].
  - exfalso. unfold Compiler.transf_clight_program, Compiler.time in C.
    rewrite ! Compiler.compose_print_identity in C. simpl in C. rewrite T in C. simpl in C. discriminate C.
Qed.

(** ** A table that admits [lean_big_usize_to_nat] *)

(** The signature of [lean_big_usize_to_nat] in the exports (one 64-bit word to an object). *)
Definition sig_big_nat : signature := mksignature (Xlong :: nil) Xptr cc_default.

Definition big_nat_ef : external_function := EF_external "lean_big_usize_to_nat"%string sig_big_nat.

(** The nonempty table of the non-vacuity theorem: [lean_big_usize_to_nat] alone. *)
Definition big_A : list external_function := big_nat_ef :: nil.

(** A model for the non-vacuity theorem only, not a claim about the runtime's representation
    of a big natural: a fresh 16-byte object with lean.h's header at the tag 250 and the
    argument word at offset 8. *)
Definition big_nat_spec (args : list val) : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vlong n :: nil => Some (Ptrofs.repr 16, header_stores 16 0 250 ++ (Mint64, 8, Vlong n) :: nil)
  | _ => None
  end.

Lemma big_nat_spec_args args r : big_nat_spec args = Some r -> Forall numeric args.
Proof.
  unfold big_nat_spec; intros S. destruct args as [|[] [|]]; try discriminate S. repeat constructor.
Qed.

Lemma big_nat_spec_stores args sz l : big_nat_spec args = Some (sz, l) -> stores_numeric l.
Proof.
  unfold big_nat_spec; intros S. destruct args as [|[] [|]]; try discriminate S.
  injection S as <- <-. unfold stores_numeric, header_stores. cbn [app]. repeat constructor.
Qed.

(** The row of [lean_big_usize_to_nat] at the model [big_nat_spec]. *)
Definition big_rows : list (external_function * extcall_sem) := (big_nat_ef, alloc_init_sem big_nat_spec) :: nil.

(** Satisfiable.v's [ES inits] with [lean_big_usize_to_nat] at its signature at
    [alloc_init_sem big_nat_spec]. *)
Definition es_big (inits : list string) : string -> signature -> extcall_sem := fun name sg =>
  runtime_entry name "lean_big_usize_to_nat"%string sg sig_big_nat (alloc_init_sem big_nat_spec)
    (Bridge.Satisfiable.ES inits name sg).

Lemma es_big_hit inits : es_big inits "lean_big_usize_to_nat"%string sig_big_nat = alloc_init_sem big_nat_spec.
Proof. unfold es_big. apply runtime_entry_hit. Qed.

(** NON-VACUITY AT A TABLE THAT ADMITS [lean_big_usize_to_nat]: at every list [inits], one
    semantics with CompCert's [extcall_properties] at every name and signature ([es_big inits])
    meets, at the nonempty table [big_A], [Transport.row_ok] (stated over it,
    [Satisfiable.row_at]) at [big_rows] at every pair of programs, the inclusion of [big_A] in
    the externals of [big_rows] and [Globals.ext_rename_at] (stated over it,
    [Satisfiable.rename_at]) at [big_A] at every renaming: the premises of
    [FrontendEntry.entry_compiled_at] and [main_compiled_ext] that name the external
    semantics.  [LeanRuntimeContracts.alloc_init_sem_ok] and [Transport.alloc_init_inj] at
    [big_nat_spec]. *)
Theorem big_nat_satisfiable : forall inits : list string, exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ big_A <> nil /\
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) big_rows) /\ incl big_A (map fst big_rows) /\
  (forall g, Bridge.Satisfiable.rename_at ES g (fun ef => In ef big_A)).
Proof.
  intros inits. exists (es_big inits). split; [|split; [discriminate|split; [|split]]].
  - intros name sg. unfold es_big. cbv beta.
    apply runtime_entry_ok; [|apply Bridge.Satisfiable.es_properties].
    exact (alloc_init_sem_ok big_nat_spec big_nat_spec_args big_nat_spec_stores sig_big_nat eq_refl).
  - intros p q. unfold big_rows. apply Forall_cons; [|apply Forall_nil].
    unfold Bridge.Satisfiable.row_at, Bridge.Satisfiable.meets_at, Bridge.Satisfiable.allows_at.
    cbn [fst snd Bridge.Satisfiable.ext_sem big_nat_ef]. rewrite es_big_hit.
    split; [intros ? ? ? ? ? H; exact H|].
    split; [intros ? ? ? ? ? H; exact H|].
    apply Frontend.Transport.alloc_init_inj; [exact big_nat_spec_args | exact big_nat_spec_stores].
  - exact (incl_refl _).
  - intros g se se' _ ef I vargs m t vres m' C. unfold big_A in I. cbn [In] in I.
    destruct I as [<- | []]. cbn [Bridge.Satisfiable.ext_sem big_nat_ef] in C |- *.
    rewrite es_big_hit in C |- *.
    destruct C as [args sz l m0 m1 b m2 SP AL ST]. rewrite Frontend.Globals.rtr_E0.
    econstructor; eassumption.
Qed.

(** * A field main at its admitted table, from the three Lean rules

    At every input [i], identifier [ix], C0 main [main], word [w] and table [A] at which the check
    [FrontendEntry.main_check_adm_b] passes, at every list of initializers and helper relations,
    under the three contract records at CompCert's semantics, an imported Lean statement that the
    field main runs at every runtime with the box, allocation and store rules
    ([BridgeWrapOf.BoxRule], [BridgeWrapOf.AllocRule], [BridgeWrapOf.SetRule]; a premise
    [Box]), and the translations' blocks not volatile (computed at each program from
    [ContractEntry.program_of_lean_not_volatile]), every translation of the main terminates with
    [w] and the empty trace.  [FrontendEntry.main_check_terminates] at the contract runtime of the
    record table ([table_runtime_meets] with [HelperAlloc.record_table_allows]), the three rules
    by [ContractEntry.contract_box_rule], [contract_alloc_rule] and [contract_set_rule].  WrapOf
    ([wrapof_table_terminates]) and CallChain (CallChainTable.v) are its corollaries. *)
Theorem rules_table_terminates i ix main w (A : list external_function) inits init_run mark_run io_error cq :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box (forall rt, Bridge.ImportStep.BridgeWrapOf_BoxRule rt ->
    Bridge.ImportStep.BridgeWrapOf_AllocRule rt -> Bridge.ImportStep.BridgeWrapOf_SetRule rt ->
    Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i ix main w rt) ->
  (forall cq', Bridge.FrontendEntry.main_program i ix main = Errors.OK cq' ->
    forall b, Senv.block_is_volatile (Clight.globalenv cq') b = false) ->
  Bridge.FrontendEntry.main_check_adm_b A i main = true ->
  Bridge.FrontendEntry.main_program i ix main = Errors.OK cq ->
  Bridge.BackendCertificateSemantics.lean_terminates (Clight.semantics1 cq) Events.E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros Rc Mi Rh [F] NV C P.
  refine (Bridge.FrontendEntry.main_check_terminates i ix main w A
    (fun cq => Bridge.ContractEntry.contract_runtime
       (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
       (Clight.globalenv cq)) cq _ _ C P).
  - apply table_runtime_meets. intros ef _. destruct ef; cbn [Bridge.ContractEntry.table_allows]; try exact I.
    exact (Bridge.HelperAlloc.record_table_allows _ _ _ _ _ Rc Mi Rh _ _).
  - intros cq' Q.
    destruct (Bridge.ContractEntry.contract_box_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq')) as [Bx].
    destruct (Bridge.ContractEntry.contract_alloc_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq')) as [Al].
    destruct (Bridge.ContractEntry.contract_set_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq') (NV cq' Q)) as [St].
    exact (Bridge.EvalExpr.box _ (F _ Bx Al St)).
Qed.

(** * WrapOf's field main at its admitted table

    [WrapOf.wrapOf]'s field main ([BridgeWrapOf.wrapOfFieldMain x] at [BridgeWrapOf.wrapOfInput],
    compose/WrapOfEntryStatement.lean) is a C0 main that calls the runtime, not an [Entry]: it
    reaches the externals [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set].
    [entry_check_b] (the empty table) refuses it; [FrontendEntry.main_check_adm_b] accepts it
    at [wrapof_A], the table of those three ([wrapof_check_adm], by evaluation). *)
Local Abbreviation LW_input := Bridge.ImportStep.BridgeWrapOf_wrapOfInput.
Local Abbreviation LW_main := Bridge.ImportStep.BridgeWrapOf_wrapOfFieldMain.
Local Abbreviation LW_id := Bridge.ImportStep.BridgeShortPath_entryIdentifier.

Definition wrapof_A : list external_function :=
  EF_external "lean_box_uint32"%string Bridge.LeanRuntimeContracts.sig_box_uint32 ::
  EF_external "lean_alloc_ctor"%string Bridge.LeanRuntimeContracts.sig_alloc_ctor ::
  EF_external "lean_ctor_set"%string Bridge.LeanRuntimeContracts.sig_ctor_set :: nil.

Lemma wrapof_check_adm x : Bridge.FrontendEntry.main_check_adm_b wrapof_A LW_input (LW_main x) = true.
Proof.
  unfold Bridge.FrontendEntry.main_check_adm_b, Bridge.EntryCheck.entry_check.
  rewrite <- Bridge.EntryCheck.entry_check_at_erase.
  with_strategy transparent [Archi.ptr64] lazy. vm_compute. reflexivity.
Qed.

(** WRAPOF'S FIELD MAIN TERMINATES AT ITS TABLE: at every word [x], list of initializers and
    helper relations, under the three contract records at CompCert's semantics and the imported
    Lean statement [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported), the translation of
    the field main terminates with [x] and the empty trace.  [rules_table_terminates] at
    [wrapof_A] ([wrapof_check_adm]); the blocks not volatile by evaluation. *)
Theorem wrapof_table_terminates x inits init_run mark_run io_error cq :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Bridge.FrontendEntry.main_program LW_input LW_id (LW_main x) = Errors.OK cq ->
  Bridge.BackendCertificateSemantics.lean_terminates (Clight.semantics1 cq) Events.E0 (Bridge.Expr.uint32_of_lean x).
Proof.
  intros Rc Mi Rh [F].
  refine (rules_table_terminates LW_input LW_id (LW_main x) x wrapof_A inits init_run mark_run io_error cq
    Rc Mi Rh (Bridge.EvalExpr.box _ (fun rt Bx Al St => F rt Bx Al St x)) _ (wrapof_check_adm x)).
  intros cq' Q. unfold Bridge.FrontendEntry.main_program in Q.
  exact (Bridge.ContractEntry.program_of_lean_not_volatile _ _ Q
    ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity)).
Qed.

(** * The export renamed to the translation's identifiers

    ccomp's export of a C file names its globals, functions, variables and composite tags by
    sequential positives ([Definition _x : ident := N%positive]); the translation of the same
    program names them by [lean_source_ident] of their C names.  [TransportCheck.chain_adm_b]
    compares the translation [p] with a program [e] by identifier ([Inject.side_b]: every
    global that [p]'s [main] reaches is defined in [mid (with_types p e) e], whose identifiers
    are [e]'s), so at the export itself the check refuses every global that [main] reaches
    except [main] ([chain_adm_b wrapof_A] at the raw export: [side_b] false), and the
    other checks pass with nothing compared.  The chain is to the export renamed by its name
    table, as c4.sh and c5.sh build it for the entries.  At every export [E] and name table
    [names] (each identifier of the export with a C name: c4.py names, or typedef_names.py,
    which names the composites declared without a tag by their typedefs; a hint, since every
    check below is proved for every table):

    - [export_all names E]: [E] renamed by [FrontendCompare.export_renaming names], composite
      tags included (c4.sh's [E_all]), the program the chain compares with the translation;
    - [export_rn names E]: [E] with every identifier but the composite tags renamed
      ([Globals.rename_prog], c4.sh's [E_rn]);
    - [export_pairs names]: the pairs [(r x, x)] of the renaming at the table's identifiers,
      the map of [Tags.check_tags] (from [export_all] to [export_rn]) and [Globals.check_rn]
      (from [export_rn] to [E]). *)
Definition export_all (names : list (ident * string)) (E : Clight.program) : Clight.program :=
  let r := Frontend.FrontendCompare.export_renaming names in
  match Ctypes.make_program (map (Frontend.FrontendCompare.rn_composite r) (Ctypes.prog_types E))
          (map (fun x => (r (fst x), Frontend.FrontendCompare.rn_globdef r (snd x))) (Ctypes.prog_defs E))
          (map r (Ctypes.prog_public E)) (r (Ctypes.prog_main E)) with
  | Errors.OK q => q
  | Errors.Error _ => E
  end.

Definition export_rn (names : list (ident * string)) (E : Clight.program) : Clight.program :=
  Frontend.Globals.rename_prog (Frontend.FrontendCompare.export_renaming names) E.

Definition export_pairs (names : list (ident * string)) : list (ident * ident) :=
  map (fun x => (Frontend.FrontendCompare.export_renaming names (fst x), fst x)) names.

(** * WrapOf's field main to ccomp's export of WrapOfWrap.c

    One program and one table, those of [SemKWrapOf] (the route [SemK.route_K]): ccomp's
    export of WrapOfWrap.c, [HelperExports.ExportWrapOfWrap.prog] (WrapOf.c's [wrap] and
    [wrapOf] with lean.h's helpers and the [main] [lean_unbox (lean_ctor_get (wrapOf 7, 0))]),
    the five helpers of [SemKWrapOf.wrapof_h], and the export's name table
    [NamesWrapOfWrap.names] (generated by compose/run.sh: typedef_names.py of ExportWrapOfWrap.v
    and lean.h, c4.py's table with the composites [__884] and [__891], which lean.h declares
    without a tag, named [lean_object] and [lean_ctor_object] by their typedefs, as the
    translation names them).  The word is 7. *)
Local Abbreviation LW_x7 := (Bridge.Expr.uint32_to_lean (Integers.Int.repr 7)).

(** The export with the five helpers of [SemKWrapOf.wrapof_h] replaced by the externals
    [EF_external "<name>" sg] at their types ([SemK.ext_table] at the export,
    [CallsAdmitted.ext_prog]). *)
Definition wrapof_q1 : Clight.program :=
  Bridge.CallsAdmitted.ext_prog
    (Bridge.SemK.ext_table HelperExports.ExportWrapOfWrap.prog Bridge.SemKWrapOf.wrapof_h)
    HelperExports.ExportWrapOfWrap.prog.

(** [wrapof_q1] renamed by the export's name table: [wrapof_all] with its tags, [wrapof_rn]
    without. *)
Definition wrapof_all : Clight.program := export_all Bridge.NamesWrapOfWrap.names wrapof_q1.
Definition wrapof_rn : Clight.program := export_rn Bridge.NamesWrapOfWrap.names wrapof_q1.

(** The functions of [wrapof_all] with the [main] of the translation [cq] (the field main), the
    program to which [TransportCheck.chain_terminates_adm] carries [cq]'s run. *)
Definition wrapof_swap (cq : Clight.program) : Clight.program :=
  Frontend.TransportCheck.main_swap (Frontend.TransportCheck.with_types cq wrapof_all) wrapof_all.

(** THE CHAIN PASSES AT THE RENAMED EXPORT: [TransportCheck.chain_adm_b] at [wrapof_A] from
    the translation of WrapOf's field main at the word 7 to [wrapof_all] (computed by [lazy]
    with c5.sh's transparent constants, as c5.sh's chain lemmas are; the strict [vm_compute]
    would build the bounds of the Lean literals in the unary [Nat]).  Every global that the
    field main reaches (WrapOf.c's [wrapOf] and [wrap], and the three externals) is defined in the renamed
    export, and [Skip.check_norm] compares the translation's [wrapOf] with ccomp's.  One
    program. *)
Lemma wrapof_chain_adm cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Frontend.TransportCheck.chain_adm_b wrapof_A Frontend.FrontendCompare.globdef_b cq wrapof_all = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) with
    | Errors.OK cq' => Frontend.TransportCheck.chain_adm_b wrapof_A Frontend.FrontendCompare.globdef_b cq' wrapof_all
    | Errors.Error _ => false end = true).
  { with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr
      Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq
      Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq
      calling_convention_eq signature_eq chunk_eq external_function_eq] lazy.
    reflexivity. }
  rewrite P in H. exact H.
Qed.

(** THE RENAMING CHECKS AT THE EXPORT (computed): [Tags.check_tags] from [wrapof_all] to
    [wrapof_rn] and [Globals.check_rn] from [wrapof_rn] to [wrapof_q1] at the export's pairs,
    and [Inject.side_b] at [wrapof_rn] (the premises of [Tags.check_tags_sim] and
    [TransportCheck.NoExtRn.rn_terminates_adm] that are booleans).  One program. *)
Lemma wrapof_rename_checks :
  Frontend.Tags.check_tags (export_pairs Bridge.NamesWrapOfWrap.names) wrapof_all wrapof_rn = true /\
  Frontend.Globals.check_rn (export_pairs Bridge.NamesWrapOfWrap.names) wrapof_rn wrapof_q1 = true /\
  Frontend.Inject.side_b wrapof_rn wrapof_rn = true.
Proof. split; [vm_compute; reflexivity | split; vm_compute; reflexivity]. Qed.

(** [wrapof_A]'s three externals are the first components of [Transport.helper_rows]. *)
Lemma wrapof_A_rows : incl wrapof_A (map fst Frontend.Transport.helper_rows).
Proof.
  intros ef I. cbn [wrapof_A Frontend.Transport.helper_rows Frontend.Transport.alloc_box_rows map fst app In] in I |- *.
  tauto.
Qed.

(** WRAPOF'S FIELD MAIN RUNS AT EVERY PROGRAM WHERE THE CHAIN PASSES: under
    [wrapof_swap_terminates]'s premises and [TransportCheck.chain_adm_b] at [wrapof_A] from the
    translation [cq] to a program [e], [main_swap (with_types cq e) e] (the functions of [e] with
    the translation's [main]) has a run that terminates with 7 and the empty trace at
    [Clight.semantics1].  [wrapof_table_terminates] at the word 7, then
    [TransportCheck.chain_terminates_adm].  Every [e]; the translation of the field main at the
    word 7. *)
Lemma wrapof_swap_at inits init_run mark_run io_error cq e :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Frontend.TransportCheck.chain_adm_b wrapof_A Frontend.FrontendCompare.globdef_b cq e = true ->
  Bridge.BackendCertificateSemantics.lean_terminates
    (Clight.semantics1 (Frontend.TransportCheck.main_swap (Frontend.TransportCheck.with_types cq e) e)) Events.E0
    (Integers.Int.repr 7).
Proof.
  intros Rc Mi Rh F ROWS P C.
  pose proof (wrapof_table_terminates LW_x7 inits init_run mark_run io_error cq Rc Mi Rh F P) as Tm.
  rewrite Bridge.Expr.uint32_of_to in Tm.
  exact (proj2 (Frontend.TransportCheck.chain_terminates_adm Frontend.FrontendCompare.globdef_b
    Frontend.Globals.globdef_b_eq wrapof_A Frontend.Transport.helper_rows cq e C (ROWS _ _) wrapof_A_rows _ _ Tm)).
Qed.

(** WRAPOF'S FIELD MAIN RUNS AT THE FUNCTIONS OF THE EXPORT: at every list of initializers and
    helper relations, under the three contract records at CompCert's semantics, the imported
    Lean statement [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported) and
    [Transport.row_ok] at the three rows of [Transport.helper_rows] (at one semantics with
    [extcall_properties]: [helper_rows_satisfiable]), every translation [cq] of the field main
    at the word 7 has a run of [wrapof_swap cq] (the functions of the renamed export with the
    five helpers external, and the translation's [main]) that terminates with 7 and the empty
    trace at [Clight.semantics1].  [wrapof_table_terminates] at the word 7, then
    [TransportCheck.chain_terminates_adm] at [wrapof_chain_adm].  One program. *)
Theorem wrapof_swap_terminates inits init_run mark_run io_error cq :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.BackendCertificateSemantics.lean_terminates (Clight.semantics1 (wrapof_swap cq)) Events.E0
    (Integers.Int.repr 7).
Proof.
  intros Rc Mi Rh F ROWS P.
  exact (wrapof_swap_at inits init_run mark_run io_error cq wrapof_all Rc Mi Rh F ROWS P (wrapof_chain_adm cq P)).
Qed.

(** * The export's internalize stage at [lean_alloc_ctor] and the route to the assembly

    [wrapof_t1 f]: the one-entry table of [AdmWrapOfWrap] (helper_exports.sh --adm) at
    ccomp's export of WrapOfWrap.c: [lean_alloc_ctor] replaced by the external
    [CallsAdmitted.ctor_ef] at the type of its body [f] after SimplLocals
    ([CallsAdmitted.ext_fd]). *)
Definition wrapof_t1 (f : Clight.function) : list (ident * Clight.fundef) :=
  (HelperExports.ExportWrapOfWrap._lean_alloc_ctor,
   Bridge.CallsAdmitted.ext_fd Bridge.CallsAdmitted.ctor_ef f) :: nil.

(** THE INTERNALIZE STAGE OF [main_compiled_ext] AT WRAPOF'S EXPORT, AT A NONEMPTY TABLE: under
    the helper and runtime records at CompCert's semantics, SimplLocals translates ccomp's export
    of WrapOfWrap.c to a program [Ex2] whose [lean_alloc_ctor] is an internal function [f], and
    the table [wrapof_t1 f] (one entry, not [nil]) meets [main_compiled_ext]'s three
    internalize premises at [Ex := ExportWrapOfWrap.prog]: [CallsAdmitted.ext_only], SimplLocals'
    output [Ex2], and the forward simulation from [ext_prog (wrapof_t1 f) Ex2] to [Ex2] at
    [Clight.semantics2] (the body of [lean_alloc_ctor] internalizes the external).
    [AdmWrapOfWrap.export_internalize_on] with its [extcall_properties] premise at CompCert's
    [Events.external_functions_properties] (trusted, compose/trusted-assumptions.txt), and
    [CallsAdmitted.ctor_ext_only].  The other four helpers of [SemKWrapOf.wrapof_h] keep their
    bodies.  One program; the premises are the two records (satisfiable: PREMISES.md E7).
    [main_compiled_ext] itself has no instance at WrapOf's field main (PREMISES.md E11). *)
Theorem wrapof_ext_stage init_run mark_run io_error :
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  LeanRuntimeContracts external_functions_sem ->
  exists (Ex2 : Clight.program) (f : Clight.function),
    SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK Ex2 /\
    Maps.PTree.get HelperExports.ExportWrapOfWrap._lean_alloc_ctor
      (AST.prog_defmap (Ctypes.program_of_program Ex2)) =
      Some (@AST.Gfun Clight.fundef Ctypes.type (@Ctypes.Internal Clight.function f)) /\
    wrapof_t1 f <> nil /\ Bridge.CallsAdmitted.ext_only (wrapof_t1 f) /\
    forward_simulation (Clight.semantics2 (Bridge.CallsAdmitted.ext_prog (wrapof_t1 f) Ex2))
      (Clight.semantics2 Ex2).
Proof.
  intros Rh Rc.
  destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [Ex2|msg] eqn:T;
    [| vm_compute in T; discriminate T].
  destruct (HelperExports.AdmWrapOfWrap.export_internalize_on Ex2 T init_run mark_run io_error Rh Rc
    (external_functions_properties _ _)) as (f & DM & _ & Sim).
  exists Ex2, f. split; [reflexivity|]. split; [exact DM|]. split; [unfold wrapof_t1; discriminate|].
  split; [exact (Bridge.CallsAdmitted.ctor_ext_only _ f) | exact Sim].
Qed.

(** THE REMAINING OBLIGATION from WrapOf's field main at the word 7 to ccomp's export, stated:
    under the three contract records at CompCert's semantics, at the body [f] of
    [lean_alloc_ctor] in SimplLocals' output [Ex2] of the export and at every translation [cq]
    of the field main, if [wrapof_swap cq] (the functions of the renamed export with the five
    helpers of [SemKWrapOf.wrapof_h] external, and the translation's [main]) terminates with 7
    and the empty trace at [Clight.semantics1], so does the export with [lean_alloc_ctor]
    external ([ext_prog (wrapof_t1 f)], the program of [AdmWrapOfWrap.export_route]).  Three
    steps that no theorem here proves: (M) the [main]: the field main reads the field inline
    ([(uint32_t)(((uint64_t * ) $3)[1] >> 1)], EmitC's [fieldRead]) where the export's [main]
    calls [lean_ctor_get] and [lean_unbox], externals of [wrapof_all] whose semantics at
    [external_functions_sem] no record constrains; (R) the renaming back from [wrapof_all] to
    [wrapof_q1] ([wrapof_rename_checks], [Tags.check_tags_sim] and
    [TransportCheck.NoExtRn.rn_terminates_adm], whose rows and [Globals.ext_rename_at] premises
    are at the five externals); and (U') the four helpers other than [lean_alloc_ctor]
    ([lean_box_uint32], [lean_ctor_set], [lean_ctor_get], [lean_unbox]): the export runs their
    bodies where [wrapof_q1] calls externals.  The step (U) at [lean_alloc_ctor] is
    [wrapof_ext_stage], used through [export_route] below. *)
Definition wrapof_export_step : Prop :=
  forall inits init_run mark_run io_error,
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  forall (Ex2 : Clight.program) (f : Clight.function),
  SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK Ex2 ->
  Maps.PTree.get HelperExports.ExportWrapOfWrap._lean_alloc_ctor
    (AST.prog_defmap (Ctypes.program_of_program Ex2)) =
    Some (@AST.Gfun Clight.fundef Ctypes.type (@Ctypes.Internal Clight.function f)) ->
  forall cq, Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.BackendCertificateSemantics.lean_terminates (Clight.semantics1 (wrapof_swap cq)) Events.E0
    (Integers.Int.repr 7) ->
  Bridge.BackendCertificateSemantics.lean_terminates
    (Clight.semantics1 (Bridge.CallsAdmitted.ext_prog (wrapof_t1 f) HelperExports.ExportWrapOfWrap.prog))
    Events.E0 (Integers.Int.repr 7).

(** THE CHAIN FROM [wrapof_table_terminates] TO THE ASSEMBLY, as far as it goes: at every list
    of initializers, helper relations and assembly [tp] of a compilation of ccomp's export of
    WrapOfWrap.c, under the premises of [wrapof_swap_terminates] and the obligation
    [wrapof_export_step], [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour.  [wrapof_swap_terminates] at the translation of [ContractEntry.wrapof_field_behaves],
    the obligation at SimplLocals' output, then [AdmWrapOfWrap.export_route] (the export with
    the external [lean_alloc_ctor] is simulated by [tp]: [CallsAdmitted.ext_route] at
    [export_internalize_on], CompCert's proofs) and [ShortPath.terminates_behaves_unique] with
    [Asm.semantics_determinate].  One program, every compilation of it; the table of the
    assembly step is [wrapof_t1] (nonempty).  Not a release-route theorem:
    [wrapof_export_step] has no satisfiability instance (PREMISES.md E17). *)
Theorem wrapof_export_behaves inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  wrapof_export_step ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh F ROWS O C.
  destruct (Bridge.ContractEntry.wrapof_field_behaves LW_x7 inits init_run mark_run io_error Rc Mi Rh F)
    as (cq & P & _).
  pose proof (wrapof_swap_terminates inits init_run mark_run io_error cq Rc Mi Rh F ROWS P) as H.
  destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [Ex2|msg] eqn:T;
    [| vm_compute in T; discriminate T].
  destruct (HelperExports.AdmWrapOfWrap.export_route Ex2 T init_run mark_run io_error Rh Rc) as (f & DM & R).
  exact (Bridge.ShortPath.terminates_behaves_unique _ _ _
    (Frontend.TransportCheck.fsim_terminates _ _ (R tp C) _ _
      (O inits init_run mark_run io_error Rc Mi Rh Ex2 f T DM cq P H))
    I (Asm.semantics_determinate tp)).
Qed.

(** * (M): the export's [main] with [lean_ctor_get] and [lean_unbox] internal

    [wrapof_q3]: ccomp's export of WrapOfWrap.c with the first three helpers of
    [SemKWrapOf.wrapof_h] ([lean_box_uint32], [lean_alloc_ctor], [lean_ctor_set], the three
    externals of [wrapof_A]) replaced by externals; [lean_ctor_get], [lean_unbox],
    [lean_ctor_obj_cptr] and [lean_to_ctor] keep their bodies (before SimplLocals).
    [wrapof_all3] is [wrapof_q3] renamed by the export's name table, as [wrapof_all] is
    [wrapof_q1].  The step from the translation's field main to the export's [main] is
    [FieldMain.field_call_adm_b_terminates] (every program pair) at these two programs. *)
Local Abbreviation wr3 := (Frontend.FrontendCompare.export_renaming Bridge.NamesWrapOfWrap.names).
Local Abbreviation X_o := HelperExports.ExportWrapOfWrap._o.
Local Abbreviation X_i := HelperExports.ExportWrapOfWrap._i.
Local Abbreviation X_t1 := HelperExports.ExportWrapOfWrap._t'1.
Local Abbreviation X_obj := HelperExports.ExportWrapOfWrap.__884.
Local Abbreviation X_cobj := HelperExports.ExportWrapOfWrap.__891.
Local Abbreviation X_hdr := HelperExports.ExportWrapOfWrap._m_header.
Local Abbreviation X_objs := HelperExports.ExportWrapOfWrap._m_objs.
Local Abbreviation X_tctor := HelperExports.ExportWrapOfWrap._lean_to_ctor.
Local Abbreviation X_cptr := HelperExports.ExportWrapOfWrap._lean_ctor_obj_cptr.
Local Abbreviation X_get := HelperExports.ExportWrapOfWrap._lean_ctor_get.
Local Abbreviation X_unbox := HelperExports.ExportWrapOfWrap._lean_unbox.

Definition wrapof_h3 : list (ident * string * Bridge.Internalize.contract) :=
  firstn 3 Bridge.SemKWrapOf.wrapof_h.

Definition wrapof_q3 : Clight.program :=
  Bridge.CallsAdmitted.ext_prog
    (Bridge.SemK.ext_table HelperExports.ExportWrapOfWrap.prog wrapof_h3)
    HelperExports.ExportWrapOfWrap.prog.

Definition wrapof_all3 : Clight.program := export_all Bridge.NamesWrapOfWrap.names wrapof_q3.

Definition wrapof_swap3 (cq : Clight.program) : Clight.program :=
  Frontend.TransportCheck.main_swap (Frontend.TransportCheck.with_types cq wrapof_all3) wrapof_all3.

(** [TransportCheck.main_swap (with_types cq e) e] has the composite table of [e] (by its
    definition, so that no conversion computes the table of the export).  Every program pair. *)
Lemma swap_comp_env (cq e : Clight.program) :
  Ctypes.prog_comp_env (Frontend.TransportCheck.main_swap (Frontend.TransportCheck.with_types cq e) e) =
  Ctypes.prog_comp_env e.
Proof. reflexivity. Qed.

(** c5.sh's transparent constants and [lazy] (CallChainTable.v calls it as well). *)
Ltac table_lazy :=
  with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr
    Integers.Ptrofs.repr Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq
    Ctypes.type_eq Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq
    calling_convention_eq signature_eq chunk_eq external_function_eq] lazy;
  reflexivity.

(** THE CHAIN PASSES AT [wrapof_all3] (computed, as [wrapof_chain_adm]).  One
    program. *)
Lemma wrapof_chain_adm3 cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Frontend.TransportCheck.chain_adm_b wrapof_A Frontend.FrontendCompare.globdef_b cq wrapof_all3 = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) with
    | Errors.OK cq' => Frontend.TransportCheck.chain_adm_b wrapof_A Frontend.FrontendCompare.globdef_b cq' wrapof_all3
    | Errors.Error _ => false end = true) by table_lazy.
  rewrite P in H. exact H.
Qed.

(** THE MAIN CHECK PASSES (computed): [FieldMain.field_call_adm_b] from [wrapof_swap3 cq] (the
    translation's field main) to [wrapof_all3] (the export's [main]) at the object tag, the
    helpers [lean_ctor_get] and [lean_unbox] of the renamed export.  One program. *)
Lemma wrapof_main3_check cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
    (wr3 X_unbox) (wrapof_swap3 cq) wrapof_all3 = true.
Proof.
  intros P.
  assert (H : match Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) with
    | Errors.OK cq' => Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj)
        (wr3 X_get) (wr3 X_unbox) (wrapof_swap3 cq') wrapof_all3
    | Errors.Error _ => false end = true) by table_lazy.
  rewrite P in H. exact H.
Qed.

(** THE FOUR HELPERS AT [wrapof_all3] (computed): at the symbols of [lean_ctor_get], [lean_unbox],
    [lean_ctor_obj_cptr] and [lean_to_ctor] the functions of [wrapof_all3] are lean.h's bodies
    before SimplLocals ([FieldMain.ctor_get1_fn], [FieldMain.unbox1_fn],
    [HelperSetters1.obj_cptr1_fn], [HelperSetters1.to_ctor1_fn]), its composites are lean.h's, and
    the identifiers are distinct as [FieldMain.ctor_get1_runs] and
    [HelperSetters1.obj_cptr1_runs] ask.  One program. *)
Lemma wrapof_helpers3_ok :
  Bridge.HelperSetters1.is_fn wrapof_all3 (wr3 X_get)
    (Bridge.FieldMain.ctor_get1_fn (wr3 X_o) (wr3 X_i) (wr3 X_t1) (wr3 X_obj) (wr3 X_cptr)) &&
  Bridge.HelperSetters1.is_fn wrapof_all3 (wr3 X_unbox) (Bridge.FieldMain.unbox1_fn (wr3 X_o) (wr3 X_obj)) &&
  Bridge.HelperSetters1.is_fn wrapof_all3 (wr3 X_cptr)
    (Bridge.HelperSetters1.obj_cptr1_fn (wr3 X_o) (wr3 X_t1) (wr3 X_obj) (wr3 X_cobj) (wr3 X_objs) (wr3 X_tctor)) &&
  Bridge.HelperSetters1.is_fn wrapof_all3 (wr3 X_tctor)
    (Bridge.HelperSetters1.to_ctor1_fn (wr3 X_o) (wr3 X_obj) (wr3 X_cobj)) &&
  Bridge.HelperSetters.ctor_layout_ok wrapof_all3 (wr3 X_obj) (wr3 X_cobj) (wr3 X_hdr) (wr3 X_objs) &&
  Bridge.HelperSetters.neb (wr3 X_o) (wr3 X_i) && Bridge.HelperSetters.neb (wr3 X_cptr) (wr3 X_o) &&
  Bridge.HelperSetters.neb (wr3 X_cptr) (wr3 X_i) && Bridge.HelperSetters.neb (wr3 X_tctor) (wr3 X_o) &&
  Bridge.HelperSetters.neb (wr3 X_objs) (wr3 X_hdr) = true.
Proof. vm_compute. reflexivity. Qed.

(** [lean_ctor_get] of [wrapof_all3] runs as [FieldMain.get_runs1] (at its symbol, with its
    type): [FieldMain.ctor_get1_runs] with [HelperSetters1.obj_cptr1_runs] and
    [HelperSetters1.to_ctor1_runs] at [wrapof_helpers3_ok].  One program. *)
Lemma wrapof_get3 : Bridge.FieldMain.get_callee1 (Clight.globalenv wrapof_all3) (wr3 X_get) (wr3 X_obj).
Proof.
  pose proof wrapof_helpers3_ok as H.
  apply andb_prop in H as [H N5]. apply andb_prop in H as [H N4]. apply andb_prop in H as [H N3].
  apply andb_prop in H as [H N2]. apply andb_prop in H as [H N1]. apply andb_prop in H as [H L].
  apply andb_prop in H as [H TC]. apply andb_prop in H as [H CP]. apply andb_prop in H as [G _].
  destruct (Bridge.HelperSetters1.is_fn_ok _ _ _ G) as (b & FS & FF).
  exists b, (Bridge.FieldMain.ctor_get1_fn (wr3 X_o) (wr3 X_i) (wr3 X_t1) (wr3 X_obj) (wr3 X_cptr)).
  split; [exact FS |]. split; [exact FF |]. split; [reflexivity |].
  apply Bridge.FieldMain.ctor_get1_runs;
    [exact (Bridge.HelperSetters.neb_ok _ _ N1) | exact (Bridge.HelperSetters.neb_ok _ _ N2)
    | exact (Bridge.HelperSetters.neb_ok _ _ N3) |].
  apply (Bridge.HelperSetters1.at_callee1 _ _ _ _ (Bridge.HelperSetters1.is_fn_ok _ _ _ CP)).
  apply Bridge.HelperSetters1.obj_cptr1_runs with (hdr := wr3 X_hdr);
    [exact (Bridge.HelperSetters.neb_ok _ _ N4) | exact (Bridge.HelperSetters.neb_ok _ _ N5)
    | exact (Bridge.HelperSetters.ctor_layout_ok_sound _ _ _ _ _ L) |].
  apply (Bridge.HelperSetters1.at_callee1 _ _ _ _ (Bridge.HelperSetters1.is_fn_ok _ _ _ TC)).
  apply Bridge.HelperSetters1.to_ctor1_runs.
Qed.

(** [lean_unbox] of [wrapof_all3] runs as [FieldMain.unbox1] (at its symbol, with its type):
    [FieldMain.unbox1_runs] at [wrapof_helpers3_ok].  One program. *)
Lemma wrapof_unbox3 : Bridge.HelperSetters1.callee1 (Clight.globalenv wrapof_all3) (wr3 X_unbox)
  (Ctypes.Tfunction (Bridge.HelperBodies.tobj (wr3 X_obj) :: nil) (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr)
     cc_default) Bridge.FieldMain.unbox1.
Proof.
  pose proof wrapof_helpers3_ok as H.
  do 8 (apply andb_prop in H as [H _]). apply andb_prop in H as [_ U].
  exact (Bridge.HelperSetters1.at_callee1 _ _ _ _ (Bridge.HelperSetters1.is_fn_ok _ _ _ U)
    (Bridge.FieldMain.unbox1_runs _ _ _)).
Qed.

(** * A main that calls an admitted external, and WrapOf's export main *)

(** A TRANSPORTCHECK TEST: [big_main_p]'s [main] is the translation's entry form
    ([MainCall.entry_fn]: [tmp = g(5); return tmp]) and [big_main_q]'s is C0's form
    ([MainCall.c0_fn]: [tmp = g((unsigned long) 5); return (int)tmp; return 0]), where [g] (ident
    2) is the external [lean_big_usize_to_nat] ([big_nat_ef]).  [MainCheck.main_call_adm_b] passes
    at [big_A], the table that admits it, and fails at the empty table ([adm_ext_b nil] of the part
    that [g] reaches).  Two programs. *)
Definition big_main_ext : Clight.fundef :=
  Ctypes.External big_nat_ef (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr :: nil)
    (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) cc_default.

Definition big_main_arg : Clight.expr := Econst_long (Int64.repr 5) (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr).

Definition big_main_prog (f : Clight.function) : Clight.program := {|
  Ctypes.prog_defs := (2%positive, Gfun big_main_ext) :: (1%positive, Gfun (Ctypes.Internal f)) :: nil;
  Ctypes.prog_public := 1%positive :: nil;
  Ctypes.prog_main := 1%positive;
  Ctypes.prog_types := nil;
  Ctypes.prog_comp_env := Maps.PTree.empty _;
  Ctypes.prog_comp_env_eq := eq_refl |}.

Definition big_main_p : Clight.program :=
  big_main_prog (Frontend.TransportCheck.MainCall.entry_fn 3%positive 2%positive
    (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr :: nil) (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) cc_default
    (big_main_arg :: nil)).

Definition big_main_q : Clight.program :=
  big_main_prog (Frontend.TransportCheck.MainCall.c0_fn 3%positive 2%positive
    (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr :: nil) (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) cc_default
    (Ecast big_main_arg (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr) :: nil) Int.zero).

Lemma big_main_check :
  Frontend.TransportCheck.MainCheck.main_call_adm_b big_A Frontend.FrontendCompare.globdef_b big_main_p big_main_q = true /\
  Frontend.TransportCheck.MainCheck.main_call_adm_b nil Frontend.FrontendCompare.globdef_b big_main_p big_main_q = false.
Proof. split; vm_compute; reflexivity. Qed.

(** The same pair through [FieldMain.main_any_adm_b] (its C0 branch), at [big_A]; the field
    branch is [false] there, so [main_any_adm_b_terminates]'s helper premise holds vacuously.
    Two programs. *)
Lemma big_main_any :
  Bridge.FieldMain.main_any_adm_b big_A Frontend.FrontendCompare.globdef_b 1%positive 1%positive 1%positive
    big_main_p big_main_q = true /\
  Bridge.FieldMain.field_call_adm_b big_A Frontend.FrontendCompare.globdef_b 1%positive 1%positive 1%positive
    big_main_p big_main_q = false.
Proof.
  split; [unfold Bridge.FieldMain.main_any_adm_b, Bridge.FrontendEntry.main_any_b; rewrite (proj1 big_main_check);
    reflexivity |].
  vm_compute. reflexivity.
Qed.

(** WRAPOF'S EXPORT MAIN, REFUSED BY [MainCheck.main_call_adm_b] AT EVERY TABLE (computed: its
    [main] has no C0 parts, [FieldMain.main_call_adm_b_c0_none]), for every [A], [eqd] and [p].
    One program. *)
Lemma wrapof_main_c0 :
  match Frontend.TransportCheck.MainCheck.main_fn wrapof_all3 with
  | Some f => Frontend.TransportCheck.MainCheck.c0_parts f | None => None end = None /\
  Frontend.TransportCheck.MainCheck.main_fn wrapof_all3 <> None.
Proof. split; [vm_compute; reflexivity | vm_compute; discriminate]. Qed.

Lemma wrapof_main_refused (A : list external_function) eqd p :
  Frontend.TransportCheck.MainCheck.main_call_adm_b A eqd p wrapof_all3 = false.
Proof.
  destruct wrapof_main_c0 as [C N]. revert C N.
  destruct (Frontend.TransportCheck.MainCheck.main_fn wrapof_all3) as [fq|] eqn:MQ; intros C N; [| congruence].
  exact (Bridge.FieldMain.main_call_adm_b_c0_none A eqd p wrapof_all3 fq MQ C).
Qed.

(** ... AND ACCEPTED BY [FieldMain.main_any_adm_b] AT [wrapof_A], the table that admits its
    externals ([lean_box_uint32], [lean_alloc_ctor], [lean_ctor_set]), from the translation's
    field main [wrapof_swap3 cq] to [wrapof_all3] at the object tag and the helpers
    [lean_ctor_get], [lean_unbox] (the field branch, [wrapof_main3_check]); the helper premise of
    [FieldMain.main_any_adm_b_terminates] at these two programs is [wrapof_get3] and
    [wrapof_unbox3].  One program. *)
Lemma wrapof_main_any cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.FieldMain.main_any_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
    (wr3 X_unbox) (wrapof_swap3 cq) wrapof_all3 = true /\
  (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
     (wr3 X_unbox) (wrapof_swap3 cq) wrapof_all3 = true ->
   Bridge.FieldMain.get_callee1 (Clight.globalenv wrapof_all3) (wr3 X_get) (wr3 X_obj) /\
   Bridge.HelperSetters1.callee1 (Clight.globalenv wrapof_all3) (wr3 X_unbox)
     (Ctypes.Tfunction (Bridge.HelperBodies.tobj (wr3 X_obj) :: nil) (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr)
        cc_default) Bridge.FieldMain.unbox1).
Proof.
  intros P. split.
  - unfold Bridge.FieldMain.main_any_adm_b, Bridge.FrontendEntry.main_any_b. rewrite (wrapof_main3_check cq P).
    apply Bool.orb_true_r.
  - intros _. exact (conj wrapof_get3 wrapof_unbox3).
Qed.

(** THE SOUNDNESS PREMISE OF [main_compiled_ext] AT WRAPOF'S FIELD MAIN, SATISFIED: the field
    check [FieldMain.field_call_adm_b] at [wrapof_A], the object tag and the helpers
    [lean_ctor_get], [lean_unbox] is sound at the export [wrapof_all3]
    ([FrontendEntry.main_sound_at], by [FieldMain.field_main_sound] from [wrapof_get3] and
    [wrapof_unbox3]), for every list [rows].  At C0's main the premise holds at every program
    ([FrontendEntry.main_sound_at_false]).  One program. *)
Lemma wrapof_main_sound rows :
  Bridge.FrontendEntry.main_sound_at
    (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get) (wr3 X_unbox))
    wrapof_A rows wrapof_all3.
Proof.
  exact (Bridge.FieldMain.field_main_sound wrapof_A rows _ Frontend.Globals.globdef_b_eq (wr3 X_obj) (wr3 X_get)
    (wr3 X_unbox) wrapof_all3 wrapof_get3 wrapof_unbox3).
Qed.

(** ** E11 at WrapOf's field main through the either-main check

    [main_compiled_ext] (E11) at WrapOf's export, at the second main check [fb :=
    FieldMain.field_call_adm_b] at the object tag and the helpers [lean_ctor_get] and
    [lean_unbox] of the renamed export: the entry chain's either-main check holds there
    ([wrapof_main_chain], from [wrapof_chain_adm3] and [wrapof_main3_check] by
    [main_chain_adm_b_second]) and is sound there ([wrapof_main_sound]).  WrapOfExport.v's
    [wrapof_export_compiled] is [wrapof_main_compiled]. *)

(** [FrontendEntry.main_chain_adm_b] FROM THE CHAIN AND THE SECOND CHECK: at every second check
    [fb], table [A], input [i], identifier [x], C0 [main], program [Eall] and translation [cq]
    of [i] and [main], [TransportCheck.chain_adm_b] at [A] from [cq] to [Eall] and [fb] from
    the chain's last program ([TransportCheck.main_swap (with_types cq Eall) Eall]) to [Eall]
    give [main_chain_adm_b fb A i x main Eall] (its either-main check by the second branch).
    Every check and program. *)
Lemma main_chain_adm_b_second (fb : Clight.program -> Clight.program -> bool) (A : list external_function)
    i x main (Eall cq : Clight.program) :
  Bridge.FrontendEntry.main_program i x main = Errors.OK cq ->
  Frontend.TransportCheck.chain_adm_b A Frontend.FrontendCompare.globdef_b cq Eall = true ->
  fb (Frontend.TransportCheck.main_swap (Frontend.TransportCheck.with_types cq Eall) Eall) Eall = true ->
  Bridge.FrontendEntry.main_chain_adm_b fb A i x main Eall = true.
Proof.
  intros P C F. unfold Bridge.FrontendEntry.main_chain_adm_b. rewrite P.
  first
    [ apply andb_true_intro; split;
        [exact C | unfold Bridge.FrontendEntry.main_any_b; rewrite F; apply Bool.orb_true_r]
    | cbv beta iota; rewrite C; unfold Bridge.FrontendEntry.main_any_b; rewrite F, Bool.orb_true_r;
      reflexivity ].
Qed.

(** THE ENTRY CHAIN WITH THE EITHER-MAIN CHECK PASSES AT WRAPOF'S FIELD MAIN:
    [FrontendEntry.main_chain_adm_b] at the second check [FieldMain.field_call_adm_b] (the
    object tag, the helpers [lean_ctor_get] and [lean_unbox] of the renamed export), the table
    [wrapof_A], WrapOf's input, the entry identifier, the field main at the word 7 and the
    export [wrapof_all3], at every translation [cq] of the input: the chain by
    [wrapof_chain_adm3], the either-main check by its field branch ([wrapof_main3_check]), by
    [main_chain_adm_b_second].  One program. *)
Lemma wrapof_main_chain cq : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq ->
  Bridge.FrontendEntry.main_chain_adm_b
    (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
       (wr3 X_unbox))
    wrapof_A LW_input LW_id (LW_main LW_x7) wrapof_all3 = true.
Proof.
  intros P.
  exact (main_chain_adm_b_second
    (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
       (wr3 X_unbox))
    wrapof_A LW_input LW_id (LW_main LW_x7) wrapof_all3 cq P (wrapof_chain_adm3 cq P) (wrapof_main3_check cq P)).
Qed.

(* [wrapof_q3] renamed by the export's name table without its composite tags
   ([Globals.rename_prog], c4.sh's [E_rn]). *)
Local Abbreviation ern3 := (export_rn Bridge.NamesWrapOfWrap.names wrapof_q3).

(** E11'S WRAPOF INSTANCE AT A BACKEND SIMULATION:
    [wrapof_main_compiled]'s statement with its premise (7), CompCert's compilation equation of
    ccomp's export of WrapOfWrap.c, replaced by a forward simulation of [Clight.semantics2 Ex2]
    by [Asm.semantics tp] at every SimplLocals output [Ex2] of the export; the six other premises
    and the conclusion as they are.  It is [main_linked_fsim] (runtime
    inclusion) at [T := Transport.helper_rows], [t := ExportStage.wrapof_t3] and
    ExportStage.v's [wrapof_t3_table] (the three linked bodies of the export meet the three
    rows).  Its corollaries: [wrapof_main_compiled] (CompCert's compiler,
    [ClightBackendSemantics.back_correct]) and WrapOfBridge.v's [wrapof_main_compiled_at]
    (Make(P)'s compiler for every [P : CompCertP7.Params7], BackAt.v's [back_correct_at]). *)
Theorem wrapof_main_fsim inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build (export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef wrapof_A) ->
  (forall Ex2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK Ex2 ->
   forward_simulation (Clight.semantics2 Ex2) (Asm.semantics tp)) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX BK. pose proof FB as [F].
  destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [Ex2|msg] eqn:T;
    [| vm_compute in T; discriminate T].
  assert (CT : Frontend.Tags.check_tags (export_pairs Bridge.NamesWrapOfWrap.names) wrapof_all3 ern3 = true)
    by (vm_compute; reflexivity).
  assert (CR : Frontend.Globals.check_rn (export_pairs Bridge.NamesWrapOfWrap.names) ern3
    (Bridge.CallsAdmitted.ext_prog Bridge.ExportStage.wrapof_t3 HelperExports.ExportWrapOfWrap.prog) = true).
  { assert (Q : wrapof_q3 =
      Bridge.CallsAdmitted.ext_prog Bridge.ExportStage.wrapof_t3 HelperExports.ExportWrapOfWrap.prog).
    { unfold wrapof_q3, wrapof_h3. rewrite Bridge.ExportStage.wrapof_t3_eq; reflexivity. }
    rewrite <- Q. vm_compute. reflexivity. }
  assert (SA : Frontend.Inject.side_b ern3 ern3 && Frontend.TransportCheck.adm_ext_b wrapof_A ern3 = true)
    by (vm_compute; reflexivity).
  assert (K : Bridge.FrontendEntry.main_chain_adm_b
    (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
       (wr3 X_unbox))
    wrapof_A LW_input LW_id (LW_main LW_x7) wrapof_all3 = true).
  { destruct (Bridge.ContractEntry.wrapof_field_behaves LW_x7 inits init_run mark_run io_error Rc Mi Rh FB)
      as (cq & P & _).
    assert (P' : Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq) by exact P.
    exact (wrapof_main_chain cq P'). }
  assert (MT : Bridge.FrontendEntry.runtime_meets wrapof_A (fun cq =>
    Bridge.ContractEntry.contract_runtime
      (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
      (Clight.globalenv cq))).
  { apply table_runtime_meets. intros ef _. destruct ef;
      cbn [Bridge.ContractEntry.table_allows]; try exact I.
    exact (Bridge.HelperAlloc.record_table_allows _ _ _ _ _ Rc Mi Rh _ _). }
  assert (RR : forall cq', Bridge.FrontendEntry.main_program LW_input LW_id (LW_main LW_x7) = Errors.OK cq' ->
    Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt LW_input LW_id (LW_main LW_x7) LW_x7
      (Bridge.ContractEntry.contract_runtime
        (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
        (Clight.globalenv cq')))).
  { intros cq' Q. unfold Bridge.FrontendEntry.main_program in Q.
    destruct (Bridge.ContractEntry.contract_box_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq')) as [Bx].
    destruct (Bridge.ContractEntry.contract_alloc_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq')) as [Al].
    destruct (Bridge.ContractEntry.contract_set_rule inits init_run mark_run io_error external_functions_sem
      (Clight.globalenv cq')
      (Bridge.ContractEntry.program_of_lean_not_volatile _ _ Q
         ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity))) as [St].
    exact (Bridge.EvalExpr.box _ (F _ Bx Al St LW_x7)). }
  pose proof (main_linked_fsim
    (Bridge.FieldMain.field_call_adm_b wrapof_A Frontend.FrontendCompare.globdef_b (wr3 X_obj) (wr3 X_get)
       (wr3 X_unbox))
    LW_input LW_id (LW_main LW_x7) LW_x7 wrapof_all3 ern3
    HelperExports.ExportWrapOfWrap.prog Ex2 (export_pairs Bridge.NamesWrapOfWrap.names)
    (export_pairs Bridge.NamesWrapOfWrap.names) Bridge.ExportStage.wrapof_t3 tp
    wrapof_A _ Frontend.Transport.helper_rows
    MT RR (wrapof_check_adm LW_x7) K CT CR SA ROWS wrapof_A_rows (wrapof_main_sound Frontend.Transport.helper_rows)
    EX (Bridge.SemK.ext_table_only _ _) T (Bridge.ExportStage.wrapof_t3_table Ex2 init_run mark_run io_error T Rh)
    (BK Ex2 ltac:(first [exact T | reflexivity]))) as B.
  rewrite Bridge.Expr.uint32_of_to in B. exact B.
Qed.

(** E11'S WRAPOF INSTANCE, WRAPOF'S FIELD MAIN TO THE ASSEMBLY OF CCOMP'S EXPORT OF
    WRAPOFWRAP.C THROUGH THE EITHER-MAIN CHECK: at every list of initializers, helper relations
    and assembly [tp] of a compilation of ccomp's export of WrapOfWrap.c, under the three
    contract records at CompCert's semantics, the imported Lean statement
    [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported), [Transport.row_ok] at
    [Transport.helper_rows] and [Globals.ext_rename_at] at [wrapof_A] for the renaming of the
    export's pairs (both satisfiable at one semantics with [extcall_properties]:
    [helper_rows_satisfiable] at [wrapof_A_rows], WrapOfExport.v's
    [wrapof_rename_satisfiable]), [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour.  [main_compiled_ext] at [fb := FieldMain.field_call_adm_b wrapof_A globdef_b]
    at the object tag and the helpers [lean_ctor_get] and [lean_unbox],
    [i := BridgeWrapOf.wrapOfInput], [main := BridgeWrapOf.wrapOfFieldMain 7], [w := 7],
    [Eall := wrapof_all3], [Ern] the renaming of [wrapof_q3] by the export's names,
    [Ex := ExportWrapOfWrap.prog], [t := ExportStage.wrapof_t3], [A := wrapof_A], the contract
    runtime of HelperAlloc.v's record table and [rows := helper_rows], with
    [wrapof_check_adm], [wrapof_main_chain], the renaming checks (computed),
    [wrapof_main_sound], [SemK.ext_table_only] and the runtime's linked bodies
    ([main_linked_fsim] at ExportStage.v's [wrapof_t3_table]).  The proof is [wrapof_main_fsim] at CompCert's backend,
    [ClightBackendSemantics.back_correct].  The same statement as WrapOfExport.v's
    [wrapof_export_compiled].  One program, every compilation of it. *)
Theorem wrapof_main_compiled inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build (export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef wrapof_A) ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX C.
  exact (wrapof_main_fsim inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    (fun Ex2 T => Bridge.ClightBackendSemantics.back_correct _ Ex2 tp T C)).
Qed.

(** ** The rows of [Transport.helper_rows] from the runtime contract, at non-volatile blocks and at the contract's own arguments only

    At non-volatile blocks (the lower-bound half at [lean_ctor_set]) and at the contract's own
    arguments (the upper-bound half at all three rows) only: what [LeanRuntimeContracts] gives
    of [Transport.row_ok] at the three rows of [Transport.helper_rows], over every semantics
    [sem] (in [Satisfiable.allows_at]'s and [Satisfiable.meets_at]'s form; at
    [external_functions_sem] these are [row_ok]'s two halves, [Satisfiable.allows_at_use] and
    [Satisfiable.meets_at_use]).  The contract's fields are introduction rules (one outcome of
    [sem] at the contract's arguments), so they give the lower-bound half where the contract's
    premises are the row kind's ([contract_rows_allow]) and, with CompCert's [ec_determ] (one
    outcome per arguments and memory), the upper-bound half at the contract's own arguments
    ([contract_rows_meet_at]).  So the contract does not give [row_ok] at [helper_rows]:
    [row_ok p q] asks the lower bound at every block of [globalenv q], a volatile one included
    (where [contract_ctor_set] gives nothing), and the upper bound at every argument list and
    memory of [globalenv p] (where the contract bounds nothing outside its own arguments).
    The rows stay a premise (E21), met at one semantics by [helper_rows_satisfiable]. *)

(** AT NON-VOLATILE BLOCKS AT [lean_ctor_set]: THE LOWER-BOUND HALF OF THE ROWS FROM THE
    CONTRACT.  At every semantics [sem] that meets [LeanRuntimeContracts] and every environment
    [ge], every outcome of the kind of the row of [lean_box_uint32] ([readonly_sem
    box_uint32_result], by [contract_box_uint32]) and of the row of [lean_alloc_ctor]
    ([alloc_init_sem ctor_spec], by [contract_alloc_ctor]) is an outcome of [sem] there; at the
    row of [lean_ctor_set] ([Transport.ctor_store_sem]), only the outcomes at a block that is
    not volatile in [ge] ([contract_ctor_set]'s premise; [ctor_store_sem] has none).  As
    LeanRuntimeContracts.v's [box_uint_answer_sound], [alloc_ctor_answer_sound] and
    [ctor_set_answer_sound] at the oracle's answers.  Every semantics and environment. *)
Theorem contract_rows_allow sem (ge : Clight.genv) : LeanRuntimeContracts sem ->
  Bridge.Satisfiable.allows_at sem
    (Bridge.LeanRuntimeContracts.readonly_sem Bridge.LeanRuntimeContracts.box_uint32_result ge)
    (EF_external "lean_box_uint32"%string Bridge.LeanRuntimeContracts.sig_box_uint32) ge /\
  Bridge.Satisfiable.allows_at sem
    (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeContracts.ctor_spec ge)
    (EF_external "lean_alloc_ctor"%string Bridge.LeanRuntimeContracts.sig_alloc_ctor) ge /\
  (forall b o i x m t v m',
   Frontend.Transport.ctor_store_sem ge (Vptr b o :: Vint i :: x :: nil) m t v m' ->
   Senv.block_is_volatile ge b = false ->
   Bridge.Satisfiable.ext_sem sem (EF_external "lean_ctor_set"%string Bridge.LeanRuntimeContracts.sig_ctor_set) ge
     (Vptr b o :: Vint i :: x :: nil) m t v m').
Proof.
  intros RC. split; [|split].
  - intros vargs m t v m' K. destruct K as [args m0 v0 FR].
    cbn [Bridge.Satisfiable.ext_sem].
    destruct args as [|[] [|]]; try discriminate FR.
    injection FR as <-. exact (Bridge.LeanRuntimeContracts.contract_box_uint32 _ RC ge _ m0).
  - intros vargs m t v m' K. destruct K as [args sz l m0 m1 b m2 SP AL ST].
    cbn [Bridge.Satisfiable.ext_sem].
    exact (Bridge.LeanRuntimeContracts.contract_alloc_ctor _ RC ge _ _ _ _ _ _ _ SP AL ST).
  - intros b o i x m t v m' K NV. cbv beta delta [Frontend.Transport.ctor_store_sem] in K.
    destruct K as (b' & o' & i' & x' & E & ST & -> & ->).
    inversion E; subst.
    cbn [Bridge.Satisfiable.ext_sem].
    exact (Bridge.LeanRuntimeContracts.contract_ctor_set _ RC ge _ _ _ _ _ _ NV ST).
Qed.

(** AT THE CONTRACT'S OWN ARGUMENTS ONLY: THE UPPER-BOUND HALF OF THE ROWS FROM THE CONTRACT.
    At every semantics [sem] that meets [LeanRuntimeContracts] with CompCert's
    [extcall_properties] at every name and signature, and every environment [ge], every outcome
    of [sem] at [lean_box_uint32] at one [Vint] argument, at [lean_alloc_ctor] at arguments
    and a memory where [contract_alloc_ctor]'s allocation and stores succeed, and at
    [lean_ctor_set] at a block that is not volatile in [ge] and a store that succeeds, is the
    row kind's ([ec_determ]: the contract's outcome is the only one).  At other arguments the
    contract bounds nothing.  Every semantics and environment. *)
Theorem contract_rows_meet_at sem (ge : Clight.genv) : LeanRuntimeContracts sem ->
  (forall name sg, extcall_properties (sem name sg) sg) ->
  (forall n m t v m',
   sem "lean_box_uint32"%string Bridge.LeanRuntimeContracts.sig_box_uint32 ge (Vint n :: nil) m t v m' ->
   Bridge.LeanRuntimeContracts.readonly_sem Bridge.LeanRuntimeContracts.box_uint32_result ge
     (Vint n :: nil) m t v m') /\
  (forall args sz l m m1 b m2 t v m',
   Bridge.LeanRuntimeContracts.ctor_spec args = Some (sz, l) ->
   Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) ->
   Bridge.LeanRuntimeContracts.store_list m1 b (Bridge.LeanRuntimeContracts.object_stores sz l) = Some m2 ->
   sem "lean_alloc_ctor"%string Bridge.LeanRuntimeContracts.sig_alloc_ctor ge args m t v m' ->
   Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeContracts.ctor_spec ge args m t v m') /\
  (forall b o i x m m0 t v m', Senv.block_is_volatile ge b = false ->
   Mem.storev Mptr m (Vptr b (Ptrofs.add o (Bridge.LeanRuntimeContracts.field_offset i))) x = Some m0 ->
   sem "lean_ctor_set"%string Bridge.LeanRuntimeContracts.sig_ctor_set ge (Vptr b o :: Vint i :: x :: nil) m t v m' ->
   Frontend.Transport.ctor_store_sem ge (Vptr b o :: Vint i :: x :: nil) m t v m').
Proof.
  intros RC P. split; [|split].
  - intros n m t v m' S.
    pose proof (Bridge.LeanRuntimeContracts.contract_box_uint32 _ RC ge n m) as S0.
    destruct (ec_determ (P _ _) _ _ _ _ _ _ _ _ _ S0 S) as [M E].
    inversion M; subst. destruct (E eq_refl) as [<- <-]. constructor. reflexivity.
  - intros args sz l m m1 b m2 t v m' SP AL ST S.
    pose proof (Bridge.LeanRuntimeContracts.contract_alloc_ctor _ RC ge args sz l m m1 b m2 SP AL ST) as S0.
    destruct (ec_determ (P _ _) _ _ _ _ _ _ _ _ _ S0 S) as [M E].
    inversion M; subst. destruct (E eq_refl) as [<- <-]. econstructor; eassumption.
  - intros b o i x m m0 t v m' NV ST S.
    pose proof (Bridge.LeanRuntimeContracts.contract_ctor_set _ RC ge b o i x m m0 NV ST) as S0.
    destruct (ec_determ (P _ _) _ _ _ _ _ _ _ _ _ S0 S) as [M E].
    inversion M; subst. destruct (E eq_refl) as [<- <-].
    cbv beta delta [Frontend.Transport.ctor_store_sem]. exists b, o, i, x.
    split; [reflexivity|]. split; [exact ST|]. split; reflexivity.
Qed.

(** ** One table of rows: its premise satisfiable, runtime inclusion at it

    [FrontendEntry.table_ok T] stated over a semantics [ES] is [Satisfiable.table_ok_at ES T]; at
    [external_functions_sem] it gives [table_ok T] ([Satisfiable.table_ok_at_use]; both are in Satisfiable.v, the one copy that this file
    and FrontendApproved.v use), and [table_ok_satisfiable] meets it at the nonempty
    [Transport.helper_rows] at [es_store inits] ([es_store_rows]).
    [entry_linked_table]: the front end at one table down to the assembly of the linked
    program, whose runtime functions of a helper table [t] have their own Clight bodies
    (ExportStage.v's [table_bodies]: the linked bodies meet the table's rows) in place of the
    externals the checks see; [wrapof_linked_route]: its route at ccomp's export of
    WrapOfWrap.c, where ExportStage.v's [wrapof_t3_table] proves [table_bodies] at the three
    bodies of [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set]. *)

(** THE TABLE PREMISE IS SATISFIABLE (the non-vacuity of [FrontendEntry.table_ok], the premise of
    [FrontendEntry.entry_table_compiled] and [entry_linked_table]): at every list [inits], one
    semantics with CompCert's [extcall_properties] at every name and signature
    ([es_store inits]) meets [Satisfiable.table_ok_at] at the nonempty table [Transport.helper_rows]
    ([es_store_rows]: its three rows at every pair of programs and the renaming of its three
    externals at every renaming). *)
Theorem table_ok_satisfiable : forall inits : list string, exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  Frontend.Transport.helper_rows <> nil /\ Bridge.Satisfiable.table_ok_at ES Frontend.Transport.helper_rows.
Proof.
  intros inits. destruct (es_store_rows inits) as (P & R & N).
  exists (es_store inits). split; [exact P|]. split; [|split; [exact R | exact N]].
  unfold Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows. cbn [app]. discriminate.
Qed.

Module Twin.
  Local Abbreviation table_ok_at := Bridge.Satisfiable.table_ok_at.
  Theorem table_ok_satisfiable : forall inits : list string, exists ES : string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (ES name sg) sg) /\
    Frontend.Transport.helper_rows <> nil /\ table_ok_at ES Frontend.Transport.helper_rows.
  Proof. exact Bridge.FrontendTable.table_ok_satisfiable. Qed.
End Twin.

(** THE FRONT END DOWN TO THE ASSEMBLY OF THE LINKED PROGRAM AT ONE TABLE (runtime inclusion): an
    entry [e] whose checks pass at the table of rows [T] ([FrontendEntry.entry_table_b]), where
    [check_rn] is at [ext_prog t P] (the linked program [P] with the runtime functions of the
    helper table [t] replaced by externals), under [FrontendEntry.table_ok T] and with the
    runtime's own Clight bodies in SimplLocals' output [P2] of [P] meeting [T]'s rows
    ([ExportStage.table_bodies]): the assembly [tp] of every compilation of the linked program
    [P] behaves as [Terminates E0 (entry_word e)] and has no other behavior.
    It is [main_linked_fsim] at [fb := fun _ _ => false]
    ([FrontendEntry.main_sound_at_false]), [A := map fst T] and CompCert's backend from
    SimplLocals' output ([ClightBackendSemantics.back_correct]).  Every entry, programs [Eall], [Ern], [P], [P2], assembly
    [tp], runtime family [rt] that meets [map fst T], table of rows [T] and helper table [t]. *)
Theorem entry_linked_table e (Eall Ern P P2 : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (rt : Clight.program -> Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface)
  (T : list (external_function * extcall_sem)) (t : list (ident * Clight.fundef)) :
  Bridge.FrontendEntry.runtime_meets (map fst T) rt ->
  (forall cq, Bridge.FrontendEntry.entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e (rt cq))) ->
  Bridge.FrontendEntry.table_ok T -> Bridge.FrontendEntry.entry_table_b T e Eall Ern = true ->
  Frontend.Tags.check_tags mt Eall Ern = true ->
  Frontend.Globals.check_rn m Ern (Bridge.CallsAdmitted.ext_prog t P) = true ->
  Bridge.CallsAdmitted.ext_only t -> SimplLocals.transf_program P = Errors.OK P2 ->
  Bridge.ExportStage.table_bodies T t P2 ->
  Compiler.transf_clight_program P = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)).
Proof.
  intros MT R [ROWS RN] H Tg Rn X S B C. unfold Bridge.FrontendEntry.entry_table_b in H.
  apply andb_prop in H as [H SA]. apply andb_prop in H as [EC K].
  exact (main_linked_fsim (fun _ _ => false) (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e) (Bridge.ShortPath.entry_function e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e) Eall Ern P P2 mt m t tp (map fst T) rt T MT R EC K Tg Rn SA
    ROWS (incl_refl _) (Bridge.FrontendEntry.main_sound_at_false _ _ _) (RN _) X S B
    (Bridge.ClightBackendSemantics.back_correct P P2 tp S C)).
Qed.

(** RUNTIME INCLUSION AT WRAPOF'S EXPORT (the route of [entry_linked_table] at one program): under
    the helper record and the rows of [Transport.helper_rows], the assembly [tp] of every
    compilation of ccomp's export of WrapOfWrap.c simulates the export with [lean_box_uint32],
    [lean_alloc_ctor] and [lean_ctor_set] external ([ExportStage.wrapof_t3]):
    [ExportStage.table_route] at [ExportStage.wrapof_t3_table] (the three linked bodies meet
    the three rows) and [SemK.ext_table_only].  One program. *)
Corollary wrapof_linked_route Ex2 init_run mark_run io_error tp :
  SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK Ex2 ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  forward_simulation
    (Clight.semantics1 (Bridge.CallsAdmitted.ext_prog Bridge.ExportStage.wrapof_t3 HelperExports.ExportWrapOfWrap.prog))
    (Asm.semantics tp).
Proof.
  intros S Rh ROWS C.
  exact (Bridge.ExportStage.table_route _ _ _ Ex2 tp ROWS (Bridge.SemK.ext_table_only _ _) S
    (Bridge.ExportStage.wrapof_t3_table Ex2 init_run mark_run io_error S Rh) C).
Qed.

(** Regression (the 14 certify rows call no external): at the empty table,
    [FrontendEntry.entry_table_compiled] takes [FrontendEntry.entry_compiled]'s premises. *)
Example entry_table_nil_rows e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  Bridge.FrontendEntry.entry_check_b e = true -> Bridge.FrontendEntry.entry_chain_b e Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true -> Frontend.Globals.check_rn m Ern E = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.noext_b Ern = true ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates Events.E0 (Bridge.FrontendEntry.entry_word e)).
Proof.
  intros B EC K Tg Rn SN C.
  apply (Bridge.FrontendEntry.entry_table_compiled e Eall Ern E mt m tp nil B Bridge.FrontendEntry.table_ok_nil);
    [| exact Tg | exact Rn | exact C].
  rewrite Bridge.FrontendEntry.entry_table_b_nil, EC, K, SN. reflexivity.
Qed.

Print Assumptions entry_compiled_table.
Print Assumptions table_premises_satisfiable.
Print Assumptions helper_rows_satisfiable.
Print Assumptions es_store_runtime_contracts.
Print Assumptions es_store_initializer_contracts.
Print Assumptions es_store_helper_contracts.
Print Assumptions main_compiled_ext.
Print Assumptions main_linked_fsim.
Print Assumptions wrapof_main_sound.
Print Assumptions ext_stage_satisfiable.
Print Assumptions big_nat_spec_args.
Print Assumptions big_nat_spec_stores.
Print Assumptions es_big_hit.
Print Assumptions big_nat_satisfiable.
Print Assumptions wrapof_table_terminates.
Print Assumptions wrapof_chain_adm.
Print Assumptions wrapof_rename_checks.
Print Assumptions wrapof_swap_terminates.
Print Assumptions wrapof_ext_stage.
Print Assumptions wrapof_export_behaves.
Print Assumptions wrapof_A_rows.
Print Assumptions wrapof_swap_at.
Print Assumptions swap_comp_env.
Print Assumptions wrapof_chain_adm3.
Print Assumptions wrapof_main3_check.
Print Assumptions wrapof_helpers3_ok.
Print Assumptions wrapof_get3.
Print Assumptions wrapof_unbox3.
Print Assumptions big_main_check.
Print Assumptions big_main_any.
Print Assumptions wrapof_main_c0.
Print Assumptions wrapof_main_refused.
Print Assumptions wrapof_main_any.
Print Assumptions main_chain_adm_b_second.
Print Assumptions wrapof_main_chain.
Print Assumptions wrapof_main_compiled.
Print Assumptions contract_rows_allow.
Print Assumptions contract_rows_meet_at.
Print Assumptions table_ok_satisfiable.
Print Assumptions Twin.table_ok_satisfiable.
Print Assumptions entry_linked_table.
Print Assumptions wrapof_linked_route.
