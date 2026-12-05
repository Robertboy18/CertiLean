(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * WrapOf's field main down to the assembly of ccomp's export of WrapOfWrap.c

  One program: ccomp's export of WrapOfWrap.c, the word 7, the export's name table
  [NamesWrapOfWrap.names]; the table [ExportStage.wrapof_t3], three entries.

  - [wrapof_route_satisfiable]: ONE compatible witness
    for the whole WrapOf route: [FrontendTable.es_store inits] has CompCert's
    [extcall_properties] at every name and signature and meets [wrapof_route_premises inits],
    every premise of the route that names the external semantics, at once: premises (1)-(3),
    (5) (E21's rows at [Transport.helper_rows]) and (6) of [FrontendTable.wrapof_main_compiled]
    and [wrapof_export_compiled], and K38 [HelperCtor.alloc_ctor_externals] (the
    premise of [SemKExport.wrapof_export_behaves_back] and its corollaries);
    [wrapof_route_premises_use]: at [external_functions_sem] the bundle is exactly those
    premises.  Satisfiability (non-vacuity of the joint premise set), not a discharge at
    [external_functions_sem];
  - [wrapof_rename_satisfiable]: the non-vacuity of the five premises of
    [wrapof_export_compiled] that name the external semantics, at one semantics at once: the runtime, initializer
    and helper records, the rows [Transport.row_ok] at [Transport.helper_rows] and
    [Globals.ext_rename_at] at the three externals of [FrontendTable.wrapof_A] at the renaming
    of the export's pairs, with CompCert's [extcall_properties] at every name and signature
    (FrontendTable.v's [es_store inits]: [FrontendTable.es_store_rows] and
    [FrontendTable.es_store_runtime_contracts], [es_store_initializer_contracts],
    [es_store_helper_contracts]), at every list of Lean initializer names;
  - [wrapof_export_compiled]: FrontendTable.v's [wrapof_main_compiled] (E11,
    [FrontendTable.main_compiled_ext] at WrapOf's field main through FrontendEntry.v's
    either-main check at [fb := FieldMain.field_call_adm_b]): every assembly of ccomp's export
    of WrapOfWrap.c behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour, under
    the three contract records, the imported Lean statement [BridgeWrapOf.FieldRunsOfRules] (a
    premise, unimported), the rows and [ext_rename_at] at [wrapof_A];
  - [wrapof_export_fsim]: the same with the
    compilation equation replaced by a forward simulation of [Clight.semantics2] of SimplLocals'
    output of the export by [Asm.semantics tp] (FrontendTable.v's [wrapof_main_fsim]);
    [wrapof_export_compiled] is it at CompCert's backend
    ([ClightBackendSemantics.back_correct]) and WrapOfBridge.v's [wrapof_export_compiled_at] at
    Make(P)'s for every [P : CompCertP7.Params7] (BackAt.v's [back_correct_at]).

  FrontendEntry.v's [main_chain_adm_b fb] accepts the field check's programs through
  its either-main check [main_any_b fb] at [fb := FieldMain.field_call_adm_b],
  [FieldMain.field_main_sound] gives [FrontendEntry.main_sound_at] there, and
  [FrontendTable.main_compiled_ext] at that [fb] is [wrapof_main_compiled], which computes
  the renaming checks at FrontendTable.v's [ern3]. *)

From Stdlib Require Import String List.
From compcert Require Import Integers Values Memory.
From compcert Require Import Coqlib AST Globalenvs Events Smallstep Behaviors Clight.
From compcert Require Errors Integers Clight Asm Compiler Ctypes SimplLocals.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.Satisfiable Bridge.NamesWrapOfWrap.
Require HelperExports.ExportWrapOfWrap.
From Frontend Require Globals Temps Transport.
Require Bridge.FrontendTable Bridge.ClightBackendSemantics Bridge.HelperCtor.

(** * The instance: WrapOf's field main at the word 7 and ccomp's export of WrapOfWrap.c *)

Local Abbreviation wpairs := (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names).

(** THE JOINT PREMISE SET OF THE WRAPOF ROUTE OVER A SEMANTICS [sem]:
    every premise of the WrapOf route that names CompCert's external
    semantics, stated over [sem] in place of [external_functions_sem] (the rows and the renaming
    in compose/Satisfiable.v's form, [Satisfiable.row_at] and [Satisfiable.rename_at]): premises
    (1)-(3), (5) and (6) of [FrontendTable.wrapof_main_compiled] and [wrapof_export_compiled]
    (the runtime record, the initializer record at [inits], the helper record at [init_box0],
    [mark_scalar] and every [io_error], E21's rows [Transport.helper_rows] at every program pair,
    the renaming of the export's pairs at the three externals of [FrontendTable.wrapof_A]) and
    K38 [HelperCtor.alloc_ctor_externals] (the external premise of
    [SemKExport.wrapof_export_behaves_back], [wrapof_export_behaves_narrow], the functor
    [SemKAt.SemKAt]'s [wrapof_export_behaves_narrow_at] at every backend instance and SemKRow.v's
    [wrapof_export_behaves_row]).  The route's other premises do not name the external
    semantics: [Box BridgeWrapOf_FieldRunsOfRules] (Lean, premise (4)), the two agreements and
    the compilation equation (or the backend simulation). *)
Definition wrapof_route_premises (inits : list string) (sem : string -> signature -> extcall_sem) : Prop :=
  LeanRuntimeContracts sem /\ ModuleInitializerContracts inits sem /\
  (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error sem) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at sem p q) Frontend.Transport.helper_rows) /\
  Bridge.Satisfiable.rename_at sem (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) /\
  Bridge.HelperCtor.alloc_ctor_externals sem.

(** THE BUNDLE AT COMPCERT'S SEMANTICS GIVES THE ROUTE'S PREMISES: [wrapof_route_premises] at
    [external_functions_sem] gives the premises as [wrapof_main_compiled] and
    [wrapof_export_compiled] (at [init_run := init_box0], [mark_run := mark_scalar], every
    [io_error]) and [SemKExport.wrapof_export_behaves_back] state them
    ([Satisfiable.row_at_use], [Satisfiable.rename_at_use]); [wrapof_route_premises_of] is the
    converse, so the bundle is exactly these premises.  Two lemmas, not one [<->]: each contract
    record then has one polarity (a conclusion here, a premise there), as
    scripts/check_premises.py reads it. *)
Lemma wrapof_route_premises_use (inits : list string) :
  wrapof_route_premises inits external_functions_sem ->
  LeanRuntimeContracts external_functions_sem /\ ModuleInitializerContracts inits external_functions_sem /\
  (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error external_functions_sem) /\
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) /\
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) /\
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem.
Proof.
  unfold wrapof_route_premises. intros (Rc & Mi & Rh & R & N & K).
  refine (conj Rc (conj Mi (conj Rh (conj _ (conj _ K))))).
  - intros p q. eapply Forall_impl; [|exact (R p q)].
    intros r Hr. exact (proj1 (Bridge.Satisfiable.row_at_use p q r) Hr).
  - exact (proj1 (Bridge.Satisfiable.rename_at_use _ _) N).
Qed.

(** The converse of [wrapof_route_premises_use]: the route's premises at
    [external_functions_sem], as its theorems state them, are [wrapof_route_premises] there. *)
Lemma wrapof_route_premises_of (inits : list string) :
  LeanRuntimeContracts external_functions_sem /\ ModuleInitializerContracts inits external_functions_sem /\
  (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error external_functions_sem) /\
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) /\
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) /\
  Bridge.HelperCtor.alloc_ctor_externals external_functions_sem ->
  wrapof_route_premises inits external_functions_sem.
Proof.
  intros (Rc & Mi & Rh & R & N & K). unfold wrapof_route_premises.
  refine (conj Rc (conj Mi (conj Rh (conj _ (conj _ K))))).
  - intros p q. eapply Forall_impl; [|exact (R p q)].
    intros r Hr. exact (proj2 (Bridge.Satisfiable.row_at_use p q r) Hr).
  - exact (proj2 (Bridge.Satisfiable.rename_at_use _ _) N).
Qed.

(** ONE COMPATIBLE WITNESS FOR THE WHOLE WRAPOF ROUTE:
    at every list [inits] of Lean initializer names (each with the prefix [initialize_]), ONE
    semantics, [FrontendTable.es_store inits], has CompCert's [extcall_properties] at every name
    and signature and meets [wrapof_route_premises inits]: the three contract records, E21's
    rows, the renaming at [wrapof_A] ([FrontendTable.es_store_rows],
    [es_store_runtime_contracts], [es_store_initializer_contracts], [es_store_helper_contracts],
    [wrapof_A_rows]) and K38 at the same semantics ([HelperCtor.alloc_ctor_externals_of] at its
    helper record: at every semantics the helper record gives K38's three fields, so K38 adds
    no condition beyond premise (3)).  At K38's three names the witness is Satisfiable.v's
    [ES inits] = [helper_model inits]: [lean_alloc_small_object_core] at
    [alloc_init_sem alloc_small_object_spec], [lean_inc_heartbeat] at
    [readonly_sem (void_result 0)], [mi_malloc] at [alloc_init_sem alloc_object_spec]; it
    differs from [helper_model inits] at [lean_ctor_set] (its signature) only
    ([Transport.ctor_store_sem]).  This is SATISFIABILITY, the non-vacuity of the joint premise
    set: no premise is discharged at CompCert's fixed [external_functions_sem] (a Parameter whose
    only axiom is [external_functions_properties]), and the premises at
    [external_functions_sem] stay premises. *)
Theorem wrapof_route_satisfiable (inits : list string) :
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ wrapof_route_premises inits ES.
Proof.
  intros I. exists (Bridge.FrontendTable.es_store inits).
  destruct (Bridge.FrontendTable.es_store_rows inits) as (P & R & N).
  split; [exact P|]. unfold wrapof_route_premises.
  split; [exact (Bridge.FrontendTable.es_store_runtime_contracts inits)|].
  split; [exact (Bridge.FrontendTable.es_store_initializer_contracts inits I)|].
  split; [exact (Bridge.FrontendTable.es_store_helper_contracts inits)|].
  split; [exact R|].
  split; [intros se se' SR ef Hin; exact (N _ se se' SR ef (Bridge.FrontendTable.wrapof_A_rows ef Hin))|].
  exact (Bridge.HelperCtor.alloc_ctor_externals_of _ _ _ _
    (Bridge.FrontendTable.es_store_helper_contracts inits (fun _ _ => False))).
Qed.

(** NON-VACUITY OF THE PREMISES OF [wrapof_export_compiled] THAT NAME THE EXTERNAL SEMANTICS, AT
    ONE SEMANTICS (the rows and the renaming in the form of compose/Satisfiable.v, over a
    semantics [ES], used at [external_functions_sem] by [Satisfiable.row_at_use] and
    [Satisfiable.rename_at_use]): at every list [inits] of Lean initializer names (each with
    the prefix [initialize_]), one semantics with CompCert's [extcall_properties] at every name
    and signature meets the runtime record, the initializer record at [inits], the helper
    record at [init_box0], [mark_scalar] and every [io_error], [Satisfiable.row_at] at the three
    rows of [Transport.helper_rows] at every program pair and [Satisfiable.rename_at] at the
    three externals of [FrontendTable.wrapof_A] for the renaming of the export's pairs: the
    witness [FrontendTable.es_store inits] ([es_store_rows], [es_store_runtime_contracts],
    [es_store_initializer_contracts], [es_store_helper_contracts]; the renaming at
    [FrontendTable.wrapof_A_rows]).  The two other premises are not about the external
    semantics: [BridgeWrapOf.FieldRunsOfRules] (Lean) and the compilation [tp] (open).  It is
    the corollary of [wrapof_route_satisfiable] without its K38 conjunct. *)
Theorem wrapof_rename_satisfiable (inits : list string) :
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  LeanRuntimeContracts ES /\ ModuleInitializerContracts inits ES /\
  (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error ES) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) Frontend.Transport.helper_rows) /\
  Bridge.Satisfiable.rename_at ES (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A).
Proof.
  intros I. destruct (wrapof_route_satisfiable inits I) as (ES & P & Rc & Mi & Rh & R & N & _).
  exists ES. exact (conj P (conj Rc (conj Mi (conj Rh (conj R N))))).
Qed.

(** A SEMANTICS WITH [extcall_properties] THAT REFUSES THE BUNDLE:
    the semantics with no outcome at any name and signature
    ([LeanRuntimeContracts.empty_sem] everywhere; [extcall_properties] at every signature by
    [empty_sem_ok]) does not meet [wrapof_route_premises inits], at every [inits]: E21's row of
    [lean_box_uint32] ([Transport.helper_rows]) asks, in its lower-bound half
    ([Satisfiable.allows_at]) at the program [ExportWrapOfWrap.prog], the outcome
    [box_uint32_result (Vint Int.zero :: nil)] of the external, which the empty semantics does
    not have. *)
Lemma wrapof_route_refused_empty (inits : list string) :
  ~ wrapof_route_premises inits (fun _ _ => empty_sem).
Proof.
  unfold wrapof_route_premises. intros (_ & _ & _ & R & _).
  pose proof (R HelperExports.ExportWrapOfWrap.prog HelperExports.ExportWrapOfWrap.prog) as F.
  unfold Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows in F. cbn [app] in F.
  apply Forall_inv_tail, Forall_inv in F.
  unfold Bridge.Satisfiable.row_at, Bridge.Satisfiable.allows_at in F. cbn [fst snd] in F.
  destruct F as (_ & AL & _).
  pose proof (AL (Vint Int.zero :: nil) Mem.empty E0 (Vlong (Int64.repr (2 * Int.unsigned Int.zero + 1)%Z))
    Mem.empty) as H.
  cbn [Bridge.Satisfiable.ext_sem] in H. unfold empty_sem in H. refine (H _). constructor. reflexivity.
Qed.

(** THE BUNDLE IS NOT DECIDED BY COMPCERT'S AXIOM: CompCert
    3.18 states of its Parameter [external_functions_sem] one axiom,
    [external_functions_properties] ([extcall_properties] at every name and signature).  At
    every list [inits] of Lean initializer names (each with the prefix [initialize_]), one
    semantics with that property meets [wrapof_route_premises inits]
    ([FrontendTable.es_store inits], [wrapof_route_satisfiable]) and another does not
    ([fun _ _ => empty_sem], [wrapof_route_refused_empty]); so [extcall_properties] at every
    name and signature neither gives the bundle nor refutes it.  [wrapof_route_satisfiable] is
    joint satisfiability at [es_store]; it does not establish the bundle at CompCert's fixed
    [external_functions_sem], and no proof from CompCert's axiom does: the bundle at
    [external_functions_sem] ([wrapof_route_premises_use], [wrapof_route_premises_of]) is a fact
    of the linked C runtime and stays the premise of [wrapof_export_compiled] and
    [FrontendTable.wrapof_main_compiled]; the separate stock-equation obligation (the
    compilation equation of [wrapof_export_compiled], E38 at the stock [Compiler]) stays as
    well. *)
Theorem wrapof_route_independent (inits : list string) :
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  (exists ES : string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ wrapof_route_premises inits ES) /\
  (exists ES : string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ ~ wrapof_route_premises inits ES) /\
  ~ (forall ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) -> wrapof_route_premises inits ES) /\
  ~ (forall ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) -> ~ wrapof_route_premises inits ES).
Proof.
  intros I. destruct (wrapof_route_satisfiable inits I) as (ES & P & OK).
  assert (PE : forall (name : string) (sg : signature),
      extcall_properties ((fun (_ : string) (_ : signature) => empty_sem) name sg) sg)
    by (intros; apply empty_sem_ok).
  split; [exists ES; split; assumption|].
  split; [exists (fun _ _ => empty_sem); split; [exact PE | exact (wrapof_route_refused_empty inits)]|].
  split.
  - intros H. exact (wrapof_route_refused_empty inits (H (fun _ _ => empty_sem) PE)).
  - intros H. exact (H ES P OK).
Qed.

(** THE SAME DOWN TO EVERY ASSEMBLY SEMANTICS THAT SIMULATES SIMPLLOCALS' OUTPUT:
    [wrapof_export_compiled]'s statement with its compilation equation
    replaced by a forward simulation of [Clight.semantics2 Ex2], at every SimplLocals output
    [Ex2] of ccomp's export of WrapOfWrap.c, by [Asm.semantics tp]; FrontendTable.v's
    [wrapof_main_fsim].  The stock form below and WrapOfBridge.v's Make(P) form
    ([wrapof_export_compiled_at]) give that simulation from their equations. *)
Theorem wrapof_export_fsim inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  (forall Ex2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = Errors.OK Ex2 ->
   forward_simulation (Clight.semantics2 Ex2) (Asm.semantics tp)) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof. exact (Bridge.FrontendTable.wrapof_main_fsim inits init_run mark_run io_error tp). Qed.

(** WRAPOF'S FIELD MAIN TO THE ASSEMBLY OF CCOMP'S EXPORT OF WRAPOFWRAP.C: at every list of
    initializers, helper relations and assembly [tp] of a compilation of ccomp's export of
    WrapOfWrap.c, under the three contract records at CompCert's semantics, the imported Lean
    statement [BridgeWrapOf.FieldRunsOfRules] (a premise, unimported), [Transport.row_ok] at
    [Transport.helper_rows] and [Globals.ext_rename_at] at [FrontendTable.wrapof_A] for the
    renaming of the export's pairs (these five satisfiable at one semantics, the records at
    [init_box0] and [mark_scalar]: [wrapof_rename_satisfiable]), [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other
    behaviour.  The statement is FrontendTable.v's [wrapof_main_compiled] (E11,
    [main_compiled_ext] at [fb := FieldMain.field_call_adm_b] at the object tag and the helpers
    [lean_ctor_get] and [lean_unbox] of the renamed export, through FrontendEntry.v's
    either-main check).  The proof is [wrapof_export_fsim]
    at CompCert's backend ([ClightBackendSemantics.back_correct]).  One program, every
    compilation of it. *)
Theorem wrapof_export_compiled inits init_run mark_run io_error tp :
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) Frontend.Transport.helper_rows) ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build wpairs nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros Rc Mi Rh FB ROWS EX C.
  exact (wrapof_export_fsim inits init_run mark_run io_error tp Rc Mi Rh FB ROWS EX
    (fun Ex2 T => Bridge.ClightBackendSemantics.back_correct _ Ex2 tp T C)).
Qed.

Print Assumptions wrapof_route_premises_use.
Print Assumptions wrapof_route_premises_of.
Print Assumptions wrapof_route_satisfiable.
Print Assumptions wrapof_rename_satisfiable.
Print Assumptions wrapof_route_refused_empty.
Print Assumptions wrapof_route_independent.
Print Assumptions wrapof_export_fsim.
Print Assumptions wrapof_export_compiled.
