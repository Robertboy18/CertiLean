(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * K21 and K13 at ccomp's export of WrapOfWrap.c (M6 discharged); K4 there, the composed
    simulation

    Scope: one program pair: wrapOf's field main at the word 7 against ccomp's export of
    WrapOfWrap.c ([ExportWrapOfWrap.prog]) with [SemKWrapOf.wrapof_h]'s five helpers external
    ([FrontendTable.wrapof_q1]), the runtime's table [record_table ..] and
    two tables, [kt_of wrapof_h] and [kt_of SemKWrapOf.wrapof_hb].  The links used hold at
    every program pair (SemKLinks.v, SemKRename.v); [field_runs_K], [field_export_runs_KT] at
    every field entry of the same shape and every table meeting their table properties;
    [ext_entry_simpl], [ext_table_simpl] at every program and table.  [wrapof_field_ccomp_K]
    (K4 at the translation section): K4 at the translation itself ([q1 = cq], SemKFront's
    [field_ccomp_K]) at wrapOf's field entry, every word, at the same two tables.
    [wrapof_export_ccomp_K] (last section): K4 at ccomp's export, at the word 7 and
    the same two tables, one composed simulation.

    - [wrapof_rn_bridge]: the renamed export without tags [FrontendTable.wrapof_rn] passes
      [bridge_check] at [kt_adm (kt_of wrapof_h)], the externals with a contract in
      WrapOfWrap's table (the export's [main] calls [lean_ctor_get] and [lean_unbox], which
      [wrapof_field_adm] refuses).  By evaluation.
    - [wrapof_rn_back]: every terminating run of [wrapof_rn] in [sem_K (kt_of wrapof_h)] is a
      run of [wrapof_q1] with the renamed trace and the same word: SemKRename's
      [check_rn_runs_wrapof] at the computed [Globals.check_rn] (the second conjunct of
      [FrontendTable.wrapof_rename_checks]) and [wrapof_rn_bridge].  The rename back to the
      export, not the translation against itself.
    - [field_runs_K], [field_export_runs_KT] (K21 at every table): the first
      link and K21 at every field entry of the same shape and every table [KT] that has no
      contract outside [EF_external] ([SemKFront.kt_external]), whose contracts inject
      ([SemKWrapOf.kt_inject]) and have the empty trace ([SemKRename.kt_silent];
      [field_export_runs_KT] only), and that has the three contracts of
      [SemKFront.field_contracts].  [field_runs_h] and [field_export_runs_K] are their
      one-line corollaries at [kt_of wrapof_h] (one table).  Non-vacuity at two tables, both
      at ccomp's export: [wrapof_table_props] with [field_export_runs_K_nv] at
      [kt_of wrapof_h], and [field_export_runs_hb_nv] at [kt_of SemKWrapOf.wrapof_hb]
      ([wrapof_h] and [lean_box] with [HelperBodies.box_out]: six names);
      [wrapof_export_runs_hb] is [field_export_runs_KT] there.
    - [field_export_sim_KT] (K4 at every field entry of the same shape and every table meeting
      the four properties): [lean_ccomp_K] under the premises of
      [field_export_runs_KT], six [lean_forward_simulation]s composed by LeanSim's
      [lean_compose] (SemKFront's [field_sim_K], [chain_head_sim_K], [norm_sim_K],
      [SemKMain.field_call_sim_K], [check_tags_sim_K], [SemKRename.check_rn_sim_silent]);
      [field_export_runs_KT] is its run form ([SemKLean.lean_ccomp_runs_of_K]).
      [wrapof_export_sim_K] and [wrapof_export_sim_hb]: its instances at ccomp's export at the
      two tables (one program pair each), under M6; [wrapof_export_runs_K] and
      [wrapof_export_runs_hb] their run forms.
    - [wrapof_export_runs_K]: [lean_ccomp_runs_K] at wrapOf's field entry, the word 7,
      [record_table ..], [kt_of wrapof_h] and [q1 = wrapof_q1], from SemKRename's
      [wrapof_ccomp_runs_rn] at [q0 = wrapof_rn], [e = FrontendTable.wrapof_all], [A =
      FrontendTable.wrapof_A], no row and [R = kt_adm (kt_of wrapof_h)]: the chain booleans
      are the computed [FrontendTable.wrapof_chain_adm], Tags from [wrapof_all] to
      [wrapof_rn] is [check_tags_runs_K] at the computed [Tags.check_tags] (the first conjunct
      of [wrapof_rename_checks]), and Globals from [wrapof_rn] to [wrapof_q1] is
      [check_rn_runs_wrapof_E0].  The main call at [sem_K] (the runs of
      [FrontendTable.wrapof_swap cq], the functions of [wrapof_all] with the translation's
      [main], are runs of [wrapof_all], whose [main] is the export's: it calls [lean_ctor_get]
      and [lean_unbox] where the translation's [main] reads the field inline) is
      [SemKMain.wrapof_main_runs_K] (K33).  The only premise is CompCert's injection of its
      external semantics (as row M6); [wrapof_export_behaves_main] discharges it by
      [es_inject_compcert].
    - [ext_entry_simpl], [ext_table_simpl]: SimplLocals keeps [SemK.ext_table]: if
      [SimplLocals.transf_program p = OK p2] then [ext_table p2 h = ext_table p h] (SimplLocals
      keeps each global at its identifier, an internal function as one with the same
      parameters, result type and calling convention, an external function unchanged:
      CompCert's [match_transf_program] and [match_program_defmap]).  Every program and table.
    - [wrapof_q1_simpl]: K13's [q1], [ext_prog (ext_table E2 wrapof_h) prog] at SimplLocals'
      output [E2] of the export, is FrontendTable's [wrapof_q1] ([ext_table] at the export itself).
    - [es_inject_compcert] (M6 DISCHARGED): CompCert's injection of its external semantics,
      [SetterInject.es_inject] at [external_functions_sem] and at [inline_assembly_sem], from
      CompCert's own axioms [Events.external_functions_properties] and
      [Events.inline_assembly_properties] ([extcall_properties] at every name and signature,
      whose [ec_mem_inject] and [ec_valid_block] are [sem_inject]) by
      [SetterInject.es_inject_of].  No new assumption: the two axioms are those CompCert's
      pass proofs and [Asm.semantics_determinate] use at every program
      (frontend/compiler-statement.txt), and its Print Assumptions is checked against
      log/trusted-compiled.txt.
    - [wrapof_export_behaves_narrow] (K39, K10 section): SemKLean's
      [wrapof_export_behaves_ext_K] with its (c) premise discharged by [wrapof_q1_simpl] and
      the run form of the simulation [wrapof_export_sim_K] (at [es_inject_compcert])
      and SimplLocals' output [E2] computed.
      Under three premises, [alloc_ctor_externals external_functions_sem] (K38, the three
      true externals [lean_alloc_ctor]'s body calls), [Box BridgeWrapOf_FieldRunsOfRules]
      (K11) and the stock compilation equation
      [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (K15), the assembly [tp]
      behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.  K38 stays an
      explicit runtime obligation, OPEN at the fixed [external_functions_sem]: SATISFIABLE
      ([alloc_ctor_externals_satisfiable], at the joint witness [es_store nil]) and not a
      consequence of CompCert's [external_functions_properties]
      ([alloc_ctor_externals_not_of_properties]:
      [SetterInject.es_none] has [extcall_properties] and fails each of the three
      fields, [alloc_ctor_externals_fields_none]); [alloc_ctor_externals_not_of_properties]
      proves that generic external-call properties do not imply K38; it does not refute K38
      for the actual runtime.  K15 stays OPEN (K15 AT WRAPOF, K10 section: no Rocq proof can
      show the stock equation, and certify's [stock_correct] takes Make(P)'s equation
      instead): the export route here consumes the stock compiler equation
      ([wrapof_export_behaves_narrow]'s premise).  compose/SemKAt.v states the same conclusion with K15 in its
      Make(P) form beside this route ([SemKAt.wrapof_export_behaves_narrow_at]: the two
      agreements and Make(P)'s equation at the export, through [BackAt.back_correct_at] at the
      [BackAt] instance passed in: [WrapOfBridge.StockWrapOf.BA]
      or the release row's [BackRowWrapOf]).  Make(P)'s equation at the export
      is proved at ONE instance, [Endpoint_WrapOf.RowC] (P := Row, CERT's row parameters; CERT's
      [WrapOfRowC.e30_at_rowC], at one assembly program [RowVal_WrapOf.asm13]), and
      compose/SemKRowC_WrapOf.v's [export_behaves_rowC_on] discharges it there.  At the separate
      instance [StockSemKAt] (P := Stock, [StockWrapOf.M]) Make(Stock)'s equation is a
      premise; the stock equation (K15) stays OPEN.  One program, every compilation of it.
    - [wrapof_export_behaves_back]: the same conclusion with the
      simulation of SimplLocals' output of the export by [tp] ([forward_simulation
      (Clight.semantics2 E2) (Asm.semantics tp)]) in place of K15, by [SemK.route_back];
      [wrapof_export_behaves_narrow] is its corollary at CompCert's compiler and
      [SemKAt.wrapof_export_behaves_narrow_at] its corollary at Make(P)'s
      ([BackAt.back_correct_at]); compose/SemKRowC_WrapOf.v's [export_behaves_rowC_on] is it at
      [BackRowWrapOf.back_correct_at] and [e30_at_rowC] ([asm13] only).  One program, every
      assembly program meeting the premise.
    - [wrapof_export_behaves_main]: the same conclusion under three premises, the helper
      record at [external_functions_sem] (K10), [Box BridgeWrapOf_FieldRunsOfRules] (K11) and
      [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (K15): the one-line
      corollary of [wrapof_export_behaves_narrow] by [alloc_ctor_externals_of].  One program,
      every compilation of it.
    - [callchain_rn_bridge], [callchain_export_runs_K_nv], [callchain_table_props],
      [callchain_export_sim_K], [callchain_export_runs_K], [callchain_export_ccomp_K] (last
      section): the same K4 and K21 at a second program pair,
      CallChain's field entry ([top x := mid x], [mid x := leaf x], [leaf x := some x]) at the
      byte 7 against ccomp's export of CallChainWrap.c with the four helpers its [main] reaches
      external ([CallChainTable.callchain_q1_K]), at the table [kt_of SemKCallChain.callchain_h]
      (the five helpers of [SemKCallChain.field_h]): [field_export_sim_KT] unchanged, its
      premises computed at the export or proved once for the family [field_h] (SemKFront's
      [field_h_field_contracts], SemKCallChain's [field_h_inject], SemKRename's
      [field_h_silent], SemKMain's [field_get_K] and [field_unbox_K]).  One program pair, one
      table.
    - [field_q1_simpl]: K13's [q1] at every program and table
      ([ext_table_simpl]); [wrapof_q1_simpl] and [callchain_q1_simpl] its instances.
      [field_export_behaves_back_on]: K13 from a backend simulation at every
      field entry, word, table and program ([field_terminates_K], [field_export_runs_KT] and
      [field_export_behaves_back] composed).  [callchain_field_terminates_K],
      [callchain_export_behaves_back_on] (its instance), [callchain_export_behaves_back],
      [callchain_export_behaves_narrow] and [callchain_export_behaves_main] (last section): K13,
      K11 and K15 at ccomp's export of CallChainWrap.c, at SemKLean's [field_terminates_K] and
      [field_export_behaves_back] with [SemKCallChain.callchain_internalized_on] (K48); the four
      premise forms of the [wrapof_export_behaves_*] theorems (K48, K38, K10, K15 OPEN, K11 at
      [BridgeCallChainStep.FieldRunsOfRules]).  One program, every assembly program. *)

From compcert Require Import Coqlib Errors Integers AST Events Ctypes Clight.
From compcert Require Linking SimplLocals SimplLocalsproof Compiler Behaviors Asm.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Program Bridge.BridgeCheck Bridge.BackendCertificateSemantics.
Require Bridge.Expr Bridge.HelperAlloc Bridge.SemK Bridge.SemKWrapOf Bridge.SemKLean Bridge.SetterInject
  Bridge.NamesWrapOfWrap Bridge.FrontendTable Bridge.CallsAdmitted Bridge.LeanRuntimeHelpers Bridge.EvalExpr.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.SemKCallChain Bridge.CallChainImport Bridge.NamesCallChainWrap Bridge.CallChainTable
  HelperExports.ExportCallChainWrap.
Require Import Bridge.SemKChain Bridge.SemKLinks Bridge.SemKRename.
Require Bridge.SemKMain Bridge.SemKFront Bridge.ContractEntry Bridge.FieldMain Bridge.SetterStart.
From Frontend Require FrontendCompare Globals Temps Transport TransportCheck Tags LeanSim.
From compcert Require Maps Values Memory Globalenvs Smallstep Cop Clightdefs.
Require Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperAlloc Bridge.HelperCtor
  Bridge.LeanRuntimeContracts HelperExports.HelperExports HelperExports.CheckWrapOfWrap.

Module L := Bridge.ImportStep.

Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** The renamed export without tags passes [bridge_check] at the externals with a contract in
    WrapOfWrap's table: every function reachable from its [main] ([main], [wrapOf], [wrap])
    is in the fragment and calls only global functions, and the five helpers it reaches are
    externals with a contract in [kt_of wrapof_h].  By evaluation.  One program. *)
Lemma wrapof_rn_bridge :
  bridge_check Bridge.FrontendTable.wrapof_rn (kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)) = true.
Proof. vm_compute. reflexivity. Qed.

(** THE RENAME BACK TO THE EXPORT IN THE TABLE'S CONTRACTS: every terminating run of the
    [wrapof_rn] in [sem_K (kt_of wrapof_h)] is a run of [wrapof_q1] (ccomp's export with the
    five helpers external) at the trace renamed by the export's pairs and the same word
    ([check_rn_runs_wrapof] at [R = kt_adm (kt_of wrapof_h)], [kt_adm_kt], the computed
    [Globals.check_rn] and [wrapof_rn_bridge]).  One program pair. *)
Theorem wrapof_rn_back t r :
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 Bridge.FrontendTable.wrapof_rn) t r ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 Bridge.FrontendTable.wrapof_q1)
    (Globals.rtr (Temps.sw_app (Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil)) t) r.
Proof.
  exact (check_rn_runs_wrapof _ _ _ _ (proj1 (proj2 Bridge.FrontendTable.wrapof_rename_checks)) wrapof_rn_bridge
    (kt_adm_kt _) t r).
Qed.

(** (c1) AND THE FIRST LINK AT EVERY PROGRAM THAT PASSES TWO CHECKS AND EVERY TABLE MEETING
    THREE PROPERTIES: every terminating run of a program [cq] in
    [SemK.sem_K (kt_lean (record_table ..) (Clight.globalenv cq)) function_entry1] is a run of
    [cq] in [SemK.sem_K KT function_entry1] with the same trace and word, when [KT] has no
    contract outside [EF_external] ([SemKFront.kt_external]), its contracts inject
    ([SemKWrapOf.kt_inject]) and it has the three contracts the record inclusion needs
    ([SemKFront.field_contracts]; [SemKFront.record_incl_K]), and [cq] passes [bridge_check] at
    SemKFront's [wrapof_field_adm] (it calls only [lean_box_uint32], [lean_alloc_ctor] and
    [lean_ctor_set] with a pointer third parameter) and has no volatile global (the premise of
    [SetterInject.ext_sim_self]).  Every program, table meeting the three properties, module
    list, helper relation, semantics and run.  The run form of SemKFront's
    [field_sim_K] (the same premises, the simulation) by
    [lean_forward_simulation_preserves_termination]. *)
Corollary field_runs_K KT inits init_run mark_run io_error sem cq :
  Bridge.SemKFront.kt_external KT -> Bridge.SemKWrapOf.kt_inject KT -> Bridge.SemKFront.field_contracts KT ->
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  bridge_check cq Bridge.SemKFront.wrapof_field_adm = true ->
  forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true ->
  forall t r,
  lean_terminates (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run
    io_error sem) (Globalenvs.Genv.to_senv (Clight.globalenv cq))) function_entry1 cq) t r ->
  lean_terminates (SemK.sem_K KT function_entry1 cq) t r.
Proof.
  intros KX KI FC EXT ASM B NV t r.
  exact (lean_forward_simulation_preserves_termination _ _
    (Bridge.SemKFront.field_sim_K KT inits init_run mark_run io_error sem cq KX KI FC EXT ASM B NV) t r).
Qed.

(** [field_runs_K] at WrapOfWrap's table [kt_of wrapof_h] ([SemKFront.kt_of_external],
    [SemKWrapOf.wrapof_inject], [SemKFront.wrapof_field_contracts]): SemKFront's
    [wrapof_runs_h] with the two booleans as premises in place of their evaluation at
    wrapOf's field entry.  Every program, module list, helper relation, semantics and run;
    one table. *)
Theorem field_runs_h inits init_run mark_run io_error sem cq :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  bridge_check cq Bridge.SemKFront.wrapof_field_adm = true ->
  forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true ->
  forall t r,
  lean_terminates (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run
    io_error sem) (Globalenvs.Genv.to_senv (Clight.globalenv cq))) function_entry1 cq) t r ->
  lean_terminates (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 cq) t r.
Proof.
  exact (field_runs_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) inits init_run mark_run io_error sem cq
    (Bridge.SemKFront.kt_of_external _) Bridge.SemKWrapOf.wrapof_inject Bridge.SemKFront.wrapof_field_contracts).
Qed.

(** K4 AT EVERY FIELD ENTRY OF THE SAME SHAPE AND EVERY TABLE MEETING FOUR PROPERTIES, THE
    COMPOSED SIMULATION: SemKLean's [lean_ccomp_K] at a Lean entry
    [LZero i x main], the runtime's table [record_table ..], a table [KT] and a program [q1]:
    at each translation [cq], the forward simulation diagram
    [BackendCertificateSemantics.lean_forward_simulation] from [cq] in [SemK.sem_K (kt_lean
    (record_table ..) (Clight.globalenv cq)) function_entry1] to [q1] in [SemK.sem_K KT
    function_entry1], from the initial state of [cq] to the final state of [q1].  The premises
    are those of [field_export_runs_KT] (below, its run form).  Six simulations composed by
    [LeanSim.lean_compose]: SemKFront's [field_sim_K] (the table change at [cq], lock step),
    [chain_head_sim_K] (Cenv, then T3 at the checker, lock step each) to [mid (with_types cq
    e) e], [norm_sim_K] (Skip, Temps, Skip; [Skip.measure]) to [main_swap (with_types cq e) e],
    [SemKMain.field_call_sim_K] (the main call, a [nat] index) to [e], [check_tags_sim_K]
    (Tags, then Skip, Temps, Skip) to [q0] and [SemKRename.check_rn_sim_silent] (the rename,
    lock step, the empty trace at a silent table) to [q1].  Every Lean input, identifier and
    main, table meeting the four properties, export [e], [q0], [q1], maps [mt] and [m], [A],
    [rows], [mrows], [R], [obj], [get] and [unbox], module list, helper relation and semantics.
    Non-vacuity at two tables at ccomp's export of WrapOfWrap.c: [wrapof_export_sim_K],
    [wrapof_export_sim_hb] and [wrapof_export_ccomp_K_nv] (last section). *)
Theorem field_export_sim_KT KT i x main inits init_run mark_run io_error sem e q0 q1 mt m A rows mrows R obj get unbox :
  Bridge.SemKFront.kt_external KT -> Bridge.SemKWrapOf.kt_inject KT -> kt_silent KT ->
  Bridge.SemKFront.field_contracts KT ->
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst mrows)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b KT (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    Bridge.FieldMain.field_call_adm_b A FrontendCompare.globdef_b obj get unbox
      (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e &&
    Bridge.SemKMain.kt_none_b KT
      (Bridge.SemKMain.prog_builtins (TransportCheck.main_swap (TransportCheck.with_types cq e) e)) = true /\
    Forall (Transport.row_ok (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e) mrows) ->
  Bridge.SemKMain.get_ext_K KT (Clight.globalenv e) get obj ->
  Bridge.SemKMain.unbox_ext_K KT (Clight.globalenv e) unbox obj ->
  Tags.check_tags mt e q0 = true -> Globals.check_rn m q0 q1 = true -> bridge_check q0 R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  Bridge.SemKLean.lean_ccomp_K i x main (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    KT q1.
Proof.
  intros KX KI KS FC EXT ASM INC MINC H GET UNBOX TG C B RK cq Q.
  destruct (H cq Q) as (BC & NV & BK & CH & ROWS & MC & MROWS).
  apply andb_prop in MC as [MC MB].
  rewrite chain_adm_head in CH. apply andb_prop in CH as [HD NO].
  refine (LeanSim.lean_compose _ _ _
    (Bridge.SemKFront.field_sim_K KT inits init_run mark_run io_error sem cq KX KI FC EXT ASM BC NV) _).
  refine (LeanSim.lean_compose _ _ _
    (chain_head_sim_K _ Globals.globdef_b_eq KT A rows cq e HD ROWS INC (Bridge.SemKMain.kt_none_b_sound _ _ BK) KI) _).
  refine (LeanSim.lean_compose _ _ _ (norm_sim_K KT _ _ NO) _).
  refine (LeanSim.lean_compose _ _ _
    (Bridge.SemKMain.field_call_sim_K A mrows FrontendCompare.globdef_b Globals.globdef_b_eq KT obj get unbox
      (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e MC
      (eq_sym (Bridge.FrontendTable.swap_comp_env cq e)) MROWS MINC
      (Bridge.SemKMain.kt_none_b_sound _ _ MB) KI GET UNBOX) _).
  refine (LeanSim.lean_compose _ _ _ (check_tags_sim_K KT mt e q0 TG) _).
  exact (check_rn_sim_silent KT m q0 q1 R KS C B RK).
Qed.

(** K21 AT EVERY FIELD ENTRY OF THE SAME SHAPE AND EVERY TABLE MEETING FOUR PROPERTIES:
    [lean_ccomp_runs_K] at a Lean entry
    [LZero i x main], the runtime's table [record_table ..], a table [KT] and a program [q1],
    when
    - [KT] has no contract outside [EF_external] ([SemKFront.kt_external]), its contracts
      inject ([SemKWrapOf.kt_inject]) and have the empty trace ([SemKRename.kt_silent]), and it
      has the three contracts the record inclusion needs ([SemKFront.field_contracts]);
    - per translation [cq] of the entry: [cq] passes [bridge_check] at [wrapof_field_adm] and
      has no volatile global ([field_runs_K]), no builtin reachable from its [main] has a
      contract ([kt_none_b]), the chain passes ([TransportCheck.chain_adm_b A globdef_b cq e]),
      [rows] meets [Transport.row_ok] from [with_types cq e] to [mid (with_types cq e) e], the
      main call passes ([FieldMain.field_call_adm_b A globdef_b obj get unbox] from [main_swap
      (with_types cq e) e] (the functions of [e] with the translation's field main) to [e],
      with no builtin of [main_swap ..] in the table) and [mrows] meets [Transport.row_ok] there;
    - per export [e]: [get] and [unbox] are externals of [e] run by contracts of the table
      ([get_ext_K], [unbox_ext_K]), [Tags.check_tags mt e q0], [Globals.check_rn m q0 q1],
      [bridge_check q0 R] at an [R] that admits only externals with a contract in the table, and
      [rows] and [mrows] list the externals of [A] with no contract in the table.
    [field_runs_K], [chain_head_runs_K], [norm_runs_K] ([chain_adm_head]),
    [SemKMain.field_call_runs_K] (K33's general form), [check_tags_runs_K] and
    [SemKRename.check_rn_runs_silent_E0].  Every boolean is a check computed at the entry or
    the export; the premises [SetterInject.es_inject] at the two semantics are CompCert's
    injection (M6; [es_inject_compcert] discharges them at CompCert's semantics).  Every Lean
    input, identifier and main, table meeting the four properties, export [e], [q0], [q1],
    maps [mt] and [m], [A], [rows], [mrows], [R], [obj], [get] and [unbox], module list,
    helper relation and semantics.  Non-vacuity: at [kt_of wrapof_h] ([wrapof_table_props]
    and [field_export_runs_K_nv]) and at the second table [kt_of SemKWrapOf.wrapof_hb]
    ([field_export_runs_hb_nv]), both at ccomp's export of WrapOfWrap.c.  It is the
    run form of [field_export_sim_KT] ([SemKLean.lean_ccomp_runs_of_K]). *)
Corollary field_export_runs_KT KT i x main inits init_run mark_run io_error sem e q0 q1 mt m A rows mrows R obj get unbox :
  Bridge.SemKFront.kt_external KT -> Bridge.SemKWrapOf.kt_inject KT -> kt_silent KT ->
  Bridge.SemKFront.field_contracts KT ->
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef A -> KT ef = None -> In ef (map fst mrows)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b KT (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    Bridge.FieldMain.field_call_adm_b A FrontendCompare.globdef_b obj get unbox
      (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e &&
    Bridge.SemKMain.kt_none_b KT
      (Bridge.SemKMain.prog_builtins (TransportCheck.main_swap (TransportCheck.with_types cq e) e)) = true /\
    Forall (Transport.row_ok (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e) mrows) ->
  Bridge.SemKMain.get_ext_K KT (Clight.globalenv e) get obj ->
  Bridge.SemKMain.unbox_ext_K KT (Clight.globalenv e) unbox obj ->
  Tags.check_tags mt e q0 = true -> Globals.check_rn m q0 q1 = true -> bridge_check q0 R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> KT ef <> None) ->
  Bridge.SemKLean.lean_ccomp_runs_K i x main (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    KT q1.
Proof.
  intros KX KI KS FC EXT ASM INC MINC H GET UNBOX TG C B RK.
  exact (Bridge.SemKLean.lean_ccomp_runs_of_K _ _ _ _ _ _ (field_export_sim_KT KT i x main inits init_run mark_run
    io_error sem e q0 q1 mt m A rows mrows R obj get unbox KX KI KS FC EXT ASM INC MINC H GET UNBOX TG C B RK)).
Qed.

(** K21 at WrapOfWrap's table: [field_export_runs_KT] at [kt_of wrapof_h]
    ([SemKFront.kt_of_external], [SemKWrapOf.wrapof_inject], [SemKRename.wrapof_silent],
    [SemKFront.wrapof_field_contracts]).  Every Lean input, identifier and main, export [e],
    [q0], [q1], maps [mt] and [m], [A], [rows], [mrows], [R], [obj], [get] and [unbox], module
    list, helper relation and semantics; one table.  Non-vacuity at ccomp's export of
    WrapOfWrap.c: [field_export_runs_K_nv]. *)
Theorem field_export_runs_K i x main inits init_run mark_run io_error sem e q0 q1 mt m A rows mrows R obj get unbox :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None -> In ef (map fst mrows)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    Bridge.FieldMain.field_call_adm_b A FrontendCompare.globdef_b obj get unbox
      (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e &&
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)
      (Bridge.SemKMain.prog_builtins (TransportCheck.main_swap (TransportCheck.with_types cq e) e)) = true /\
    Forall (Transport.row_ok (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e) mrows) ->
  Bridge.SemKMain.get_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv e) get obj ->
  Bridge.SemKMain.unbox_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv e) unbox obj ->
  Tags.check_tags mt e q0 = true -> Globals.check_rn m q0 q1 = true -> bridge_check q0 R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None) ->
  Bridge.SemKLean.lean_ccomp_runs_K i x main (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) q1.
Proof.
  exact (field_export_runs_KT (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) i x main inits init_run mark_run io_error sem
    e q0 q1 mt m A rows mrows R obj get unbox (Bridge.SemKFront.kt_of_external _) Bridge.SemKWrapOf.wrapof_inject
    wrapof_silent Bridge.SemKFront.wrapof_field_contracts).
Qed.

Local Abbreviation wr := (FrontendCompare.export_renaming Bridge.NamesWrapOfWrap.names).
Local Abbreviation wf7 := (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
  (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))).

(** NON-VACUITY OF [field_export_runs_K]'S PREMISES AT CCOMP'S EXPORT: at wrapOf's field entry
    at the word 7, [e = FrontendTable.wrapof_all] (the renamed export with all its functions),
    [q0 = wrapof_rn], [q1 = wrapof_q1], [mt = m = export_pairs names], [A = wrapof_A], no row
    ([rows = mrows = nil]: the three externals of [A] have contracts in [kt_of wrapof_h]),
    [R = kt_adm (kt_of wrapof_h)] and the export's [__884], [lean_ctor_get] and [lean_unbox]
    renamed, every premise other than the two [es_inject] holds, together:
    [SemKRename.wrapof_bridge] and the evaluation of [globdef_not_volatile] (as in SemKFront's
    [wrapof_runs_h]), [SemKChain.wrapof_reach_builtins], the computed
    [FrontendTable.wrapof_chain_adm] and [wrapof_rename_checks], [SemKMain.wrapof_main_check],
    [wrapof_get_K] and [wrapof_unbox_K], [wrapof_rn_bridge] and [kt_adm_kt].  ccomp's export,
    not the translation against itself.  One program pair. *)
Lemma field_export_runs_K_nv :
  (forall ef, In ef Bridge.FrontendTable.wrapof_A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean wf7 = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b cq Bridge.FrontendTable.wrapof_all = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all)
      (TransportCheck.mid (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all))
      (@nil (external_function * extcall_sem)) /\
    Bridge.FieldMain.field_call_adm_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b
      (wr HelperExports.ExportWrapOfWrap.__884) (wr HelperExports.ExportWrapOfWrap._lean_ctor_get)
      (wr HelperExports.ExportWrapOfWrap._lean_unbox)
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)
      Bridge.FrontendTable.wrapof_all &&
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)
      (Bridge.SemKMain.prog_builtins
        (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)) = true /\
    Forall (Transport.row_ok
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)
      Bridge.FrontendTable.wrapof_all) (@nil (external_function * extcall_sem))) /\
  Bridge.SemKMain.get_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr HelperExports.ExportWrapOfWrap._lean_ctor_get) (wr HelperExports.ExportWrapOfWrap.__884) /\
  Bridge.SemKMain.unbox_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr HelperExports.ExportWrapOfWrap._lean_unbox) (wr HelperExports.ExportWrapOfWrap.__884) /\
  Tags.check_tags (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_all
    Bridge.FrontendTable.wrapof_rn = true /\
  Globals.check_rn (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_rn
    Bridge.FrontendTable.wrapof_q1 = true /\
  bridge_check Bridge.FrontendTable.wrapof_rn (kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)) = true /\
  (forall ef tys ty cc, kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) ef tys ty cc = true ->
     SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef <> None).
Proof.
  refine (conj _ (conj _ (conj Bridge.SemKMain.wrapof_get_K (conj Bridge.SemKMain.wrapof_unbox_K
    (conj (proj1 Bridge.FrontendTable.wrapof_rename_checks) (conj (proj1 (proj2 Bridge.FrontendTable.wrapof_rename_checks))
    (conj wrapof_rn_bridge (kt_adm_kt _)))))))).
  - intros ef I N. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - intros cq Q.
    pose proof (Bridge.SemKMain.wrapof_main_check cq Q) as MC. unfold Bridge.FrontendTable.wrapof_swap in MC.
    refine (conj (Bridge.SemKRename.wrapof_bridge _ cq Q) (conj _ (conj _ (conj (Bridge.FrontendTable.wrapof_chain_adm cq Q)
      (conj (@Forall_nil _ _) (conj MC (@Forall_nil _ _))))))).
    + destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
      cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
      with_strategy transparent [Archi.ptr64] lazy. reflexivity.
    + rewrite (Bridge.SemKChain.wrapof_reach_builtins _ cq Q). reflexivity.
Qed.

(** K4 AT CCOMP'S EXPORT, WRAPOF'S TABLE: SemKLean's [lean_ccomp_K] at
    wrapOf's field entry, the word 7, the runtime's table [record_table ..], WrapOfWrap's table
    [kt_of wrapof_h] and [q1 = FrontendTable.wrapof_q1] (ccomp's export of WrapOfWrap.c with the
    five helpers external), under CompCert's injection of its external semantics: at each
    translation [cq], ONE forward simulation from [cq]'s initial state to [wrapof_q1]'s final
    state, [field_export_sim_KT] at [wrapof_table_props] and [field_export_runs_K_nv].  Every
    module list, helper relation and semantics; one program pair, one table. *)
Theorem wrapof_export_sim_K inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)
    Bridge.FrontendTable.wrapof_q1.
Proof.
  intros EXT ASM.
  destruct field_export_runs_K_nv as (INC & H & GET & UNBOX & TG & C & B & RK).
  exact (field_export_sim_KT (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) L.BridgeWrapOf_wrapOfInput
    L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7))) inits init_run mark_run io_error sem
    Bridge.FrontendTable.wrapof_all Bridge.FrontendTable.wrapof_rn Bridge.FrontendTable.wrapof_q1
    (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names)
    (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_A
    (@nil (external_function * extcall_sem)) (@nil (external_function * extcall_sem))
    (kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h))
    (wr HelperExports.ExportWrapOfWrap.__884) (wr HelperExports.ExportWrapOfWrap._lean_ctor_get)
    (wr HelperExports.ExportWrapOfWrap._lean_unbox)
    (Bridge.SemKFront.kt_of_external _) Bridge.SemKWrapOf.wrapof_inject wrapof_silent
    Bridge.SemKFront.wrapof_field_contracts EXT ASM INC INC H GET UNBOX TG C B RK).
Qed.

(** (c) AT CCOMP'S EXPORT: [lean_ccomp_runs_K] at wrapOf's field entry,
    the word 7, the runtime's table [record_table ..], WrapOfWrap's table [kt_of wrapof_h]
    and [q1 = FrontendTable.wrapof_q1] (ccomp's export of WrapOfWrap.c with the five helpers
    external), under CompCert's injection of its external semantics.  The main call (the
    runs of [wrapof_swap cq] at each translation [cq] are runs of [wrapof_all]) is
    [SemKMain.wrapof_main_runs_K]; the theorem is the run form of [wrapof_export_sim_K]
    ([SemKLean.lean_ccomp_runs_of_K]).  Every module list, helper relation and semantics; one
    program pair. *)
Corollary wrapof_export_runs_K inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)
    Bridge.FrontendTable.wrapof_q1.
Proof.
  intros EXT ASM.
  exact (Bridge.SemKLean.lean_ccomp_runs_of_K _ _ _ _ _ _ (wrapof_export_sim_K inits init_run mark_run io_error sem EXT ASM)).
Qed.

(** NON-VACUITY OF [field_export_runs_KT]'S TABLE PREMISES AT [kt_of wrapof_h]: WrapOfWrap's
    table has no contract outside [EF_external], and its contracts inject, have the empty trace
    and include the three of [SemKFront.field_contracts].  With [field_export_runs_K_nv], every
    premise of [field_export_runs_KT] other than the two [es_inject] holds at
    [KT = kt_of wrapof_h] at ccomp's export.  One table. *)
Lemma wrapof_table_props :
  Bridge.SemKFront.kt_external (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) /\
  Bridge.SemKWrapOf.kt_inject (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) /\
  kt_silent (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) /\
  Bridge.SemKFront.field_contracts (SemK.kt_of Bridge.SemKWrapOf.wrapof_h).
Proof.
  exact (conj (Bridge.SemKFront.kt_of_external _) (conj Bridge.SemKWrapOf.wrapof_inject
    (conj wrapof_silent Bridge.SemKFront.wrapof_field_contracts))).
Qed.

(** NON-VACUITY OF [field_export_runs_KT] AT A SECOND TABLE: the table [kt_of wrapof_hb]
    ([SemKWrapOf.wrapof_hb], WrapOfWrap's five helpers and [lean_box] with
    [HelperBodies.box_out]: six names, so not [kt_of wrapof_h]) meets the four table
    properties ([SemKFront.kt_of_external], [SemKWrapOf.wrapof_hb_inject],
    [SemKRename.wrapof_hb_silent], [SemKFront.wrapof_hb_field_contracts]), and at wrapOf's
    field entry at the word 7, [e = FrontendTable.wrapof_all], [q0 = wrapof_rn],
    [q1 = wrapof_q1], [mt = m = export_pairs names], [A = wrapof_A], no row,
    [R = kt_adm (kt_of wrapof_h)] and the export's [__884], [lean_ctor_get] and [lean_unbox]
    renamed, every other premise other than the two [es_inject] holds, together: the
    table-free checks of [field_export_runs_K_nv]; no builtin with a contract
    ([SemKChain.wrapof_reach_builtins]: none; [SemKMain.wrapof_swap_builtins] and
    [SemKMain.kt_none_b_no_ext]: none of [main_swap ..] is an [EF_external]); [get] and [unbox]
    by [SemKMain.get_ext_K_incl] and [unbox_ext_K_incl] ([SemKWrapOf.kt_of_app_some]: the
    second table keeps [wrapof_h]'s contracts); [R] by [kt_adm_kt] and the same inclusion.
    ccomp's export, not the translation against itself.  One program pair, one table. *)
Lemma field_export_runs_hb_nv :
  Bridge.SemKFront.kt_external (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) /\
  Bridge.SemKWrapOf.kt_inject (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) /\
  kt_silent (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) /\
  Bridge.SemKFront.field_contracts (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) /\
  (forall ef, In ef Bridge.FrontendTable.wrapof_A -> SemK.kt_of Bridge.SemKWrapOf.wrapof_hb ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean wf7 = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b cq Bridge.FrontendTable.wrapof_all = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all)
      (TransportCheck.mid (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all))
      (@nil (external_function * extcall_sem)) /\
    Bridge.FieldMain.field_call_adm_b Bridge.FrontendTable.wrapof_A FrontendCompare.globdef_b
      (wr HelperExports.ExportWrapOfWrap.__884) (wr HelperExports.ExportWrapOfWrap._lean_ctor_get)
      (wr HelperExports.ExportWrapOfWrap._lean_unbox)
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)
      Bridge.FrontendTable.wrapof_all &&
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb)
      (Bridge.SemKMain.prog_builtins
        (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)) = true /\
    Forall (Transport.row_ok
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.FrontendTable.wrapof_all) Bridge.FrontendTable.wrapof_all)
      Bridge.FrontendTable.wrapof_all) (@nil (external_function * extcall_sem))) /\
  Bridge.SemKMain.get_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr HelperExports.ExportWrapOfWrap._lean_ctor_get) (wr HelperExports.ExportWrapOfWrap.__884) /\
  Bridge.SemKMain.unbox_ext_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) (Clight.globalenv Bridge.FrontendTable.wrapof_all)
    (wr HelperExports.ExportWrapOfWrap._lean_unbox) (wr HelperExports.ExportWrapOfWrap.__884) /\
  Tags.check_tags (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_all
    Bridge.FrontendTable.wrapof_rn = true /\
  Globals.check_rn (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_rn
    Bridge.FrontendTable.wrapof_q1 = true /\
  bridge_check Bridge.FrontendTable.wrapof_rn (kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)) = true /\
  (forall ef tys ty cc, kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) ef tys ty cc = true ->
     SemK.kt_of Bridge.SemKWrapOf.wrapof_hb ef <> None).
Proof.
  assert (INCL : forall ef K, SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef = Some K ->
    SemK.kt_of Bridge.SemKWrapOf.wrapof_hb ef = Some K)
    by (intros ef K; exact (Bridge.SemKWrapOf.kt_of_app_some _ _ ef K)).
  destruct field_export_runs_K_nv as (_ & H & GET & UNBOX & TG & C & B & _).
  refine (conj (Bridge.SemKFront.kt_of_external _) (conj Bridge.SemKWrapOf.wrapof_hb_inject
    (conj wrapof_hb_silent (conj Bridge.SemKFront.wrapof_hb_field_contracts (conj _ (conj _
    (conj (Bridge.SemKMain.get_ext_K_incl _ _ _ _ _ INCL GET)
    (conj (Bridge.SemKMain.unbox_ext_K_incl _ _ _ _ _ INCL UNBOX) (conj TG (conj C (conj B _))))))))))).
  - intros ef I N. unfold Bridge.FrontendTable.wrapof_A in I.
    destruct I as [<- | [<- | [<- | []]]]; discriminate N.
  - intros cq Q. destruct (H cq Q) as (BC & NV & _ & CH & ROWS & MC & MROWS).
    apply andb_prop in MC as [MC1 _].
    pose proof (Bridge.SemKMain.wrapof_swap_builtins cq Q) as SB. unfold Bridge.FrontendTable.wrapof_swap in SB.
    refine (conj BC (conj NV (conj _ (conj CH (conj ROWS (conj (andb_true_intro (conj MC1 _)) MROWS)))))).
    + rewrite (Bridge.SemKChain.wrapof_reach_builtins _ cq Q). reflexivity.
    + exact (Bridge.SemKMain.kt_none_b_no_ext (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) _
        (Bridge.SemKFront.kt_of_external Bridge.SemKWrapOf.wrapof_hb) SB).
  - intros ef tys ty cc AD N. apply (kt_adm_kt _ ef tys ty cc AD).
    destruct (SemK.kt_of Bridge.SemKWrapOf.wrapof_h ef) as [K |] eqn:E; [| reflexivity].
    rewrite (INCL ef K E) in N. discriminate N.
Qed.

(** K4 AT THE SECOND TABLE AT CCOMP'S EXPORT: [lean_ccomp_K] at wrapOf's
    field entry, the word 7, the runtime's table [record_table ..], the table [kt_of wrapof_hb]
    (six names: WrapOfWrap's five helpers and [lean_box]) and [q1 = FrontendTable.wrapof_q1],
    under CompCert's injection of its external semantics: ONE forward simulation per
    translation, [field_export_sim_KT] at [field_export_runs_hb_nv].  Every module list, helper
    relation and semantics; one program pair, one table. *)
Theorem wrapof_export_sim_hb inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb)
    Bridge.FrontendTable.wrapof_q1.
Proof.
  intros EXT ASM.
  destruct field_export_runs_hb_nv as (KX & KI & KS & FC & INC & H & GET & UNBOX & TG & C & B & RK).
  exact (field_export_sim_KT (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) L.BridgeWrapOf_wrapOfInput
    L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7))) inits init_run mark_run io_error sem
    Bridge.FrontendTable.wrapof_all Bridge.FrontendTable.wrapof_rn Bridge.FrontendTable.wrapof_q1
    (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names)
    (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) Bridge.FrontendTable.wrapof_A
    (@nil (external_function * extcall_sem)) (@nil (external_function * extcall_sem))
    (kt_adm (SemK.kt_of Bridge.SemKWrapOf.wrapof_h))
    (wr HelperExports.ExportWrapOfWrap.__884) (wr HelperExports.ExportWrapOfWrap._lean_ctor_get)
    (wr HelperExports.ExportWrapOfWrap._lean_unbox) KX KI KS FC EXT ASM INC INC H GET UNBOX TG C B RK).
Qed.

(** K21 AT THE SECOND TABLE AT CCOMP'S EXPORT: [lean_ccomp_runs_K] at wrapOf's field entry,
    the word 7, the runtime's table [record_table ..], the table [kt_of wrapof_hb] and [q1 =
    FrontendTable.wrapof_q1], under CompCert's injection of its external semantics.  The
    run form of [wrapof_export_sim_hb] ([SemKLean.lean_ccomp_runs_of_K]).  Every
    module list, helper relation and semantics; one program pair, one table. *)
Corollary wrapof_export_runs_hb inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_runs_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb)
    Bridge.FrontendTable.wrapof_q1.
Proof.
  intros EXT ASM.
  exact (Bridge.SemKLean.lean_ccomp_runs_of_K _ _ _ _ _ _ (wrapof_export_sim_hb inits init_run mark_run io_error sem EXT ASM)).
Qed.

(** SIMPLLOCALS AT ONE ENTRY OF THE TABLE: at globals [a] and [b] related as
    [match_program_defmap] relates the definitions of a program and of its SimplLocals output
    at one identifier, the entry of [SemK.ext_table] at [b] is the entry at [a] (an internal
    function stays internal with the same parameters, result type and calling convention, and
    [helper_ef] and [ext_fd] read only those).  Every linker context, identifier, name, rest
    of the table and pair of globals. *)
Lemma ext_entry_simpl {C: Type} {LC: Linking.Linker C} (ctx: C) (id: ident) n
    (t: list (ident * Clight.fundef)) (a b: option (globdef Clight.fundef type)) :
  option_rel (Linking.match_globdef (fun (_: C) (f tf: Clight.fundef) => SimplLocals.transf_fundef f = OK tf)
    (@eq type) ctx) a b ->
  match b with Some (Gfun (Internal f)) => (id, Bridge.CallsAdmitted.ext_fd (SemK.helper_ef n f) f) :: t | _ => t end =
  match a with Some (Gfun (Internal f)) => (id, Bridge.CallsAdmitted.ext_fd (SemK.helper_ef n f) f) :: t | _ => t end.
Proof.
  intros D. destruct D as [|g1 g2 G]; [reflexivity|].
  destruct G as [ctx' f1 f2 LO F | v1 v2 V]; [|reflexivity].
  cbv beta in F.
  destruct f1 as [f|ef tys ty cc]; monadInv F; [monadInv EQ|]; reflexivity.
Qed.

(** SIMPLLOCALS KEEPS THE TABLE OF HELPERS: if SimplLocals translates [p] to [p2], the table
    [SemK.ext_table p2 h] is [SemK.ext_table p h] ([ext_entry_simpl] at each entry of [h], at
    [match_program_defmap] of CompCert's [match_transf_program]).  Every program and table. *)
Lemma ext_table_simpl (p p2: Clight.program) h :
  SimplLocals.transf_program p = OK p2 -> SemK.ext_table p2 h = SemK.ext_table p h.
Proof.
  intros T. destruct (SimplLocalsproof.match_transf_program p p2 T) as [M _].
  induction h as [|[[id n] K] h IH]; [reflexivity|].
  cbn [SemK.ext_table]. rewrite IH.
  exact (ext_entry_simpl _ id n _ _ _ (Linking.match_program_defmap _ _ _ _ _ M id)).
Qed.

(** K13'S [q1] AT EVERY EXPORT: at SimplLocals' output [E2] of a program
    [p], [p] with the helpers of [ext_table E2 h] external is [p] with those of [ext_table p h]
    external ([ext_table_simpl]).  Every program and table; [wrapof_q1_simpl] and
    [callchain_q1_simpl] are its instances. *)
Lemma field_q1_simpl (p E2 : Clight.program) h : SimplLocals.transf_program p = OK E2 ->
  Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 h) p = Bridge.CallsAdmitted.ext_prog (SemK.ext_table p h) p.
Proof. intros T. rewrite (ext_table_simpl _ _ _ T). reflexivity. Qed.

(** K13'S [q1] IS FRONTENDTABLE'S [wrapof_q1]: at SimplLocals' output [E2] of ccomp's export of
    WrapOfWrap.c, the export with the helpers of [ext_table E2 wrapof_h] external is
    [FrontendTable.wrapof_q1] (the helpers of [ext_table] at the export itself;
    [ext_table_simpl]).  One program.  The instance of
    [field_q1_simpl]. *)
Lemma wrapof_q1_simpl E2 : SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 Bridge.SemKWrapOf.wrapof_h) HelperExports.ExportWrapOfWrap.prog =
  Bridge.FrontendTable.wrapof_q1.
Proof. intros T. unfold Bridge.FrontendTable.wrapof_q1. exact (field_q1_simpl _ _ _ T). Qed.

(** M6 DISCHARGED: CompCert's injection of its external semantics ([SetterInject.es_inject],
    [ec_mem_inject] with [ec_valid_block] at every name and signature) at
    [external_functions_sem] and [inline_assembly_sem], from CompCert's own
    [Events.external_functions_properties] and [Events.inline_assembly_properties] by
    [SetterInject.es_inject_of].  The two axioms are CompCert proof axioms
    (frontend/compiler-statement.txt) that its pass proofs and [Asm.semantics_determinate] use
    at every program; no other assumption.  Checked against log/trusted-compiled.txt.  CompCert's
    two semantics, every name and signature. *)
Lemma es_inject_compcert :
  Bridge.SetterInject.es_inject external_functions_sem /\ Bridge.SetterInject.es_inject inline_assembly_sem.
Proof.
  exact (conj (Bridge.SetterInject.es_inject_of _ Events.external_functions_properties)
    (Bridge.SetterInject.es_inject_of _ Events.inline_assembly_properties)).
Qed.

(** ** K10 at ccomp's export: three true externals, not the helper record

    K10 is the helper record [LeanRuntimeHelperContracts] at [external_functions_sem], ten
    fields, each a true external of the Lean runtime (LEAN_EXPORT in object.cpp or alloc.cpp,
    or mimalloc's [mi_malloc]) that has no body in ccomp's export, so no field is a theorem
    from a Clight body.  The five helpers [main] calls ([lean_box_uint32], [lean_alloc_ctor],
    [lean_ctor_set], [lean_ctor_get], [lean_unbox]) and their lean.h callees are proved from
    their bodies (HelperBodies.v, HelperCtor.v) in [SemKWrapOf.wrapof_internalized_ext]; the
    record enters only through [lean_alloc_ctor]'s body, which calls three true externals.
    HelperCtor.v's [alloc_ctor_externals] is those three fields:
    [lean_alloc_small_object_core] ([small_core_layout]), [lean_inc_heartbeat] and
    [mi_malloc] ([mi_malloc_layout]).  Each step is proved once, under the three fields, and
    its form under the record is a one-line corollary by [alloc_ctor_externals_of]:
    HelperCtor's [alloc_ctor_chain_ext] ([alloc_ctor_chain]), helper_exports.sh's
    Ctor<X>.[alloc_ctor_export_ext] ([alloc_ctor_export]), SemKWrapOf's
    [wrapof_internalized_ext] ([wrapof_internalized_K]), SemKLean's
    [wrapof_export_behaves_ext_K] ([wrapof_export_behaves_K]) and, here,
    [wrapof_export_behaves_narrow] ([wrapof_export_behaves_main]).
    - [alloc_ctor_externals_satisfiable]: the corollary of the joint witness
      WrapOfExport.[wrapof_route_satisfiable nil] (FrontendTable's [es_store nil]): one semantics
      with [extcall_properties] at every name and signature that meets the three fields together
      with the rest of [wrapof_route_premises nil] (non-vacuity of the premise, at the same
      witness as the route's other premises).
    - [wrapof_export_behaves_narrow]: [wrapof_export_behaves_main]'s conclusion with
      [alloc_ctor_externals external_functions_sem] (K38) for K10, so under three premises:
      K38, [Box BridgeWrapOf_FieldRunsOfRules] (K11) and the stock compilation equation
      [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (K15).  One program, every
      compilation [tp].  K38 is a runtime obligation, OPEN at [external_functions_sem]:
      SATISFIABLE ([alloc_ctor_externals_satisfiable]) and not a consequence of CompCert's
      [external_functions_properties] ([alloc_ctor_externals_not_of_properties], which proves
      that generic external-call properties do not imply K38; it does not refute K38 for the
      actual runtime).  K15 is OPEN (K15 AT WRAPOF, below).
      The seven fields it drops: [lean_dec_ref_cold], [lean_alloc_object],
      [lean_obj_once_cold] (two fields), [lean_io_result_show_error],
      [lean_internal_panic_unreachable] and [lean_internal_panic_out_of_memory].
    - [wrapof_export_behaves_main]: its corollary under the helper record (K10), K11 and
      K15. *)
From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events Smallstep
  Ctypes Cop Clight Clightdefs.
Require Bridge.WrapOfExport.
Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperAlloc Bridge.HelperCtor.
Import HelperExports.HelperExports HelperExports.ExportWrapOfWrap HelperExports.CheckWrapOfWrap.
Local Open Scope string_scope.

(** NON-VACUITY: a concrete semantics with CompCert's [extcall_properties] at every name and
    signature that meets the three fields, read off the joint witness
    WrapOfExport.[wrapof_route_satisfiable] at [inits := nil] (FrontendTable's [es_store nil],
    which also meets the other five conjuncts of [wrapof_route_premises nil]): one witness for
    K38 and the route's other runtime premises. *)
Theorem alloc_ctor_externals_satisfiable:
  exists ES : String.string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (ES name sg) sg) /\ alloc_ctor_externals ES.
Proof.
  destruct (Bridge.WrapOfExport.wrapof_route_satisfiable nil (Forall_nil _))
    as (ES & P & _ & _ & _ & _ & _ & K).
  exists ES. exact (conj P K).
Qed.

(** K38 AT [external_functions_sem].  CompCert declares
    [external_functions_sem] as a Parameter (common/Events.v) and states one axiom about it,
    [external_functions_properties : forall id sg, extcall_properties (external_functions_sem id
    sg) sg].  K38 does not follow from that axiom, and no field of it does: each of K38's three
    fields says the family HAS an outcome at stated arguments ([lean_alloc_small_object_core] at
    every small size and freshly allocated block, [lean_inc_heartbeat] at every memory,
    [mi_malloc] at every size of at least [lean_object_size]), while [extcall_properties] only
    constrains outcomes that exist.  The empty family [SetterInject.es_none] has
    [extcall_properties] at every name and signature ([SetterInject.es_none_properties]) and no
    outcome at all, so each field fails there ([alloc_ctor_externals_fields_none], at concrete
    arguments: [Mem.empty], size 16, the empty global environment) and so does K38
    ([alloc_ctor_externals_not_of_properties]: it proves that generic external-call properties
    do not imply K38; it does not refute K38 for the actual runtime).  So the premise over a
    family [ES] stays
    [alloc_ctor_externals ES] (each field is used by [lean_alloc_ctor]'s body, and none follows
    from [extcall_properties]), used at [ES := external_functions_sem] by
    [wrapof_export_behaves_narrow]; its non-vacuity is [alloc_ctor_externals_satisfiable] above
    (the joint witness [es_store nil], WrapOfExport.[wrapof_route_satisfiable]).  K38 stays OPEN at [external_functions_sem]: it is a property of the
    runtime ccomp's export is linked with, not a consequence of CompCert's semantics. *)

(** [small_core_layout] fails at [SetterInject.es_none]: at [Mem.empty], size 16 and the empty
    global environment the allocation and the three stores succeed, and [es_none] has no
    outcome. *)
Lemma small_core_layout_none :
  ~ Bridge.LeanRuntimeHelpers.small_core_layout Bridge.SetterInject.es_none.
Proof.
  intros H.
  assert (SZ: size_chunk Mptr = 8) by reflexivity.
  assert (AL: align_chunk Mptr = 8) by reflexivity.
  assert (OK: Bridge.LeanRuntimeHelpers.small_object_size_ok (Int.repr 16) = true) by reflexivity.
  assert (U: Ptrofs.unsigned (Ptrofs.of_intu (Int.repr 16)) = 16) by reflexivity.
  destruct (Mem.alloc Mem.empty (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu (Int.repr 16))))
    as [m1 b] eqn:A.
  assert (V: forall chunk ofs, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= 16 ->
            (align_chunk chunk | ofs) -> Mem.valid_access m1 chunk b ofs Writable).
  { intros chunk ofs L Hh D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact L | rewrite U; exact Hh | exact D]. }
  destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu (Int.repr 16))))
    as [m2 S1].
  { apply V; [lia | lia | rewrite AL, SZ; exists (-1); reflexivity]. }
  destruct (Mem.valid_access_store m2 Mint64 b 0 (Vlong Int64.zero)) as [m3 S2].
  { eapply Mem.store_valid_access_1; [exact S1|].
    apply V; [lia | cbn; lia | apply Z.divide_0_r]. }
  destruct (Mem.valid_access_store m3 Mint16unsigned b lean_header_word_offset (Vint (Int.repr 16)))
    as [m4 S3].
  { eapply Mem.store_valid_access_1; [exact S2|].
    eapply Mem.store_valid_access_1; [exact S1|].
    unfold lean_header_word_offset. apply V; [lia | cbn; lia | exists 2; reflexivity]. }
  exact (H (@Genv.to_senv unit unit (@Genv.empty_genv unit unit nil)) (Int.repr 16)
    Mem.empty m1 b m2 m3 m4 OK A S1 S2 S3).
Qed.

(** [mi_malloc_layout] fails at [SetterInject.es_none]: at [Mem.empty], size 16 and the empty
    global environment the allocation and the size store succeed, and [es_none] has no
    outcome. *)
Lemma mi_malloc_layout_none :
  ~ Bridge.LeanRuntimeHelpers.mi_malloc_layout Bridge.SetterInject.es_none.
Proof.
  intros H.
  assert (SZ: size_chunk Mptr = 8) by reflexivity.
  assert (AL: align_chunk Mptr = 8) by reflexivity.
  assert (U: Ptrofs.unsigned (Ptrofs.of_int64 (Int64.repr 16)) = 16) by reflexivity.
  assert (LE: lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 (Int64.repr 16)))
    by (rewrite U; unfold lean_object_size; lia).
  destruct (Mem.alloc Mem.empty (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 (Int64.repr 16))))
    as [m1 b] eqn:A.
  destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr)
    (Vptrofs (Ptrofs.of_int64 (Int64.repr 16)))) as [m2 S1].
  { apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | lia | rewrite U; lia
      | rewrite AL, SZ; exists (-1); reflexivity]. }
  destruct (H (@Genv.to_senv unit unit (@Genv.empty_genv unit unit nil)) (Int64.repr 16)
    Mem.empty m1 b m2 LE A S1) as (w & m3 & _ & F).
  exact F.
Qed.

(** None of K38's three fields holds at the empty family [SetterInject.es_none], which has
    CompCert's [extcall_properties] at every name and signature. *)
Theorem alloc_ctor_externals_fields_none :
  (forall name sg, extcall_properties (Bridge.SetterInject.es_none name sg) sg) /\
  ~ Bridge.LeanRuntimeHelpers.small_core_layout Bridge.SetterInject.es_none /\
  ~ (forall ge m, Bridge.SetterInject.es_none "lean_inc_heartbeat"%string
       Bridge.LeanRuntimeContracts.sig_void ge nil m E0 Vundef m) /\
  ~ Bridge.LeanRuntimeHelpers.mi_malloc_layout Bridge.SetterInject.es_none.
Proof.
  split; [exact Bridge.SetterInject.es_none_properties|].
  split; [exact small_core_layout_none|].
  split; [|exact mi_malloc_layout_none].
  intros H. exact (H (@Genv.to_senv unit unit (@Genv.empty_genv unit unit nil)) Mem.empty).
Qed.

(** K38 does not follow from CompCert's [extcall_properties]: a family with them at every name
    and signature fails it ([SetterInject.es_none]).  With [alloc_ctor_externals_satisfiable]:
    K38 is independent of [external_functions_properties].  The theorem proves that generic
    external-call properties do not imply K38; it does not refute K38 for the actual
    runtime. *)
Theorem alloc_ctor_externals_not_of_properties :
  exists ES : String.string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (ES name sg) sg) /\ ~ alloc_ctor_externals ES.
Proof.
  exists Bridge.SetterInject.es_none.
  destruct alloc_ctor_externals_fields_none as (P & _ & HB & _).
  split; [exact P|]. intros (_ & H & _). exact (HB H).
Qed.

(** K15 AT WRAPOF.  The stock compilation equation
    [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp], a premise of
    [wrapof_export_behaves_narrow] and [wrapof_export_behaves_main] at every [tp], stays OPEN,
    and no Rocq proof can show it: CompCert's [Compiler.transf_clight_program] runs Allocation,
    whose solver [Allocation.DS] is sealed, and a model of the solver's signature that finds no
    solution makes Allocation answer [Error] at every program with an internal function
    (certify/params/TransparentTest.v); the export has internal functions.  The equation
    is a fact about ccomp's output, which Rocq does not compute.  CERT's [AsmBridge.stock_correct]
    (certify/params/AsmBridge.v) does not discharge it: for every Clight program [p] it takes
    two premises, the ABI agreement [Archi.win64 = PARAMS.win64] and Make(PARAMS)'s equation
    [CA.M.Compiler.transf_clight_program p = OK tp], and gives [forward_simulation
    (Clight.semantics1 p) (Asm.semantics tp)]; at [PARAMS := Stock] ([stock_correct_at_stock])
    the first premise is [eq_refl] and Make(Stock)'s equation remains.  Nothing constructs the
    stock equation or Make(Stock)'s at the export.  Make(P)'s equation at the export is proved
    at ONE instance: CERT's [WrapOfRowC.e30_at_rowC] (certify/params/at/WrapOfRowC.v)
    proves [RowC.Compiler.transf_clight_program ExportWrapOfWrap.prog = OK asm13] for the
    WrapOf row, at the release row's [Endpoint_WrapOf.RowC] (P := Row, the Parameters ccomp
    records at that compilation; one assembly program [RowVal_WrapOf.asm13]); CERT's
    [RowCClight_Certify2_classify.clight_asm_eq] proves Make(Row)'s equation at one other
    program, the row Certify2_classify.  A functor application makes new constants, so an
    equation at one instance does not typecheck at another: [e30_at_rowC] is neither the stock
    equation nor Make(Stock)'s, nor the equation at any other application of [BackAt].  The route used here ([SemK.route_K]) reads the stock
    equation through [ClightBackendSemantics.back_correct] at SimplLocals' output, not through a
    simulation from [Clight.semantics1 p], so [stock_correct]'s conclusion does not replace K15
    without a Make(P) form of that route.  The export route consumes the stock
    compiler equation ([wrapof_export_behaves_narrow]).  The route has a form with no compiler equation:
    [SemK.route_back] takes the backend simulation [forward_simulation (Clight.semantics2 E2)
    (Asm.semantics tp)] at SimplLocals' output, and [wrapof_export_behaves_back] (below) is
    [wrapof_export_behaves_narrow] with that premise in place of K15; the narrow theorem is its
    corollary at the stock equation.  The Make(P) form of the route is compose/SemKAt.v's
    [route_K_at] ([route_back] at [BackAt.back_correct_at], the backend form of
    [stock_correct]), and its [wrapof_export_behaves_narrow_at] is [wrapof_export_behaves_back]
    there: K15 becomes the two agreements ([eq_refl] at [Stock], BackAt.v's
    [agreement_at_stock]) and Make(P)'s equation at the export, at the [BackAt] instance passed
    in (SemKAt applies no backend functor of its own).  At [BackRowWrapOf] (P := Row,
    instance [Endpoint_WrapOf.RowC]) compose/SemKRowC_WrapOf.v's [export_behaves_rowC_on] takes the
    equation from [e30_at_rowC] and keeps K48, [Box] and the two agreements as
    premises: the equation is discharged for the WrapOf row at RowC, at [asm13] only.  The
    separate instance [StockSemKAt] (P := Stock, [StockWrapOf.M]) takes Make(Stock)'s
    equation as a premise, and the stock equation (K15) stays OPEN. *)

(** K13 AT CCOMP'S EXPORT FROM A BACKEND SIMULATION UNDER K48:
    [wrapof_export_behaves_back]'s statement with K48 ([alloc_ctor_externals_on
    external_functions_sem]: the three true externals inside [lean_alloc_ctor]'s body with
    [mi_malloc] only at the sizes [mi_malloc_size_ok] accepts, the sizes the body passes it) in
    place of K38 ([alloc_ctor_externals external_functions_sem], [mi_malloc] at every size from
    [lean_object_size] up): SemKLean's [wrapof_export_behaves_on_back], its (c) premise at K13's
    [q1] by [wrapof_q1_simpl] and the run form of the composed simulation [wrapof_export_sim_K]
    at [es_inject_compcert].  K48 is SATISFIABLE at a semantics with [extcall_properties] at
    every name and signature (AllocModel.v's [alloc_ctor_externals_on_satisfiable]).
    One program, every assembly program meeting the premise. *)
Theorem wrapof_export_behaves_back_on :
  alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, (forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
    Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F tp B.
  assert (Hs : exists E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2).
  { destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [E2|msg] eqn:T;
      [exists E2; reflexivity|vm_compute in T; discriminate T]. }
  destruct Hs as [E2 T].
  refine (Bridge.SemKLean.wrapof_export_behaves_on_back nil Bridge.LeanRuntimeHelpers.init_box0
    Bridge.LeanRuntimeHelpers.mark_scalar (fun _ _ => False) external_functions_sem R3 F E2 T _ tp (B E2 T)).
  rewrite (wrapof_q1_simpl E2 T).
  exact (Bridge.SemKLean.lean_ccomp_runs_of_K _ _ _ _ _ _
    (wrapof_export_sim_K nil Bridge.LeanRuntimeHelpers.init_box0 Bridge.LeanRuntimeHelpers.mark_scalar
      (fun _ _ => False) external_functions_sem (proj1 es_inject_compcert) (proj2 es_inject_compcert))).
Qed.

(** K13 AT CCOMP'S EXPORT FROM A BACKEND SIMULATION:
    [wrapof_export_behaves_narrow]'s statement with the simulation of SimplLocals' output of the
    export by [tp] ([forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)] at every [E2]
    that SimplLocals gives) in place of the stock compilation equation: SemKLean's
    [wrapof_export_behaves_ext_back], its (c) premise at K13's [q1] by [wrapof_q1_simpl] and the
    run form of the composed simulation [wrapof_export_sim_K] (K4 at ccomp's export) at
    [es_inject_compcert].  [wrapof_export_behaves_narrow] is its corollary at CompCert's
    compiler ([ClightBackendSemantics.back_correct]); a backend simulation at Make(P)'s compiler
    ([BackAt.back_correct_at]) meets the same premise, and compose/SemKAt.v's
    [wrapof_export_behaves_narrow_at] composes it; compose/SemKRowC_WrapOf.v's
    [export_behaves_rowC_on] is its K48 form at [asm13] with [BackRowWrapOf.back_correct_at] at
    CERT's [e30_at_rowC] (the WrapOf row, instance [Endpoint_WrapOf.RowC]).
    It is the corollary of [wrapof_export_behaves_back_on] above
    at [alloc_ctor_externals_on_of].
    One program, every assembly program meeting the premise. *)
Theorem wrapof_export_behaves_back :
  alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, (forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
    Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3. exact (wrapof_export_behaves_back_on (alloc_ctor_externals_on_of _ R3)).
Qed.

(** K13 AT CCOMP'S EXPORT WITH THE THREE FIELDS FOR K10: SemKLean's [wrapof_export_behaves_ext_K]
    at SimplLocals' output [E2] of the export (computed), its (c) premise at K13's [q1] by
    [wrapof_q1_simpl] and the run form ([SemKLean.lean_ccomp_runs_of_K]) of the composed
    simulation [wrapof_export_sim_K] (K4 at ccomp's export) at
    [es_inject_compcert] (M6 discharged).  Under
    three premises, [alloc_ctor_externals external_functions_sem] (K38: an explicit runtime
    obligation, OPEN, SATISFIABLE by [alloc_ctor_externals_satisfiable] and independent of
    CompCert's [external_functions_properties] by [alloc_ctor_externals_not_of_properties],
    which proves that generic external-call properties do not imply K38; it does not refute
    K38 for the actual runtime),
    [Box BridgeWrapOf_FieldRunsOfRules] (K11) and the stock compilation equation
    [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (K15, OPEN: K15 AT WRAPOF),
    the assembly [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.  The
    record parameters of [record_table ..] do not occur in the statement and are [init_box0],
    [mark_scalar] and the empty [io_error] in the proof.  One program, every compilation of
    it.  The corollary of [wrapof_export_behaves_back] at CompCert's compiler
    ([ClightBackendSemantics.back_correct] at the stock equation). *)
Corollary wrapof_export_behaves_narrow :
  alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F tp Cc.
  exact (wrapof_export_behaves_back R3 F tp
    (fun E2 T => Bridge.ClightBackendSemantics.back_correct HelperExports.ExportWrapOfWrap.prog E2 tp T Cc)).
Qed.

(** K13 COMPOSED AT CCOMP'S EXPORT: [wrapof_export_behaves_narrow] under the helper record
    ([HelperCtor.alloc_ctor_externals_of]): SemKLean's [wrapof_export_behaves_K] at SimplLocals'
    output [E2] of the export, its (c) premise at K13's [q1] by [wrapof_q1_simpl] and
    [wrapof_export_runs_K] (the main call by [SemKMain.wrapof_main_runs_K]) at
    [es_inject_compcert] (M6 discharged).  Under three premises, the helper record at
    [external_functions_sem] (K10), [Box BridgeWrapOf_FieldRunsOfRules] (K11) and the stock
    compilation equation [Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp] (K15),
    the assembly [tp] behaves as [Terminates E0 (Int.repr 7)] and has no other behaviour.
    Every helper relation.  One program, every compilation of it. *)
Theorem wrapof_export_behaves_main init_run mark_run io_error :
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box L.BridgeWrapOf_FieldRunsOfRules ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros Rh. exact (wrapof_export_behaves_narrow (alloc_ctor_externals_of _ _ _ _ Rh)).
Qed.

(** ** K4 at the translation, at two tables

    K4 (PREMISES), SemKLean's [lean_ccomp_K]: the simulation from the translation [cq] in
    [sem_K (kt_lean T (Clight.globalenv cq))] to [q1] in [sem_K KT].  At [q1 = cq] it is a
    theorem at every program that passes SemKFront's two checks and every table meeting
    [kt_external], [kt_inject] and [field_contracts] ([SemKFront.field_ccomp_K]); below, its
    instance at wrapOf's field entry, every word, at the two tables of this file.  At [q1] =
    ccomp's export ([FrontendTable.wrapof_q1]) the simulation form is proved:
    every link of the chain is a [lean_forward_simulation] at every program pair and
    table meeting its premises (the table change [SemKFront.field_sim_K], [SemKChain.cenv_sim_K]
    and [checked_sim_K] inside [chain_head_sim_K], [SemKLinks.norm_sim_K] (Skip with
    [Skip.measure], [temps_sim_K]), [SemKMain.field_call_sim_K] (a [nat] index),
    [SemKLinks.check_tags_sim_K] ([tags_sim_K], then [norm_sim_K]) and
    [SemKRename.check_rn_sim_silent] at a silent table), and LeanSim's [lean_compose] composes
    them: [field_export_sim_KT] above at every field entry of the same shape and every table
    meeting the four properties, [wrapof_export_sim_K] and [wrapof_export_sim_hb] at ccomp's
    export, and [wrapof_export_ccomp_K] below, both tables together.  The run form K21
    ([SemKLean.lean_ccomp_runs_K], which [lean_asm_behaves_K] takes) is their corollary
    ([wrapof_export_runs_K], [field_export_runs_KT]), and [wrapof_export_behaves_narrow]'s run
    premise is discharged through [wrapof_export_sim_K]. *)

(** ONE PROGRAM PER WORD, TWO TABLES (K4 at [q1 = cq], wrapOf's field entry): at every word [x],
    module list, helper relation and semantics and every translation [cq] of the entry at [x],
    SemKLean's [lean_ccomp_K] holds with [q1 = cq] at WrapOfWrap's table [kt_of wrapof_h] and
    at the second table [kt_of SemKWrapOf.wrapof_hb]: SemKFront's [field_ccomp_K] at the table
    properties of [wrapof_table_props] and [field_export_runs_hb_nv], the checks by
    [SemKRename.wrapof_bridge] and the evaluation of [globdef_not_volatile], and M6 by
    [es_inject_compcert] (CompCert's two proof axioms, so checked against
    log/trusted-compiled.txt).  No premise but the translation equation.  The translation
    against itself with the table changed, not ccomp's export; [wrapof_field_ccomp_K_nv]: the
    translation exists at the word 7. *)
Theorem wrapof_field_ccomp_K x inits init_run mark_run io_error sem cq :
  program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq ->
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) cq /\
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x) (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) cq.
Proof.
  intros Q. destruct es_inject_compcert as [EXT ASM].
  pose proof (Bridge.SemKRename.wrapof_bridge x cq Q) as B.
  assert (NV : forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true).
  { destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
    cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity. }
  destruct wrapof_table_props as (KX & KI & _ & FC).
  destruct field_export_runs_hb_nv as (KXb & KIb & _ & FCb & _).
  exact (conj
    (Bridge.SemKFront.field_ccomp_K _ _ _ _ inits init_run mark_run io_error sem cq KX KI FC EXT ASM Q B NV)
    (Bridge.SemKFront.field_ccomp_K _ _ _ _ inits init_run mark_run io_error sem cq KXb KIb FCb EXT ASM Q B NV)).
Qed.

(** ONE PROGRAM, THE WORD 7: NON-VACUITY of [wrapof_field_ccomp_K]'s translation equation.  The
    translation of wrapOf's field entry at the word 7 exists ([SemKRename.wrapof7_exists]), and
    at it both simulations of [wrapof_field_ccomp_K] hold.  Every module list, helper relation
    and semantics. *)
Corollary wrapof_field_ccomp_K_nv inits init_run mark_run io_error sem :
  exists cq, program_of_lean wf7 = OK cq /\
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) cq /\
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) cq.
Proof.
  destruct Bridge.SemKRename.wrapof7_exists as [cq Q]. exists cq. split; [exact Q |].
  exact (wrapof_field_ccomp_K _ inits init_run mark_run io_error sem cq Q).
Qed.

(** ** K4 at ccomp's export, at two tables

    K4 (PREMISES), SemKLean's [lean_ccomp_K], at [q1] = ccomp's export of WrapOfWrap.c with the
    five helpers external ([FrontendTable.wrapof_q1]): at each translation [cq] of wrapOf's
    field entry at the word 7, ONE composed [lean_forward_simulation] from [cq] in [sem_K
    (kt_lean (record_table ..) (Clight.globalenv cq))] (its initial state) to [wrapof_q1] in
    [sem_K KT] (its final state), at the two tables [kt_of wrapof_h] and [kt_of wrapof_hb].
    M6 by [es_inject_compcert] (CompCert's two proof axioms, so checked against
    log/trusted-compiled.txt).  The links hold at every program pair and table meeting their
    premises; the composition is at ccomp's export, one program pair. *)

(** ONE PROGRAM, TWO TABLES (K4 at ccomp's export): at every module list, helper relation and
    semantics, SemKLean's [lean_ccomp_K] holds at wrapOf's field entry, the word 7, the
    runtime's table [record_table ..] and [q1 = FrontendTable.wrapof_q1] at WrapOfWrap's table
    [kt_of wrapof_h] and at the second table [kt_of SemKWrapOf.wrapof_hb]: [wrapof_export_sim_K]
    and [wrapof_export_sim_hb] at [es_inject_compcert].  No premise.  ccomp's export, not the
    translation against itself; [wrapof_export_ccomp_K_nv]: the translation exists. *)
Theorem wrapof_export_ccomp_K inits init_run mark_run io_error sem :
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_h)
    Bridge.FrontendTable.wrapof_q1 /\
  Bridge.SemKLean.lean_ccomp_K L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain (Bridge.Expr.uint32_to_lean (Int.repr 7)))
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb)
    Bridge.FrontendTable.wrapof_q1.
Proof.
  destruct es_inject_compcert as [EXT ASM].
  exact (conj (wrapof_export_sim_K inits init_run mark_run io_error sem EXT ASM)
    (wrapof_export_sim_hb inits init_run mark_run io_error sem EXT ASM)).
Qed.

(** ONE PROGRAM, THE WORD 7: NON-VACUITY of [wrapof_export_ccomp_K]: the translation of
    wrapOf's field entry at the word 7 exists ([SemKRename.wrapof7_exists]), and from it both
    simulations to ccomp's export hold.  Every module list, helper relation and semantics. *)
Corollary wrapof_export_ccomp_K_nv inits init_run mark_run io_error sem :
  exists cq, program_of_lean wf7 = OK cq /\
  lean_forward_simulation
    (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (Globalenvs.Genv.to_senv (Clight.globalenv cq))) function_entry1 cq)
    (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_h) function_entry1 Bridge.FrontendTable.wrapof_q1) /\
  lean_forward_simulation
    (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
      (Globalenvs.Genv.to_senv (Clight.globalenv cq))) function_entry1 cq)
    (SemK.sem_K (SemK.kt_of Bridge.SemKWrapOf.wrapof_hb) function_entry1 Bridge.FrontendTable.wrapof_q1).
Proof.
  destruct Bridge.SemKRename.wrapof7_exists as [cq Q]. exists cq.
  destruct (wrapof_export_ccomp_K inits init_run mark_run io_error sem) as [K1 K2].
  exact (conj Q (conj (K1 cq Q) (K2 cq Q))).
Qed.

(** * K4 and K21 at ccomp's export of CallChainWrap.c

    The second program pair at [field_export_sim_KT]: CallChain's field entry at the byte 7
    against ccomp's export of CallChainWrap.c ([HelperExports.ExportCallChainWrap.prog], main
    [lean_unbox (lean_ctor_get (top 7, 0))]) with the four helpers [lean_alloc_ctor],
    [lean_ctor_set], [lean_ctor_get] and [lean_unbox] external ([CallChainTable.callchain_q1_K]),
    at the table [kt_of SemKCallChain.callchain_h].  One program pair, one table. *)

Local Abbreviation cr := (FrontendCompare.export_renaming Bridge.NamesCallChainWrap.names).
Local Abbreviation CC_input := Bridge.CallChainImport.BridgeCallChain_callChainInput.
Local Abbreviation CC_main := Bridge.CallChainImport.BridgeCallChain_topFieldMain.
Local Abbreviation CC_x7 := (L.UInt8_ofNat (Lean.Nat_of_N 7%N)).
Local Abbreviation cc7 := (LZero CC_input L.BridgeShortPath_entryIdentifier (CC_main CC_x7)).

(** The renamed export of CallChainWrap.c without tags [CallChainTable.callchain_rn_K] passes
    [bridge_check] at [kt_adm (kt_of callchain_h)]: every function reachable from its [main]
    ([main], [top], [mid], [leaf], lean.h's [lean_box]) is in the fragment and calls only global
    functions, and the four helpers it reaches are externals with a contract in [kt_of
    callchain_h].  By evaluation.  One program. *)
Lemma callchain_rn_bridge :
  bridge_check Bridge.CallChainTable.callchain_rn_K (kt_adm (SemK.kt_of Bridge.SemKCallChain.callchain_h)) = true.
Proof. vm_compute. reflexivity. Qed.

(** NON-VACUITY OF [field_export_sim_KT]'S PROGRAM PREMISES AT CCOMP'S EXPORT OF CALLCHAINWRAP.C:
    at CallChain's field entry at the byte 7, [e = CallChainTable.callchain_all_K], [q0 =
    callchain_rn_K], [q1 = callchain_q1_K], [mt = m = export_pairs names], [A = callchain_A], no row
    ([rows = mrows = nil]: the two externals of [A] have contracts in [kt_of callchain_h]),
    [R = kt_adm (kt_of callchain_h)] and the export's [__884], [lean_ctor_get] and [lean_unbox]
    renamed, every premise other than the two [es_inject] and the four table properties holds,
    together: [SemKRename.callchain_bridge] and the evaluation of [globdef_not_volatile],
    [SemKChain.callchain_reach_builtins], the computed [CallChainTable.callchain_chain_adm_K] and
    [callchain_rename_checks_K], [SemKMain.callchain_main_check], [callchain_get_K] and
    [callchain_unbox_K], [callchain_rn_bridge] and [kt_adm_kt].  ccomp's export, not the
    translation against itself.  One program pair. *)
Lemma callchain_export_runs_K_nv :
  (forall ef, In ef Bridge.CallChainTable.callchain_A -> SemK.kt_of Bridge.SemKCallChain.callchain_h ef = None ->
     In ef (map fst (@nil (external_function * extcall_sem)))) /\
  (forall cq, program_of_lean cc7 = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKCallChain.callchain_h) (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b Bridge.CallChainTable.callchain_A FrontendCompare.globdef_b cq
      Bridge.CallChainTable.callchain_all_K = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq Bridge.CallChainTable.callchain_all_K)
      (TransportCheck.mid (TransportCheck.with_types cq Bridge.CallChainTable.callchain_all_K) Bridge.CallChainTable.callchain_all_K))
      (@nil (external_function * extcall_sem)) /\
    Bridge.FieldMain.field_call_adm_b Bridge.CallChainTable.callchain_A FrontendCompare.globdef_b
      (cr HelperExports.ExportCallChainWrap.__884) (cr HelperExports.ExportCallChainWrap._lean_ctor_get)
      (cr HelperExports.ExportCallChainWrap._lean_unbox)
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.CallChainTable.callchain_all_K)
        Bridge.CallChainTable.callchain_all_K) Bridge.CallChainTable.callchain_all_K &&
    Bridge.SemKMain.kt_none_b (SemK.kt_of Bridge.SemKCallChain.callchain_h)
      (Bridge.SemKMain.prog_builtins
        (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.CallChainTable.callchain_all_K)
          Bridge.CallChainTable.callchain_all_K)) = true /\
    Forall (Transport.row_ok
      (TransportCheck.main_swap (TransportCheck.with_types cq Bridge.CallChainTable.callchain_all_K)
        Bridge.CallChainTable.callchain_all_K)
      Bridge.CallChainTable.callchain_all_K) (@nil (external_function * extcall_sem))) /\
  Bridge.SemKMain.get_ext_K (SemK.kt_of Bridge.SemKCallChain.callchain_h) (Clight.globalenv Bridge.CallChainTable.callchain_all_K)
    (cr HelperExports.ExportCallChainWrap._lean_ctor_get) (cr HelperExports.ExportCallChainWrap.__884) /\
  Bridge.SemKMain.unbox_ext_K (SemK.kt_of Bridge.SemKCallChain.callchain_h) (Clight.globalenv Bridge.CallChainTable.callchain_all_K)
    (cr HelperExports.ExportCallChainWrap._lean_unbox) (cr HelperExports.ExportCallChainWrap.__884) /\
  Tags.check_tags (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names) Bridge.CallChainTable.callchain_all_K
    Bridge.CallChainTable.callchain_rn_K = true /\
  Globals.check_rn (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names) Bridge.CallChainTable.callchain_rn_K
    Bridge.CallChainTable.callchain_q1_K = true /\
  bridge_check Bridge.CallChainTable.callchain_rn_K (kt_adm (SemK.kt_of Bridge.SemKCallChain.callchain_h)) = true /\
  (forall ef tys ty cc, kt_adm (SemK.kt_of Bridge.SemKCallChain.callchain_h) ef tys ty cc = true ->
     SemK.kt_of Bridge.SemKCallChain.callchain_h ef <> None).
Proof.
  refine (conj _ (conj _ (conj Bridge.SemKMain.callchain_get_K (conj Bridge.SemKMain.callchain_unbox_K
    (conj (proj1 Bridge.CallChainTable.callchain_rename_checks_K)
    (conj (proj1 (proj2 Bridge.CallChainTable.callchain_rename_checks_K))
    (conj callchain_rn_bridge (kt_adm_kt _)))))))).
  - intros ef I N. unfold Bridge.CallChainTable.callchain_A in I.
    destruct I as [<- | [<- | []]]; discriminate N.
  - intros cq Q.
    pose proof (Bridge.SemKMain.callchain_main_check cq Q) as MC. unfold Bridge.CallChainTable.callchain_swap_K in MC.
    refine (conj (Bridge.SemKRename.callchain_bridge _ cq Q) (conj _ (conj _
      (conj (Bridge.CallChainTable.callchain_chain_adm_K cq Q) (conj (@Forall_nil _ _) (conj MC (@Forall_nil _ _))))))).
    + destruct (program_of_lean_fields _ cq Q) as (_ & D & _).
      cbn [AST.prog_defs Ctypes.program_of_program] in D. rewrite D.
      with_strategy transparent [Archi.ptr64] lazy. reflexivity.
    + rewrite (Bridge.SemKChain.callchain_reach_builtins _ cq Q). reflexivity.
Qed.

(** NON-VACUITY OF [field_export_sim_KT]'S TABLE PREMISES AT [kt_of callchain_h]: CallChainWrap's
    table has no contract outside [EF_external] ([SemKFront.kt_of_external]), and its contracts
    inject ([SemKCallChain.callchain_inject]), have the empty trace ([SemKRename.callchain_silent])
    and include the three of [SemKFront.field_contracts] ([SemKFront.callchain_field_contracts]),
    each the family's lemma at [field_h] at CallChainWrap's identifiers.  One table. *)
Lemma callchain_table_props :
  Bridge.SemKFront.kt_external (SemK.kt_of Bridge.SemKCallChain.callchain_h) /\
  Bridge.SemKWrapOf.kt_inject (SemK.kt_of Bridge.SemKCallChain.callchain_h) /\
  kt_silent (SemK.kt_of Bridge.SemKCallChain.callchain_h) /\
  Bridge.SemKFront.field_contracts (SemK.kt_of Bridge.SemKCallChain.callchain_h).
Proof.
  exact (conj (Bridge.SemKFront.kt_of_external _) (conj Bridge.SemKCallChain.callchain_inject
    (conj Bridge.SemKRename.callchain_silent Bridge.SemKFront.callchain_field_contracts))).
Qed.

(** K4 AT CCOMP'S EXPORT OF CALLCHAINWRAP.C: SemKLean's [lean_ccomp_K] at
    CallChain's field entry, the byte 7, the runtime's table [record_table ..], CallChainWrap's
    table [kt_of callchain_h] and [q1 = CallChainTable.callchain_q1_K] (ccomp's export of
    CallChainWrap.c with the four helpers external), under CompCert's injection of its external
    semantics: at each translation [cq], ONE forward simulation from [cq]'s initial state to
    [callchain_q1_K]'s final state, [field_export_sim_KT] at [callchain_table_props] and
    [callchain_export_runs_K_nv].  Every module list, helper relation and semantics; one program
    pair, one table. *)
Theorem callchain_export_sim_K inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_K CC_input L.BridgeShortPath_entryIdentifier (CC_main CC_x7)
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKCallChain.callchain_h)
    Bridge.CallChainTable.callchain_q1_K.
Proof.
  intros EXT ASM.
  destruct callchain_table_props as (KX & KI & KS & FC).
  destruct callchain_export_runs_K_nv as (INC & H & GET & UNBOX & TG & C & B & RK).
  exact (field_export_sim_KT (SemK.kt_of Bridge.SemKCallChain.callchain_h) CC_input L.BridgeShortPath_entryIdentifier
    (CC_main CC_x7) inits init_run mark_run io_error sem
    Bridge.CallChainTable.callchain_all_K Bridge.CallChainTable.callchain_rn_K Bridge.CallChainTable.callchain_q1_K
    (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names)
    (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names) Bridge.CallChainTable.callchain_A
    (@nil (external_function * extcall_sem)) (@nil (external_function * extcall_sem))
    (kt_adm (SemK.kt_of Bridge.SemKCallChain.callchain_h))
    (cr HelperExports.ExportCallChainWrap.__884) (cr HelperExports.ExportCallChainWrap._lean_ctor_get)
    (cr HelperExports.ExportCallChainWrap._lean_unbox)
    KX KI KS FC EXT ASM INC INC H GET UNBOX TG C B RK).
Qed.

(** K21 AT CCOMP'S EXPORT OF CALLCHAINWRAP.C: [lean_ccomp_runs_K] at CallChain's field entry, the
    byte 7, [record_table ..], [kt_of callchain_h] and [q1 = CallChainTable.callchain_q1_K], under
    CompCert's injection of its external semantics: the run form of [callchain_export_sim_K]
    ([SemKLean.lean_ccomp_runs_of_K]).  Every module list, helper relation and semantics; one
    program pair, one table. *)
Corollary callchain_export_runs_K inits init_run mark_run io_error sem :
  Bridge.SetterInject.es_inject external_functions_sem -> Bridge.SetterInject.es_inject inline_assembly_sem ->
  Bridge.SemKLean.lean_ccomp_runs_K CC_input L.BridgeShortPath_entryIdentifier (CC_main CC_x7)
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKCallChain.callchain_h)
    Bridge.CallChainTable.callchain_q1_K.
Proof.
  intros EXT ASM.
  exact (Bridge.SemKLean.lean_ccomp_runs_of_K _ _ _ _ _ _
    (callchain_export_sim_K inits init_run mark_run io_error sem EXT ASM)).
Qed.

(** K4 AT CCOMP'S EXPORT OF CALLCHAINWRAP.C WITH NO PREMISE: [callchain_export_sim_K] at
    [es_inject_compcert] (M6 discharged by CompCert's two proof axioms, so checked against
    log/trusted-compiled.txt).  Every module list, helper relation and semantics; one program
    pair, one table. *)
Corollary callchain_export_ccomp_K inits init_run mark_run io_error sem :
  Bridge.SemKLean.lean_ccomp_K CC_input L.BridgeShortPath_entryIdentifier (CC_main CC_x7)
    (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) (SemK.kt_of Bridge.SemKCallChain.callchain_h)
    Bridge.CallChainTable.callchain_q1_K.
Proof.
  destruct es_inject_compcert as [EXT ASM].
  exact (callchain_export_sim_K inits init_run mark_run io_error sem EXT ASM).
Qed.

(** ** K13 at every field entry and every table from a backend simulation

    The [_back_on] form of WrapOf's and CallChain's exports over every entry and table:
    SemKLean's [field_terminates_K] (the Lean
    run from the bound statement of the three rules at the entry), [field_export_runs_KT] (K21
    from the computed checks) at [es_inject_compcert] through [field_q1_simpl], and SemKLean's
    [field_export_behaves_back], composed at every zero-parameter [main], word, table and
    program.  [callchain_export_behaves_back_on] (next section) is its instance at CallChain. *)

(** K13 AT EVERY FIELD ENTRY, TABLE AND EXPORT FROM A BACKEND SIMULATION: at every
    zero-parameter [main] ([LZero i x main]), word [w], table [h] and program [p] (ccomp's
    export of the entry's C) with
    - the entry's composite environment built ([C]) and the bound statement of the three rules
      at the entry ([Box (forall rt, BoxRule rt -> AllocRule rt -> SetRule rt -> MainRunsAt i
      x main w rt)], K11's form at one entry; at WrapOf and CallChain Lean's kernel proves it);
    - [kt_of h]'s contracts inject, have the empty trace and include the three of
      [SemKFront.field_contracts];
    - the checks of [field_export_runs_KT] at [KT := kt_of h] and [q1 := p] with the helpers
      of [ext_table p h] external (at every translation [cq] of the entry, at the export [e]
      and at [q0]; their first two also give [field_terminates_K]'s [bridge_check] and, by
      [ContractEntry.no_volatile_sound], its volatility premise);
    - [p] with the helpers of [ext_table E2 h] external after SimplLocals internalized into
      SimplLocals' output [E2] at [kt_of h] ([IK]: proved once per program; at CallChainWrap
      [SemKCallChain.callchain_internalized_on] under K48, at WrapOfWrap
      [SemKWrapOf.wrapof_internalized_on] under K48 or, at [pure_h], with no premise
      [SatisfiableK.pure_internalized_K]),
    every assembly [tp] that simulates [E2] behaves as [Terminates E0 (uint32_of_lean w)] and
    has no other behaviour.  The record parameters are [init_box0], [mark_scalar] and the empty
    [io_error] in the proof.  Every entry, word, table, export, program and assembly program
    meeting the premises; checked against log/trusted-compiled.txt ([es_inject_compcert]).
    A CONDITIONAL INSTANCE, NOT A JOINT DISCHARGE: [callchain_export_behaves_back_on] is its
    instance at CallChain's field entry, the byte 7, [callchain_h] and ccomp's export of
    CallChainWrap.c.  That instance discharges the structural and computed checks (the
    composite environment by [KeepOpt.composite_env_exists], the table by
    [callchain_table_props], the checks by [callchain_export_runs_K_nv]) and keeps three
    obligations as its premises: K48 at the fixed [external_functions_sem] (inside [IK],
    through [SemKCallChain.callchain_internalized_on]), K11 at CallChain (the imported Box
    statement; Lean's kernel proves [BridgeCallChainStep.fieldRunsOfRules], its import is
    the Box route) and the backend simulation from SimplLocals' output to [tp].  K48 is
    satisfiable at SOME external semantics (AllocModel.v's
    [alloc_ctor_externals_on_satisfiable]: [visible counter_runtime], with
    [extcall_properties] at every name and signature); that is not K48 at
    [external_functions_sem], which stays OPEN, and no theorem discharges the three premises
    together at the named semantics.  compose/SemKRowC_CallChain.v meets the simulation
    premise at the row's instance [Endpoint_CallChain.RowC] (Make(Row)'s compiler, under
    [Archi.win64 = false] and [Compopts.debug tt = false]), still under K48 and K11.  There is
    no SemKAt functor form of
    this theorem at the rows of params/rowgen/rows.txt: no certify
    row calls the runtime (every row runs at [External.no_runtime] with [noext_b]). *)
Theorem field_export_behaves_back_on h i x main w (p e q0 : Clight.program) mt m A rows mrows R obj get unbox :
  (forall E2, SimplLocals.transf_program p = OK E2 ->
    SemK.internalized_K function_entry2 (SemK.kt_of h) (Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 h) E2) E2) ->
  Bridge.EvalExpr.Box (forall rt, L.BridgeWrapOf_BoxRule rt -> L.BridgeWrapOf_AllocRule rt -> L.BridgeWrapOf_SetRule rt ->
    L.BridgeGeneralEntry_MainRunsAt i x main w rt) ->
  (exists ce, build_composite_env (Bridge.Stmt.list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) ->
  Bridge.SemKWrapOf.kt_inject (SemK.kt_of h) -> kt_silent (SemK.kt_of h) ->
  Bridge.SemKFront.field_contracts (SemK.kt_of h) ->
  (forall ef, In ef A -> SemK.kt_of h ef = None -> In ef (map fst rows)) ->
  (forall ef, In ef A -> SemK.kt_of h ef = None -> In ef (map fst mrows)) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
    bridge_check cq Bridge.SemKFront.wrapof_field_adm = true /\
    forallb Bridge.ContractEntry.globdef_not_volatile (Ctypes.prog_defs cq) = true /\
    Bridge.SemKMain.kt_none_b (SemK.kt_of h) (reach_builtins cq) = true /\
    TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq e = true /\
    Forall (Transport.row_ok (TransportCheck.with_types cq e) (TransportCheck.mid (TransportCheck.with_types cq e) e)) rows /\
    Bridge.FieldMain.field_call_adm_b A FrontendCompare.globdef_b obj get unbox
      (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e &&
    Bridge.SemKMain.kt_none_b (SemK.kt_of h)
      (Bridge.SemKMain.prog_builtins (TransportCheck.main_swap (TransportCheck.with_types cq e) e)) = true /\
    Forall (Transport.row_ok (TransportCheck.main_swap (TransportCheck.with_types cq e) e) e) mrows) ->
  Bridge.SemKMain.get_ext_K (SemK.kt_of h) (Clight.globalenv e) get obj ->
  Bridge.SemKMain.unbox_ext_K (SemK.kt_of h) (Clight.globalenv e) unbox obj ->
  Tags.check_tags mt e q0 = true ->
  Globals.check_rn m q0 (Bridge.CallsAdmitted.ext_prog (SemK.ext_table p h) p) = true ->
  bridge_check q0 R = true ->
  (forall ef tys ty cc, R ef tys ty cc = true -> SemK.kt_of h ef <> None) ->
  forall E2, SimplLocals.transf_program p = OK E2 ->
  forall tp, Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
    beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros IK F C KI KS FC INC MINC H GET UNBOX TG CR B RK E2 T tp BS.
  destruct (Bridge.SemKLean.field_terminates_K i x main w Bridge.SemKFront.wrapof_field_adm nil
    Bridge.LeanRuntimeHelpers.init_box0 Bridge.LeanRuntimeHelpers.mark_scalar (fun _ _ => False)
    external_functions_sem C (fun cq Q => proj1 (H cq Q))
    (fun cq Q => Bridge.ContractEntry.no_volatile_sound cq (proj1 (proj2 (H cq Q)))) F) as (cq & P & Tm).
  refine (Bridge.SemKLean.field_export_behaves_back i x main
    (Bridge.HelperAlloc.record_table nil Bridge.LeanRuntimeHelpers.init_box0 Bridge.LeanRuntimeHelpers.mark_scalar
      (fun _ _ => False) external_functions_sem) h p E2 tp (Bridge.Expr.uint32_of_lean w)
    (ex_intro _ cq (conj P Tm)) KI T (IK E2 T) _ BS).
  rewrite (field_q1_simpl p E2 h T).
  exact (field_export_runs_KT (SemK.kt_of h) i x main nil Bridge.LeanRuntimeHelpers.init_box0
    Bridge.LeanRuntimeHelpers.mark_scalar (fun _ _ => False) external_functions_sem e q0
    (Bridge.CallsAdmitted.ext_prog (SemK.ext_table p h) p) mt m A rows mrows R obj get unbox
    (Bridge.SemKFront.kt_of_external _) KI KS FC (proj1 es_inject_compcert) (proj2 es_inject_compcert)
    INC MINC H GET UNBOX TG CR B RK).
Qed.

(** ** K13, K11 and K15 at ccomp's export of CallChainWrap.c

    The second program at the family theorems of WrapOf's export: CallChain's field entry at the
    byte 7 against ccomp's export of CallChainWrap.c, at the table [kt_of callchain_h].  The
    Lean run is SemKLean's [field_terminates_K] at CallChain's entry, the (c) premise is K21 at
    [CallChainTable.callchain_q1_K] ([callchain_export_runs_K] at [es_inject_compcert]) through
    [field_q1_simpl], the internalization is [SemKCallChain.callchain_internalized_on] (K48), and
    SemKLean's [field_export_behaves_back] composes them, as [wrapof_export_behaves_back_on] at
    WrapOf; [callchain_export_behaves_back_on] is the instance of
    the general [field_export_behaves_back_on] (previous section).  One program, every assembly
    program meeting the premises. *)

Require Bridge.KeepOpt.

(** CALLCHAIN'S FIELD ENTRY TERMINATES IN THE TABLE'S CONTRACTS: SemKLean's [field_terminates_K]
    at CallChain's field entry at every byte [x], from the bound statement [Box
    BridgeCallChainStep.FieldRunsOfRules] (K11 at CallChain: a premise, unimported; Lean's kernel
    proves it, [BridgeCallChainStep.fieldRunsOfRules]); [bridge_check] at
    [SemKFront.wrapof_field_adm] by [SemKRename.callchain_bridge], no volatile global by
    [ContractEntry.program_of_lean_not_volatile].  One program, every byte. *)
Theorem callchain_field_terminates_K x inits init_run mark_run io_error sem :
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  exists cq, program_of_lean (LZero CC_input L.BridgeShortPath_entryIdentifier (CC_main x)) = OK cq /\
  lean_terminates (SemK.sem_K (Bridge.SemKLean.kt_lean (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem)
    (Clight.globalenv cq)) function_entry1 cq) E0 (Bridge.Expr.uint32_of_lean (Bridge.ImportStep.UInt8_toUInt32 x)).
Proof.
  intros [F].
  apply (Bridge.SemKLean.field_terminates_K CC_input L.BridgeShortPath_entryIdentifier (CC_main x)
    (Bridge.ImportStep.UInt8_toUInt32 x) Bridge.SemKFront.wrapof_field_adm inits init_run mark_run io_error sem).
  - Bridge.KeepOpt.composite_env_exists.
  - exact (Bridge.SemKRename.callchain_bridge x).
  - intros cq Q. exact (Bridge.ContractEntry.program_of_lean_not_volatile _ _ Q
      ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity)).
  - exact (Bridge.EvalExpr.box _ (fun rt Bx Al St => F rt Bx Al St x)).
Qed.

(** K13'S [q1] AT CALLCHAINWRAP IS [CallChainTable.callchain_q1_K]: [field_q1_simpl] at ccomp's
    export of CallChainWrap.c and [callchain_h].  One program. *)
Lemma callchain_q1_simpl E2 : SimplLocals.transf_program HelperExports.ExportCallChainWrap.prog = OK E2 ->
  Bridge.CallsAdmitted.ext_prog (SemK.ext_table E2 Bridge.SemKCallChain.callchain_h) HelperExports.ExportCallChainWrap.prog =
  Bridge.CallChainTable.callchain_q1_K.
Proof. intros T. unfold Bridge.CallChainTable.callchain_q1_K. exact (field_q1_simpl _ _ _ T). Qed.

(** K13 AT CCOMP'S EXPORT OF CALLCHAINWRAP.C FROM A BACKEND SIMULATION UNDER K48: under
    [alloc_ctor_externals_on external_functions_sem] (K48 at the fixed semantics, OPEN; AllocModel.v's
    [alloc_ctor_externals_on_satisfiable] shows it at some other semantics only) and [Box
    BridgeCallChainStep.FieldRunsOfRules] (K11), every assembly [tp] that simulates SimplLocals'
    output of the export behaves as
    [Terminates E0 (Int.repr 7)] and has no other behaviour.  It is the
    instance of [field_export_behaves_back_on] (previous section) at CallChain's field entry,
    the byte 7 ([CallChainTable.callchain_x7_word]), [SemKCallChain.callchain_h] and ccomp's
    export of CallChainWrap.c: the internalization by [SemKCallChain.callchain_internalized_on]
    (K48), the bound statement at the byte 7 from K11, the composite environment by
    [KeepOpt.composite_env_exists], the table by [callchain_table_props] and the checks by
    [callchain_export_runs_K_nv] (the premises of [callchain_export_sim_K]).  So it is a
    conditional instance of [field_export_behaves_back_on] that discharges the structural and
    computed checks; three obligations remain its premises: K48 at [external_functions_sem],
    the imported Box statement (K11) and the backend simulation.  No theorem discharges them
    together at [external_functions_sem].  The same statement as before.  One
    program, every assembly program meeting the premises. *)
Theorem callchain_export_behaves_back_on :
  alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  forall tp, (forall E2, SimplLocals.transf_program HelperExports.ExportCallChainWrap.prog = OK E2 ->
    Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 [F] tp BS.
  assert (Hs : exists E2, SimplLocals.transf_program HelperExports.ExportCallChainWrap.prog = OK E2).
  { destruct (SimplLocals.transf_program HelperExports.ExportCallChainWrap.prog) as [E2|msg] eqn:T;
      [exists E2; reflexivity|vm_compute in T; discriminate T]. }
  destruct Hs as [E2 T].
  assert (C0 : exists ce, build_composite_env (Bridge.Stmt.list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes CC_input)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  destruct callchain_table_props as (_ & KI & KS & FC).
  destruct callchain_export_runs_K_nv as (INC & H & GET & UNBOX & TG & CR & Bc & RK).
  pose proof (field_export_behaves_back_on Bridge.SemKCallChain.callchain_h CC_input L.BridgeShortPath_entryIdentifier
    (CC_main CC_x7) (Bridge.ImportStep.UInt8_toUInt32 CC_x7) HelperExports.ExportCallChainWrap.prog
    Bridge.CallChainTable.callchain_all_K Bridge.CallChainTable.callchain_rn_K
    (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names)
    (Bridge.FrontendTable.export_pairs Bridge.NamesCallChainWrap.names) Bridge.CallChainTable.callchain_A
    (@nil (external_function * extcall_sem)) (@nil (external_function * extcall_sem))
    (kt_adm (SemK.kt_of Bridge.SemKCallChain.callchain_h))
    (cr HelperExports.ExportCallChainWrap.__884) (cr HelperExports.ExportCallChainWrap._lean_ctor_get)
    (cr HelperExports.ExportCallChainWrap._lean_unbox)
    (fun E2' T' => Bridge.SemKCallChain.callchain_internalized_on E2' T' R3)
    (Bridge.EvalExpr.box _ (fun rt Bx Al St => F rt Bx Al St CC_x7))
    C0 KI KS FC INC INC H GET UNBOX TG CR Bc RK E2 T tp (BS E2 T)) as G.
  rewrite Bridge.CallChainTable.callchain_x7_word in G.
  exact G.
Qed.

(** The same under K38 ([alloc_ctor_externals external_functions_sem], OPEN at the fixed
    semantics; [alloc_ctor_externals_satisfiable] shows it at some semantics only):
    [callchain_export_behaves_back_on] at [alloc_ctor_externals_on_of].  One program, every
    assembly program meeting the premises. *)
Theorem callchain_export_behaves_back :
  alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  forall tp, (forall E2, SimplLocals.transf_program HelperExports.ExportCallChainWrap.prog = OK E2 ->
    Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3. exact (callchain_export_behaves_back_on (alloc_ctor_externals_on_of _ R3)).
Qed.

(** K15 AT CALLCHAINWRAP: under K38, K11 and the stock compilation equation
    [Compiler.transf_clight_program ExportCallChainWrap.prog = OK tp] (K15, OPEN at
    CallChainWrap as at WrapOfWrap), the assembly [tp] behaves as [Terminates E0 (Int.repr 7)]
    and has no other behaviour: [callchain_export_behaves_back] at CompCert's compiler
    ([ClightBackendSemantics.back_correct]).  One program, every compilation of it. *)
Corollary callchain_export_behaves_narrow :
  alloc_ctor_externals external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportCallChainWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros R3 F tp Cc.
  exact (callchain_export_behaves_back R3 F tp
    (fun E2 T => Bridge.ClightBackendSemantics.back_correct HelperExports.ExportCallChainWrap.prog E2 tp T Cc)).
Qed.

(** The same under the helper record (K10, [HelperCtor.alloc_ctor_externals_of]) in place of K38:
    [callchain_export_behaves_narrow].  Every helper relation; one program, every compilation of
    it. *)
Theorem callchain_export_behaves_main init_run mark_run io_error :
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules ->
  forall tp, Compiler.transf_clight_program HelperExports.ExportCallChainWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros Rh. exact (callchain_export_behaves_narrow (alloc_ctor_externals_of _ _ _ _ Rh)).
Qed.
