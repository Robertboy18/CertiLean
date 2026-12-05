# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The C model of the allocator linked with ccomp's export of a Lean program (K38, K47),
# sourced by run.sh right after compose/alloc-model.sh, whose
# AllocModelC.vo and AllocModel.vo are in $work; NamesWrapOfWrap.vo (the field-main block) is in
# $work, the Frontend library in build/compose-frontend (the frontend block),
# ExportWrapOfWrap.vo (ccomp's export of WrapOfWrap.c) in build/helper-exports, and
# CallsAdmitted.vo and SemK.vo (run.sh's CallsAdmitted and SemK blocks) in $work:
#   1. rocq compile in fail mode (-test-mode, every warning an error) of audit/compcert/AllocLink.v:
#      in every link (Linking.link at Ctypes.Linker_program) of alloc_model.c's Clight with any
#      program, malloc is CompCert's EF_malloc (malloc_at_link), the model's three functions are
#      at their symbols (model_found_link) and K38 holds at the model's runs in the linked global
#      environment back to every caller continuation (alloc_ctor_externals_link); the link with
#      the export renamed to clightgen's identifiers (export_named) exists (alloc_link_exists,
#      computed) and keeps the export's internal functions (export_found_link); alloc_link_wrapof
#      collects them at that one program; check_rn_runs_as: every pair of
#      programs that Globals.check_rn accepts both ways runs as each other (forward simulations
#      through the bijections), under Globals.ext_rename; export_named_check and export_named_back_check (computed) and
#      export_named_runs_as, the instance at the export; ext_rename_satisfiable (non-vacuity of
#      ext_rename); alloc_link_null_branch (K49 at lean.h:518 at the linked program's runs);
#      link_runs_at_model: every link of the model in which no other external
#      has one of the model's three names simulates its unlinked program (the three functions as
#      externals) run with model_sem_at of the link in the step (SemK.internalize_K at
#      function_entry2), export_link_runs_at_model its instance at export_named; and
#      export_runs_as_link_of_layout: the link simulates export_named run with model_sem_at of the
#      link in the step, given export_layout_sim (K52, stated and OPEN);
#      export_named at the model's tag of lean.h's lean_object
#      (export_tagged_check and export_named_tags_back_check, Tags.check_tags, computed;
#      export_named_runs_as from Globals.tags_globals_sim) and link_model_types_agree (computed):
#      at the link, each of the model's three functions has the type of the export's declaration
#      at its name;
#      layout_no_fsim: no CompCert forward_simulation from a
#      program without a public malloc to the unlinked program of its link with the model
#      (fsim_public_preserved), export_layout_false: K52 at forward_simulation is false; K52 is
#      export_layout_sim = layout_lsim
#      export_named, a BackendCertificateSemantics.lean_forward_simulation (OPEN), with
#      link_lsim_of_layout and export_runs_as_link_of_layout (composed by LeanSim.lean_compose_fsim);
#      lsim_of_ends; caller_layout: layout_lsim alloc_caller (main calls
#      lean_alloc_small_object_core(16) and returns 0; every link with the model) and
#      caller_runs_as_link; needs BackendCertificateSemantics.vo in $work (run.sh's backend block)
#      and LeanSim.vo and Public.vo in build/compose-frontend (the frontend block);
#      first audit/compcert/LinkPublic.v in fail mode: link_no_fsim, no
#      CompCert forward_simulation from a program to the external form of its link with a program
#      that has a public, defined name the first lacks (every link, table and entry), with
#      no_fsim_public, sem_K_public and pub_b_ext and pub_b_link;
#      layout_no_fsim is its instance; layout_lsim_of_fsim and layout_weakening_strict: K52's
#      open form drops fsim_public_preserved and is strictly weaker than its forward_simulation
#      form; ends_step has a progress
#      premise (a state that is not final has a step), caller_layout holds at it (src_go_*,
#      core_K16);
#      export_fsim_false: the forward_simulation form at export_named is false;
#      LinkPublic.link_no_inject, layout_no_inject (every link of the
#      model with every program without a public, defined malloc) and export_no_inject: no memory
#      injection gives Events.symbols_inject from the program's environment to the unlinked
#      link's (ec_mem_inject cannot be used there); link_defs_of, unl_defs_of and unl_found_at
#      (every link; link_defs_eq, caller_defs_eq, unl_defs and unl_found their instances);
#      export_layout_vacuous: K52 as stated holds vacuously (export_dead: export_named, the export
#      before SimplLocals, is stuck at function_entry2 after ten silent steps; lsim_of_dead,
#      export_unl_init); needs ClightEq.vo in $work (run.sh's clight-eq.sh); export_simpl
#      (SimplLocals' output of export_named, export_simpl_ok, computed), simpl_link_exists and
#      export_simpl_runs_as_link_of_layout: the link simulates export_simpl given
#      export_simpl_layout_sim (K52's intended content at function_entry2, OPEN);
#      export_simpl_run: an initialized, nonstuck, terminating run of
#      export_simpl in K52's source semantics at every link (computed by stepK_exec, each step
#      sound: stepK_exec_sound, runK_plus_sound; the core by core_oracle_K), simpl_E2_run (the
#      same run of the route's E2) and simpl_E2_rn (E2 retagged and renamed is export_simpl at
#      Compopts.debug tt = false); needs ClightExec.vo in $work;
#      link_inj, the global injection (each global block
#      of the program to the block of its name in the unlinked link, at offset 0): link_inj_symbol,
#      link_inj_injective, and link_inj_pub (it meets symbols_inject_pub, CompCert's symbols_inject
#      with the same-public clause an inclusion, at every link); simpl_inject_pub (LinkPublic.v's
#      public-symbol case at export_simpl); eventval_match_inject_pub (the one use of that clause);
#      ext_inject_satisfiable (the premise ext_inject_over with extcall_properties,
#      ext_rename_over, K47, K49 and noreturn); needs SemKSimpl.vo in $work (run.sh's SemKSimpl block);
#      link_inj is Transport.j0 at the set of every name
#      (link_inj_def), and then audit/compcert/AllocInject.v
#      in fail mode: link_init_inject (Transport.init_inject: the initial memories of every program
#      and of every unlinked link that has each of its definitions at its name are related by
#      link_inj), simpl_init_inject (at export_simpl and every link with the model, both initial
#      memories computed to exist), simpl_init_public (with symbols_inject_pub, and no
#      symbols_inject, at the same two environments) and E2_init_inject (from the route's E2 at
#      Compopts.debug tt = false: Globals.init_mem_g, Tags.match_retag); needs Transport.vo and
#      TransportCheck.vo in build/compose-frontend (the frontend block);
#      AllocInject.v's determinacy section (Clight's step at builtin-free
#      states, step_det, stepK_exec_det) and K52 at Compopts.debug tt = false (det_run_cover,
#      det_ok_nodebug computed, simpl_cover_nodebug, export_simpl_layout_sim_nodebug), and
#      simpl_cover_debug_false at Compopts.debug tt = true (that coverage fails there);
#      K52 at both values of Compopts.debug, no premise: ext_sim_debug
#      (Transport.ext_sim at every EF_debug), model_step_match_dbg and simpl_layout_of_cover_dbg
#      (the coverage with EF_debug builtins admitted, simpl_cover_dbg), step_debug_inv,
#      stepK_exec_det_dbg and det_run_dbg_cover (the computed check stepping over them),
#      det_ok_dbg_simpl (computed at both values), simpl_cover_dbg_all,
#      export_simpl_layout_sim_holds (K52) and export_simpl_runs_as_link (its consumer, no premise);
#      AllocRoute.v, the route at the link without K48 or K38:
#      model_kt_k_inject (the model's three contracts inject, SemKSimpl.k_inject, at every link),
#      model_simpl_K (SemKSimpl.simpl_K_inject at model_kt p), simpl_source_runs_as_link (every
#      program whose SimplLocals output meets K52's form runs as the link at function_entry1),
#      export_named_runs_as_link (its instance at export_named, no premise), and
#      export_simpl_kt_none and export_simpl_terminates_K (at every link of the model
#      with export_simpl no other contract of model_kt, and export_simpl's run in K52's source
#      semantics as a lean_terminates, no premise), export_simpl_link_terminates and
#      export_simpl_link_behaves (Clight.semantics2 of the link of the model with export_simpl
#      terminates with E0 and 7, no premise); AllocRoute.v requires
#      EntryCompose.vo (lean_terminates_behaves) and AllocAsm.v and AllocSep.v require
#      ShortPath.vo (terminates_behaves_unique), both in $work (run.sh's EntryCompose and
#      ShortPath blocks); EntryCompose loads the rocq-lean-import plugin, whose META requires the
#      OCaml library yojson, so OCAMLPATH must name a directory with yojson/META, as compose.sh
#      sets it (audit/bridge/README.md), checked before any compile;
#      AllocAsm.v, the link at assembly without K48 or K38:
#      link_asm_behaves (at every link of the model with export_simpl and every assembly
#      program that ClightBackendSemantics.v's back_program gives from it, the behavior
#      Terminates E0 (Int.repr 7) and no other; premise: that compilation equation, PREMISES
#      K55, OPEN); back_program, back_of_clight, back_passes, match_back,
#      back_program_match, match_back_correct and back_program_correct (CompCert's passes from
#      Cshmgen on, every program) are ClightBackendSemantics.v's, checked in fail mode by
#      run.sh's cbs_names block, and back_correct is their instance;
#      AllocSep.v, the link's two units compiled separately: back_separate_list (CompCert's
#      separate compilation from Cshmgen on, every nonempty list of Clight units), link_list_two,
#      layout_separate_asm_behaves (at every unit q with K52's form linked with the
#      model and every run of q in K52's source semantics to an output trace t and a value r,
#      when the model compiles to tm, PREMISES K56, and q to tq, PREMISES K58, both OPEN, tm and
#      tq link and the linked program has the behavior Terminates t r and no other),
#      layout_separate_premises_hold (its other premises hold together at export_simpl) and
#      separate_link_asm_behaves (its instance at export_simpl: when the model compiles to tm,
#      PREMISES K56, and export_named to te, PREMISES K57, both OPEN, tm and te link and the
#      linked program has the behavior Terminates E0 (Int.repr 7) and no other);
#      AsmRename.v, compiled before AllocSep.v: Globals.v's
#      globals_sim at CompCert's x86 assembly, asm_rename_sim (every bijection b of identifiers
#      and every two assembly programs, the second the first renamed by fw b, match_asm_rn: a
#      forward simulation through Globals.rn_sem b, under Globals.ext_rename (fw b), PREMISES
#      K51), asm_rename_terminates, terminates_of_behaves, output_trace_rtr and
#      asm_rename_behaves (the renamed program has the behavior Terminates (rtr (fw b) t) r and
#      no other), with their lemmas; it requires ../compose-frontend/C5.vo (C5.rn_terminates);
#      AllocSep.v's layout_separate_asm_behaves_rn (layout_separate_asm_behaves with the linked
#      program renamed by every bijection, under K51 there) and separate_link_asm_behaves_ccomp
#      (separate_link_asm_behaves's linked program renamed back to ccomp's identifiers of the
#      export, AllocLink.export_back_pairs, under K51 there: the behavior Terminates E0
#      (Int.repr 7) and no other);
#      AsmRenameLink.v, compiled after AllocSep.v: link_rename (at
#      every bijection b of identifiers, two assembly programs that link to tp, renamed by
#      fw b, link to a program that is asm_rename (fw b) tp up to the order of its definitions,
#      perm_defs; Linking.link_prog lists a link's definitions in PTree.elements' order) with
#      the linker lemmas (every map of identifiers), and ccomp_link_asm (one program: every
#      assembly program that ccomp's Clight compiler gives from ExportWrapOfWrap.prog links
#      with the model's renamed to a program that is, up to that order, the renamed link of
#      separate_link_asm_behaves_ccomp, under PREMISES K56, K57, K51 and K60, OPEN);
#      BuiltinInject.v (CompCert only): glob_inject_incr (glob_inject
#      j ge tge holds at every j' with inject_incr j j'), symbol_address_glob,
#      eval_builtin_arg_inject and eval_builtin_args_inject (Events.v's values of a builtin
#      argument, or of a list of them, inject by every memory injection j from ge, e, sp and m
#      to tge, e', sp' and m', under glob_inject j ge tge, e x into e' x at every x, sp into sp'
#      and Mem.inject j m m': every argument type, two symbol environments and builtin argument)
#      and glob_inject_init (glob_inject and Mem.inject at the flat injection of every
#      program's initial memory);
#      PermDefs.v (CompCert only): every two
#      programs of every language whose definitions are a permutation of each other, with the
#      same public names and no name defined twice: perm_meminj (the block of a name in p to its
#      block in q, offset 0), perm_meminj_def (the related blocks hold the same definitions),
#      perm_symbols_inject (Events.symbols_inject), perm_genv_next and perm_init_mem (q has an
#      initial memory when p has one, and perm_meminj injects p's into q's);
#      PermInit.v (CompCert only, after PermDefs.v): at every
#      two programs p and q whose definitions are a permutation of each other, with the same
#      public names and no name defined twice, perm_init (when p has the initial memory m, q has
#      one, tm, with the same next block, and PermDefs.perm_meminj p q injects m into tm, with
#      glob_inject and Events.v's symbols_inject at it, a bijection of the valid blocks at offset
#      0), perm_glob_inject, perm_meminj_inj, perm_meminj_below and perm_find_def_sep; at every
#      two global environments and injection j0, glob_sep j0 j (j grows j0 above the global
#      blocks only) with glob_sep_refl, glob_sep_step, glob_sep_alloc, glob_sep_below,
#      symbols_inject_sep and glob_inject_sep;
#      PermStep.v (CompCert only; after PermExt.v):
#      builtin_step_inject and external_step_inject (every builtin step and every external-function
#      step of x86 Asm at ge is one at tge from every state related by an injection j with glob_sep
#      ge tge j0 j, Mem.inject and regset_inject, to a state related by a larger one, under
#      symbols_inject, glob_inject and same-function blocks at j0), the register, argument and
#      final-state lemmas, perm_step_premises and perm_initial_inject (the premises and the initial
#      states at perm_meminj p q), perm_ex_premises and perm_ex_initial (NON-VACUITY: two concrete
#      programs with their two definitions in the opposite orders);
#      builtin_step_inject_of_props, external_step_inject_of_props and external_call_inject_of_props,
#      the same under PermExt.v's premise ext_props_over external_functions_sem inline_assembly_sem
#      (what Events.v's axioms external_functions_properties and inline_assembly_properties state;
#      a premise here, OPEN: CompCert assumes it), with no axiom of Events.v; builtin_step_inject,
#      external_step_inject and external_call_inject are the same at the two axioms;
#      PermExt.v (CompCert only): zero_delta and extcall_zero_delta
#      (PermAsm.v's premise: external_call at a zero-offset injection gives a zero-offset
#      one), ext_zero and ext_zero_over ES IA (per family, as AllocLink.v's ext_inject_over),
#      extcall_zero_delta_of_over (ext_zero_over external_functions_sem inline_assembly_sem gives
#      extcall_zero_delta: every builtin family by proof, malloc at offset 0), and
#      ext_zero_satisfiable (NON-VACUITY: families with extcall_properties at every name and
#      signature, malloc among the external functions), before PermStep.v:
#      ext_props_over ES IA (extcall_properties at every name and signature of both families),
#      external_call_props (under ext_props_over external_functions_sem inline_assembly_sem, every
#      external_call ef has extcall_properties at ef_sig ef: Events.v's external_call_spec without
#      its two property axioms), builtin_or_external_props, external_call_nextblock_of_props and
#      ext_props_satisfiable (NON-VACUITY: two families with ext_props_over and ext_zero_over);
#      ext_zero_over_use (K62: at CompCert's families, ext_zero_over <-> extcall_zero_delta);
#      PermExtProps.v (CompCert only, after PermExt.v):
#      ext_zero_over_not_of_properties (families ES and IA with ext_props_over ES IA and not
#      ext_zero_over ES IA: nb_sem, which adds an empty block and returns the pointer to it at the
#      block's number as offset, has extcall_properties at malloc's signature, nb_sem_ok, and fails
#      ext_zero, nb_sem_not_ext_zero; so ext_zero_over does not follow from Events.v's properties;
#      not refuted at CompCert's own families, where it stays OPEN);
#      PermAsm.v (CompCert only, after PermExt.v): perm_asm_sim
#      (every two x86-64 Asm programs p and q whose definitions are a permutation of each other,
#      with the same public names and main and no name defined twice: under PermExt.v's
#      extcall_zero_delta, forward_simulation (Asm.semantics p) (Asm.semantics q), by a memory
#      injection that starts at PermDefs.v's perm_meminj and keeps glob_inject, the same
#      definitions along it, zero offsets, Mem.inject and regset_inject), perm_asm_sim_over (the
#      same under ext_zero_over external_functions_sem inline_assembly_sem, OPEN at CompCert's two
#      families), exec_instr_inject (every instruction step), perm_initial_states,
#      perm_final_states, perm_step (the builtin step by BuiltinInject.v's eval_builtin_args_inject,
#      the external-function step by PermStep.v's extcall_arguments_inject) and the value, address,
#      load, store and frame lemmas of the relation; glob_next (the next blocks
#      after a builtin or an external function from the injection, by genv_block_symbol), so no
#      property of external_call but extcall_zero_delta is used: item 2 checks PermAsm.v against
#      compose/trusted-assumptions.txt, without Events.v's two property axioms;
#      prog_efs p (the external functions of p's external definitions and builtin instructions),
#      prog_efs_external and prog_efs_builtin (every external function a step calls is in it),
#      perm_step_of and perm_asm_sim_prog (perm_step and perm_asm_sim with extcall_zero_delta
#      replaced by PermExt.v's ext_zero at the external functions of p only; perm_step and
#      perm_asm_sim are their corollaries, statements unchanged);
#      PermProg.v (CompCert only, after PermAsm.v): ext_ok p
#      (Events.v's extcall_properties and PermExt.v's ext_zero at every external function of p
#      that is not ef_safe: EF_external, EF_inline_asm, unknown builtins) and ext_ok_all,
#      asm_determinate_prog (Asm.semantics p is determinate when p's external functions have
#      extcall_properties: CompCert's Asm.semantics_determinate without Events.v's two property
#      axioms), ef_safe and ef_safe_ok (every external function but EF_external, EF_inline_asm and
#      a builtin that lookup_builtin_function does not know meets both halves of ext_ok by
#      proof), prog_safe_ok (EVERY program whose external functions are all ef_safe, a
#      computation, has ext_ok), ext_ok_of_over (EVERY program has ext_ok under PermExt.v's
#      ext_props_over and ext_zero_over at CompCert's two families, both OPEN there),
#      prog_efs_perm (programs whose definitions are a permutation of each other have the same
#      external functions) and ex1_ok (NON-VACUITY: one program, with malloc, memcpy and free);
#      item 2 checks PermProg.v against compose/trusted-assumptions.txt;
#      (K61 item 2, route (a)) PermPass.v (CompCert only, after PermProg.v): the
#      External definitions of CompCert's output: match_gen_ext (EVERY PASS stated by Linking's
#      match_program_gen: when each output function's values are among its source function's, so are
#      the output program's), one lemma per pass at its own match_prog (SimplLocals and the 19 passes
#      of ClightBackendSemantics.v's back_passes), back_ext (every two programs related by match_back)
#      and transf_clight_ext (EVERY Clight program p and tp with CompCert's own premise
#      Compiler.transf_clight_program p = OK tp: every External definition's function of tp is one of
#      p's) and transf_clight_efs (every external function of tp is one of p's External definitions or
#      that of a builtin instruction of tp; the builtin half is not given by the passes' relations:
#      Allocation's regalloc and Linearize's enumerate_aux are Parameters whose validators do not see
#      the LTL blocks at nodes of no RTL instruction and at unreachable nodes: alloc_check_dead, with
#      alloc_gap its premises at ONE EXAMPLE, a builtin block that Allocation's validator does not
#      see); the link of two compiled programs as ccomp_link_asm builds tp' (prog_efs_rename,
#      link_efs, link_back_efs and link_back_pairs: EVERY two programs, renaming and link, each
#      external function and pair of the link is one of the two Clight programs' External definitions
#      or one of a builtin instruction of tm or ta) and at ONE EXAMPLE, ccomp_link_asm's two Clight
#      programs, ccomp_ext_pairs (a computation: the 40 names ccomp_ext_names of their External
#      definitions' pairs, no EF_inline_asm) and ccomp_link_pairs (each pair of tp' has one of these
#      names or is one of a builtin instruction); which side of the link defines a
#      name: fd_kind, dkind and kind_le (one *_kind lemma per pass, back_kind, back_program_kind and
#      transf_clight_kind: EVERY Clight program p and tp with transf_clight_program p = OK tp, tp has
#      p's public identifiers and at each identifier a function definition of p's kind, or none and the
#      identifier is not public), link_fun (EVERY link: each function definition of the link is the
#      first's, or the second's and then an External only where the first has none), link_model_pairs
#      (EVERY two Clight programs, names ns and pairs L with the computable model_check L pm pe ns: each
#      pair of the link is one of pm's or pe's External definitions with a name not in ns or one of a
#      builtin instruction of tm or ta) and at ONE EXAMPLE ccomp_model_check (a computation: the model
#      defines the export's External definitions of the 3 names ccomp_model_names as public internal
#      functions) and ccomp_link_names (each pair of tp' has one of the 37 names ccomp_names37 or is one
#      of a builtin instruction); (K61) gap_rtl_rejected
#      (alloc_gap's RTL function does not type-check, so Allocation.transf_function rejects it:
#      alloc_gap shows no accepted allocation), builtins_in (a computable check of the
#      builtin instructions of an assembly program: no EF_inline_asm, the names of their pairs in a
#      list), builtins_in_spec, builtins_in_ex (computations, one example each way),
#      ccomp_link_ext_ok (ONE EXAMPLE, tp': ext_ok tp' from builtins_in ccomp_names37 at tm and ta
#      and both properties of external_functions_sem at the 37 names) and names37_satisfiable;
#      item 2 checks the lemmas that state no pass against
#      compose/trusted-assumptions.txt and those that do (they apply CompCert's pass relations, which
#      name its compiler Parameters) against log/trusted-passes.txt, log/trusted-compiled.txt without
#      Events.v's two property axioms;
#      PermLink.v (see below) also has perm_terminates_prog
#      (perm_terminates with extcall_zero_delta replaced by PermProg.v's ext_ok tp', determinacy by
#      asm_determinate_prog: EVERY two programs, no axiom of Events.v) and ccomp_link_asm_behaves_prog
#      (ONE PROGRAM: under ccomp_link_asm's premises only, the link tp' exists and, when ext_ok tp'
#      holds, OPEN, has the behavior Terminates E0 (Int.repr 7) and no other); perm_terminates and
#      ccomp_link_asm_behaves are their corollaries at Events.v's
#      external_call_spec; item 2 checks link_norepet, fsim_terminates and perm_terminates_prog against
#      compose/trusted-assumptions.txt, ccomp_link_asm_behaves and ccomp_link_asm_behaves_prog (they
#      apply CompCert's pass proofs) and perm_terminates against log/trusted-compiled.txt, and
#      perm_terminates must fail against compose/trusted-assumptions.txt with exactly Events.v's two
#      property axioms (al_two_only, "perm strict" below); (K61)
#      ccomp_link_asm_behaves_names (ONE PROGRAM: ccomp_link_asm_behaves_prog with ext_ok tp' from
#      PermPass.v's ccomp_link_ext_ok, under ext_zero at the 37 names and builtins_in at tm and ta;
#      checked against log/trusted-compiled.txt as al_pl_pass) and wrapof_row_builtins_in (ONE
#      PROGRAM at Make(Row) = Endpoint_WrapOf.RowC, ccomp-cert's recorded oracles: every ta it gives
#      from the export passes builtins_in ccomp_names37, at asm13 by WrapOfRowC.v's e30_at_rowC and a
#      vm_compute; not CompCert's own compiler, not tm; against log/trusted-compiled.txt as al_pl_pass);
#      (K61 (1) at tm) after PermLink.v: compose/alloc-row.sh builds the model's
#      recorded-oracle row AllocModel in $root/build/bridge/alloc-row (its all/: the asmbridge-gate set
#      and the row's files), then AllocRowC.v with that set as LeanCodegenParams: model_simpl_out (the
#      row's SimplLocals output is AllocModelC.prog), model_back_rowC (back_program's passes at
#      Make(Row) = Endpoint_AllocModel.RowC send AllocModelC.prog to its asm13) and
#      model_row_builtins_in (every tm it gives passes builtins_in ccomp_names37; ONE PROGRAM at that
#      compiler, not CompCert's own); every theorem against log/trusted-compiled.txt, none naming
#      Events.v's two property axioms;
#      PermLink.v, after PermAsm.v: ccomp_link_asm_behaves (under
#      AsmRenameLink.v's ccomp_link_asm premises, K56, K57, K60 (OPEN) and K51 (SATISFIABLE), and
#      PermExt.v's extcall_zero_delta, OPEN: the link tp' of the model's assembly renamed by G with ccomp's
#      assembly of the export has the behavior Terminates E0 (Int.repr 7) and no other),
#      perm_terminates (two Asm programs equal up to the order of their definitions, no name
#      defined twice: a termination with an output trace carries over by perm_asm_sim, and it is
#      the only behavior by determinacy), fsim_terminates (a forward simulation carries a
#      termination over; Behaviors.v's improvement lemmas need ClassicalEpsilon, not trusted) and
#      link_norepet (a link defines no name twice);
#   2. Print Assumptions in fail mode against log/trusted-compiled.txt (against
#      compose/trusted-assumptions.txt, without Events.v's two property axioms, for BuiltinInject.v,
#      PermDefs.v, PermInit.v, PermExt.v, PermExtProps.v, PermStep.v, PermAsm.v, PermProg.v, PermPass.v
#      (its pass lemmas against log/trusted-passes.txt, no Events.v axiom either) and
#      PermLink.v, but PermStep.v's three theorems and PermLink.v's perm_terminates, kept at those
#      axioms, which must fail against it with exactly the two (al_two_only, "perm strict" below),
#      and PermLink.v's ccomp_link_asm_behaves and ccomp_link_asm_behaves_prog, which apply
#      CompCert's pass proofs) of every Theorem, Lemma and
#      Corollary of LinkPublic.v, AllocLink.v, AllocInject.v, AllocRoute.v, AllocAsm.v, AsmRename.v, AllocSep.v, AsmRenameLink.v, BuiltinInject.v, PermDefs.v, PermInit.v, PermStep.v, PermExt.v, PermExtProps.v, PermAsm.v, PermProg.v, PermPass.v and PermLink.v (a name in a top-level Module
#      is qualified by it, as alloc-model.sh does it: M.name, log key AllocLink_M_name);
#   3. the earlier statement of K52 refuted with its own model, contracts and export:
#      in build/compose-frozen (logical name Bridge; hard links of $work's other .vo files),
#      the frozen copies audit/compcert/frozen/alloc_model.c, AllocModel.v and AllocLink.v
#      (pinned copies: the SHA-256 of the C file and of each .v's text after its header are
#      checked), clightgen of the C file with no lean.h, rocq compile in fail
#      mode of AllocModelC.v, AllocModel.v, AllocLink.v and frozen/AllocLinkFalse.v
#      (export_layout_false: ~ export_layout_sim of the frozen AllocLink.v, from
#      LinkPublic.link_no_fsim), and Print Assumptions in fail mode of every theorem of the frozen
#      AllocLink.v and of AllocLinkFalse.v (logs in build/compose-frozen/log).
# (route (b)) compose/link-row.sh: ONE recorded row RowU of the link's two units (alloc-row.sh's
# recording ccomp at alloc_model.c and WrapOfWrap.c), and AllocRowU.v over it: rowu_link_asm_behaves, the link of
# the two units compiled separately at Make(RowU) behaves as Terminates E0 7 and no other (no K56 or K57; E33's
# = false form), rowu_builtins_in (K61 (1) at both units' assembly at that compiler).
# Uses run.sh's root, work, plugin, tree, includes, time_cmd and pa_check; restores includes and
# the cwd to $root.
cd "$root/$work" || exit 1
al_includes0=$includes
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge -R $root/build/helper-exports HelperExports"
includes="$includes -R ../compose-frontend Frontend"
# PermLink.v's wrapof_row_builtins_in (K61) loads params/at/WrapOfRowC.vo, whose rows are
# check-asmbridge.sh's LeanCodegenParams (built before this block, as semk-row-model.sh uses them)
includes="$includes -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams"
for al_dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$al_dir compcert.$al_dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
for al_f in AllocModelC.vo AllocModel.vo HelperCtor.vo NamesWrapOfWrap.vo ../compose-frontend/Tags.vo \
    ../compose-frontend/FrontendCompare.vo ../compose-frontend/Temps.vo \
    ../compose-frontend/Globals.vo CallsAdmitted.vo SemK.vo "$root/build/helper-exports/ExportWrapOfWrap.vo" \
    BackendCertificateSemantics.vo ../compose-frontend/LeanSim.vo ../compose-frontend/Public.vo ClightEq.vo \
    ClightExec.vo SemKSimpl.vo ../compose-frontend/Transport.vo ../compose-frontend/TransportCheck.vo \
    DeterminateTermination.vo EntryCompose.vo ShortPath.vo ../compose-frontend/C5.vo; do
  [ -f "$al_f" ] || { echo "alloc link: $al_f is missing"; exit 1; }
done
al_yo=
for al_d in $(echo "${OCAMLPATH:-}" | tr ':' ' '); do [ -f "$al_d/yojson/META" ] && al_yo=$al_d; done
[ -n "$al_yo" ] || { echo "alloc link: no yojson/META on OCAMLPATH (${OCAMLPATH:-unset}); AllocRoute.v requires EntryCompose, which loads the rocq-lean-import plugin, and the plugin needs it (audit/bridge/README.md)"; exit 1; }
cp ../../audit/compcert/LinkPublic.v ../../audit/compcert/AllocLink.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes LinkPublic.v > log/LinkPublic.log 2>&1 ||
  { echo "rocq LinkPublic: FAILED (log: $work/log/LinkPublic.log)"; tail -30 log/LinkPublic.log; exit 1; }
echo "rocq LinkPublic: ok, $(tail -1 log/LinkPublic.log)"
al_lp_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' LinkPublic.v)
for al_n in $al_lp_names; do
  pa_check fail LinkPublic "$al_n" "LinkPublic_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocLink.v > log/AllocLink.log 2>&1 ||
  { echo "rocq AllocLink: FAILED (log: $work/log/AllocLink.log)"; tail -30 log/AllocLink.log; exit 1; }
echo "rocq AllocLink: ok, $(tail -1 log/AllocLink.log)"
al_names=$(awk '/^Module [A-Za-z0-9_]+\.$/ { al_m = $2 } /^End [A-Za-z0-9_]+\.$/ { al_m = "" }
  match($0, /^(Theorem|Lemma|Corollary) [A-Za-z0-9_'"'"']+/) { al_s = substr($0, 1, RLENGTH); sub(/^[A-Za-z]+ /, "", al_s); print al_m al_s }' AllocLink.v)
[ "$(echo "$al_names" | sort | uniq -d)" = "" ] || { echo "alloc link: a theorem name of AllocLink.v occurs twice: $(echo "$al_names" | sort | uniq -d | tr '\n' ' ')"; exit 1; }
for al_n in $al_names; do
  al_k=${al_n//\'/_prime}
  pa_check fail AllocLink "$al_n" "AllocLink_${al_k//./_}" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The initial injection at the link and the model's contracts along it.
cp ../../audit/compcert/AllocInject.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocInject.v > log/AllocInject.log 2>&1 ||
  { echo "rocq AllocInject: FAILED (log: $work/log/AllocInject.log)"; tail -30 log/AllocInject.log; exit 1; }
echo "rocq AllocInject: ok, $(tail -1 log/AllocInject.log)"
al_ai_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocInject.v)
for al_n in $al_ai_names; do
  pa_check fail AllocInject "$al_n" "AllocInject_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The route at the link without K48 or K38.
cp ../../audit/compcert/AllocRoute.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocRoute.v > log/AllocRoute.log 2>&1 ||
  { echo "rocq AllocRoute: FAILED (log: $work/log/AllocRoute.log)"; tail -30 log/AllocRoute.log; exit 1; }
echo "rocq AllocRoute: ok, $(tail -1 log/AllocRoute.log)"
al_ar_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocRoute.v)
for al_n in $al_ar_names; do
  pa_check fail AllocRoute "$al_n" "AllocRoute_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The link at assembly without K48 or K38.
cp ../../audit/compcert/AllocAsm.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocAsm.v > log/AllocAsm.log 2>&1 ||
  { echo "rocq AllocAsm: FAILED (log: $work/log/AllocAsm.log)"; tail -30 log/AllocAsm.log; exit 1; }
echo "rocq AllocAsm: ok, $(tail -1 log/AllocAsm.log)"
al_aa_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocAsm.v)
for al_n in $al_aa_names; do
  pa_check fail AllocAsm "$al_n" "AllocAsm_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# A renaming of identifiers at assembly; AllocSep.v requires it.
cp ../../audit/compcert/AsmRename.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AsmRename.v > log/AsmRename.log 2>&1 ||
  { echo "rocq AsmRename: FAILED (log: $work/log/AsmRename.log)"; tail -30 log/AsmRename.log; exit 1; }
echo "rocq AsmRename: ok, $(tail -1 log/AsmRename.log)"
al_ar_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AsmRename.v)
for al_n in $al_ar_names; do
  pa_check fail AsmRename "$al_n" "AsmRename_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The link's two units compiled separately.
cp ../../audit/compcert/AllocSep.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocSep.v > log/AllocSep.log 2>&1 ||
  { echo "rocq AllocSep: FAILED (log: $work/log/AllocSep.log)"; tail -30 log/AllocSep.log; exit 1; }
echo "rocq AllocSep: ok, $(tail -1 log/AllocSep.log)"
al_as_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocSep.v)
for al_n in $al_as_names; do
  pa_check fail AllocSep "$al_n" "AllocSep_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# Linking commutes with renaming at assembly, up to the order of the definitions; it
# requires AllocSep.vo.
cp ../../audit/compcert/AsmRenameLink.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AsmRenameLink.v > log/AsmRenameLink.log 2>&1 ||
  { echo "rocq AsmRenameLink: FAILED (log: $work/log/AsmRenameLink.log)"; tail -30 log/AsmRenameLink.log; exit 1; }
echo "rocq AsmRenameLink: ok, $(tail -1 log/AsmRenameLink.log)"
al_rl_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AsmRenameLink.v)
for al_n in $al_rl_names; do
  pa_check fail AsmRenameLink "$al_n" "AsmRenameLink_$al_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# Builtin arguments through a memory injection; it requires CompCert only.
cp ../../audit/compcert/BuiltinInject.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes BuiltinInject.v > log/BuiltinInject.log 2>&1 ||
  { echo "rocq BuiltinInject: FAILED (log: $work/log/BuiltinInject.log)"; tail -30 log/BuiltinInject.log; exit 1; }
echo "rocq BuiltinInject: ok, $(tail -1 log/BuiltinInject.log)"
al_bi_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' BuiltinInject.v)
for al_n in $al_bi_names; do
  pa_check fail BuiltinInject "$al_n" "BuiltinInject_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# Two programs that differ only in the order of their definitions;
# it requires CompCert only.
cp ../../audit/compcert/PermDefs.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermDefs.v > log/PermDefs.log 2>&1 ||
  { echo "rocq PermDefs: FAILED (log: $work/log/PermDefs.log)"; tail -30 log/PermDefs.log; exit 1; }
echo "rocq PermDefs: ok, $(tail -1 log/PermDefs.log)"
al_pd_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermDefs.v)
for al_n in $al_pd_names; do
  pa_check fail PermDefs "$al_n" "PermDefs_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The initial injection between a program and its permutation; it
# requires BuiltinInject.vo and PermDefs.vo.
cp ../../audit/compcert/PermInit.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermInit.v > log/PermInit.log 2>&1 ||
  { echo "rocq PermInit: FAILED (log: $work/log/PermInit.log)"; tail -30 log/PermInit.log; exit 1; }
echo "rocq PermInit: ok, $(tail -1 log/PermInit.log)"
al_pi_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermInit.v)
for al_n in $al_pi_names; do
  pa_check fail PermInit "$al_n" "PermInit_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# External calls at zero-offset injections, per family, and Events.v's two
# property axioms as a premise; CompCert only; before PermStep.v.
# Against compose/trusted-assumptions.txt, pa_check's default list.
cp ../../audit/compcert/PermExt.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermExt.v > log/PermExt.log 2>&1 ||
  { echo "rocq PermExt: FAILED (log: $work/log/PermExt.log)"; tail -30 log/PermExt.log; exit 1; }
echo "rocq PermExt: ok, $(tail -1 log/PermExt.log)"
al_pe_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermExt.v)
for al_n in $al_pe_names; do
  pa_check fail PermExt "$al_n" "PermExt_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# Events.v's properties do not give zero offsets; CompCert only; it requires
# PermExt.vo. Against compose/trusted-assumptions.txt, pa_check's default list.
cp ../../audit/compcert/PermExtProps.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermExtProps.v > log/PermExtProps.log 2>&1 ||
  { echo "rocq PermExtProps: FAILED (log: $work/log/PermExtProps.log)"; tail -30 log/PermExtProps.log; exit 1; }
echo "rocq PermExtProps: ok, $(tail -1 log/PermExtProps.log)"
al_pp_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermExtProps.v)
for al_n in $al_pp_names; do
  pa_check fail PermExtProps "$al_n" "PermExtProps_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
case " $(echo $al_pp_names) " in
  *" ext_zero_over_not_of_properties "*) ;;
  *) echo "perm ext props: FAILED: no theorem ext_zero_over_not_of_properties in PermExtProps.v"; exit 1 ;;
esac
# al_has MOD NAMES NAME...: every NAME is a Theorem, Lemma or Corollary of MOD.v, whose names NAMES lists.
# al_two_only MOD NAMES NAME...: moreover compose/trusted-assumptions.txt refuses the Print Assumptions of every
# NAME (pa_check's log/PA_MOD_NAME.log) with exactly Events.v's two property axioms (the
# theorems kept at those axioms, which only pass against log/trusted-compiled.txt).
al_two="  Events.external_functions_properties
  Events.inline_assembly_properties"
al_has() {
  al_m=$1; al_ns=" $(echo $2) "; shift 2
  for al_t in "$@"; do
    case "$al_ns" in
      *" $al_t "*) ;;
      *) echo "perm strict: FAILED: $al_m.v has no theorem $al_t"; return 1 ;;
    esac
  done
}
al_two_only() {
  al_has "$@" || return 1
  al_m=$1; shift 2
  for al_t in "$@"; do
    if python3 ../../audit/bridge/scripts/check_assumptions.py ../../audit/bridge/compose/trusted-assumptions.txt \
        "log/PA_${al_m}_$al_t.log" fail "log/LOC_${al_m}_$al_t.log" > "log/strict-${al_m}_$al_t.txt" 2>&1; then
      cat "log/strict-${al_m}_$al_t.txt"
      echo "perm strict: FAILED: $al_m.$al_t passes against compose/trusted-assumptions.txt"; return 1
    fi
    [ "$(sed 1d "log/strict-${al_m}_$al_t.txt")" = "$al_two" ] ||
      { cat "log/strict-${al_m}_$al_t.txt"
        echo "perm strict: FAILED: $al_m.$al_t: not exactly Events.v's two property axioms outside compose/trusted-assumptions.txt"
        return 1; }
  done
}
# The Asm builtin and external-call steps through the injection; it
# requires BuiltinInject.vo, PermDefs.vo, PermInit.vo and PermExt.vo.
cp ../../audit/compcert/PermStep.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermStep.v > log/PermStep.log 2>&1 ||
  { echo "rocq PermStep: FAILED (log: $work/log/PermStep.log)"; tail -30 log/PermStep.log; exit 1; }
echo "rocq PermStep: ok, $(tail -1 log/PermStep.log)"
al_ps_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermStep.v)
# Against compose/trusted-assumptions.txt, pa_check's default list, which does not
# list Events.external_functions_properties or Events.inline_assembly_properties; the three theorems
# stated at those two axioms against log/trusted-compiled.txt here, and
# below against the default list, which must refuse each of them with exactly the two.
al_ps_kept="external_call_inject builtin_step_inject external_step_inject"
for al_n in $al_ps_names; do
  case " $al_ps_kept " in
    *" $al_n "*) pa_check fail PermStep "$al_n" "PermStep_$al_n" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail PermStep "$al_n" "PermStep_$al_n" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
al_two_only PermStep "$al_ps_names" $al_ps_kept || exit 1
# The Asm simulation between a program and its permutation; it requires
# BuiltinInject.vo, PermDefs.vo, PermInit.vo, PermStep.vo and PermExt.vo.
cp ../../audit/compcert/PermAsm.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermAsm.v > log/PermAsm.log 2>&1 ||
  { echo "rocq PermAsm: FAILED (log: $work/log/PermAsm.log)"; tail -30 log/PermAsm.log; exit 1; }
echo "rocq PermAsm: ok, $(tail -1 log/PermAsm.log)"
al_pa_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermAsm.v)
# Against compose/trusted-assumptions.txt, pa_check's default list: it does not list
# Events.external_functions_properties or Events.inline_assembly_properties.
for al_n in $al_pa_names; do
  pa_check fail PermAsm "$al_n" "PermAsm_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The external functions of one assembly program; CompCert only; it
# requires PermExt.vo and PermAsm.vo. Against compose/trusted-assumptions.txt, pa_check's default list.
cp ../../audit/compcert/PermProg.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermProg.v > log/PermProg.log 2>&1 ||
  { echo "rocq PermProg: FAILED (log: $work/log/PermProg.log)"; tail -30 log/PermProg.log; exit 1; }
echo "rocq PermProg: ok, $(tail -1 log/PermProg.log)"
al_pg_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermProg.v)
for al_n in $al_pg_names; do
  pa_check fail PermProg "$al_n" "PermProg_$al_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
# The External definitions of CompCert's output (K61 item 2, route (a)); CompCert
# only; it requires ClightBackendSemantics.vo, PermAsm.vo, AsmRename.vo, PermProg.vo, AllocModelC.vo and
# ExportWrapOfWrap.vo. The lemmas that state a pass (al_pp_pass:
# they apply CompCert's pass relations, which name its compiler Parameters) against
# log/trusted-passes.txt, log/trusted-compiled.txt without Events.v's two property axioms; the others
# against pa_check's default list.
cp ../../audit/compcert/PermPass.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermPass.v > log/PermPass.log 2>&1 ||
  { echo "rocq PermPass: FAILED (log: $work/log/PermPass.log)"; tail -30 log/PermPass.log; exit 1; }
echo "rocq PermPass: ok, $(tail -1 log/PermPass.log)"
grep -v '^Events\.\(external_functions\|inline_assembly\)_properties ' log/trusted-compiled.txt > log/trusted-passes.txt ||
  exit 1
[ "$(( $(wc -l < log/trusted-compiled.txt) - $(wc -l < log/trusted-passes.txt) ))" = 2 ] ||
  { echo "perm pass: FAILED: log/trusted-passes.txt is not log/trusted-compiled.txt without two lines"; exit 1; }
al_pp_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermPass.v)
al_pp_pass="cshmgen_ext selection_ext rtlgen_ext inlining_ext constprop_ext cse_ext deadcode_ext allocation_ext linearize_ext debugvar_ext back_ext transf_clight_ext transf_clight_efs back_program_ext link_back_efs link_back_pairs ccomp_link_pairs cshmgen_kind selection_kind rtlgen_kind inlining_kind constprop_kind cse_kind deadcode_kind allocation_kind linearize_kind debugvar_kind back_kind back_program_kind transf_clight_kind link_model_pairs ccomp_link_names gap_rtl_rejected ccomp_link_ext_ok"
for al_n in $al_pp_names; do
  case " $al_pp_pass " in
    *" $al_n "*) pa_check fail PermPass "$al_n" "PermPass_$al_n" 1 log/trusted-passes.txt || exit 1 ;;
    *) pa_check fail PermPass "$al_n" "PermPass_$al_n" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
al_has PermPass "$al_pp_names" $al_pp_pass || exit 1
# The behavior of ccomp's linked assembly; it requires AsmRenameLink.vo,
# PermDefs.vo, PermExt.vo, PermAsm.vo and PermProg.vo.
cp ../../audit/compcert/PermLink.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes PermLink.v > log/PermLink.log 2>&1 ||
  { echo "rocq PermLink: FAILED (log: $work/log/PermLink.log)"; tail -30 log/PermLink.log; exit 1; }
echo "rocq PermLink: ok, $(tail -1 log/PermLink.log)"
al_pl_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' PermLink.v)
# ccomp_link_asm_behaves_prog applies CompCert's pass proofs (through
# AsmRenameLink.ccomp_link_asm); perm_terminates and ccomp_link_asm_behaves are stated
# at Events.v's external_call_spec (ccomp_link_asm_behaves also applies ccomp_link_asm): these three
# against log/trusted-compiled.txt; the others against pa_check's default list, which does not list
# Events.v's two property axioms; below, the default list must refuse perm_terminates with exactly those two.
# K61: ccomp_link_asm_behaves_names (ccomp_link_asm_behaves_prog at Events.v's
# external_functions_properties) and wrapof_row_builtins_in (WrapOfRowC.v's e30_at_rowC) as well.
al_pl_pass="ccomp_link_asm_behaves ccomp_link_asm_behaves_prog ccomp_link_asm_behaves_names wrapof_row_builtins_in"
al_pl_kept="perm_terminates"
for al_n in $al_pl_names; do
  case " $al_pl_pass $al_pl_kept " in
    *" $al_n "*) pa_check fail PermLink "$al_n" "PermLink_$al_n" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail PermLink "$al_n" "PermLink_$al_n" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
al_has PermLink "$al_pl_names" $al_pl_pass || exit 1
al_two_only PermLink "$al_pl_names" $al_pl_kept || exit 1
# The model's assembly at its recorded-oracle row (K61 (1) at tm): compose/alloc-row.sh
# (bash, not sourced) builds $root/build/bridge/alloc-row; AllocRowC.v is compiled with its all/ as
# LeanCodegenParams in place of the asmbridge-gate set (a superset: links to every file of that set).
AR_KEEP_TREE=1 bash "$root/audit/bridge/compose/alloc-row.sh" "$root" "$tree" > log/alloc-row.txt 2>&1 ||
  { tail -40 log/alloc-row.txt; echo "alloc row: FAILED (log: $work/log/alloc-row.txt)"; exit 1; }
tail -1 log/alloc-row.txt
al_rc_includes0=$includes
includes=$(echo "$includes" | sed "s| -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams| -R $root/build/bridge/alloc-row/all LeanCodegenParams|")
[ "$includes" != "$al_rc_includes0" ] || { echo "alloc row: no asmbridge-gate include to replace"; exit 1; }
cp ../../audit/compcert/AllocRowC.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocRowC.v > log/AllocRowC.log 2>&1 ||
  { echo "rocq AllocRowC: FAILED (log: $work/log/AllocRowC.log)"; tail -30 log/AllocRowC.log; exit 1; }
echo "rocq AllocRowC: ok, $(tail -1 log/AllocRowC.log)"
al_rc_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocRowC.v)
for al_n in $al_rc_names; do pa_check fail AllocRowC "$al_n" "AllocRowC_$al_n" 1 log/trusted-compiled.txt || exit 1; done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$al_rc_includes0
al_has AllocRowC "$al_rc_names" back_program_with model_simpl_out model_back_rowC model_row_builtins_in || exit 1
for al_n in $al_rc_names; do
  ! grep -q 'Events\.\(external_functions\|inline_assembly\)_properties' "log/PA_AllocRowC_$al_n.log" ||
    { echo "alloc row: FAILED: AllocRowC.$al_n names an Events.v property axiom"; exit 1; }
done
echo "alloc row (at tm): ok, AllocRowC.v in fail mode over the row AllocModel ($root/build/bridge/alloc-row/all); model_simpl_out, model_back_rowC and model_row_builtins_in (ONE PROGRAM, AllocModelC.prog, at Make(Row) = Endpoint_AllocModel.RowC: every tm that back_program's passes at RowC give passes builtins_in ccomp_names37; not CompCert's own compiler); $(echo $al_rc_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt and none naming Events.v's property axioms (assumptions:$(for al_n in $al_rc_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocRowC_$al_n.txt" | tail -1)"; done))"
# The link's two units at ONE recorded row (route (b)): compose/link-row.sh (bash, not
# sourced) builds $root/build/bridge/link-row from alloc-row.sh's recording ccomp (kept by AR_KEEP_TREE=1,
# removed by link-row.sh) and its record; AllocRowU.v is compiled with that all/ as LeanCodegenParams.
bash "$root/audit/bridge/compose/link-row.sh" "$root" "$tree" "$plugin" > log/link-row.txt 2>&1 ||
  { tail -40 log/link-row.txt; rm -rf "$root/build/bridge/alloc-row/tree"; echo "link row: FAILED (log: $work/log/link-row.txt)"; exit 1; }
tail -1 log/link-row.txt
al_ru_includes0=$includes
includes=$(echo "$includes" | sed "s| -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams| -R $root/build/bridge/link-row/all LeanCodegenParams|")
[ "$includes" != "$al_ru_includes0" ] || { echo "link row: no asmbridge-gate include to replace"; exit 1; }
cp ../../audit/compcert/AllocRowU.v . || exit 1
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes AllocRowU.v > log/AllocRowU.log 2>&1 ||
  { echo "rocq AllocRowU: FAILED (log: $work/log/AllocRowU.log)"; tail -30 log/AllocRowU.log; exit 1; }
echo "rocq AllocRowU: ok, $(tail -1 log/AllocRowU.log)"
al_ru_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocRowU.v)
for al_n in $al_ru_names; do pa_check fail AllocRowU "$al_n" "AllocRowU_$al_n" 1 log/trusted-compiled.txt || exit 1; done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$al_ru_includes0
al_has AllocRowU "$al_ru_names" rowu_model_simpl_out rowu_model_compiled rowu_export_compiled rowu_link_asm_behaves rowu_builtins_in \
  printed_link_asm_behaves printed_link_premises_sat || exit 1
# only rowu_link_asm_behaves applies CompCert's pass proofs, and printed_link_asm_behaves applies it
for al_n in $al_ru_names; do
  case $al_n in rowu_link_asm_behaves|printed_link_asm_behaves) continue ;; esac
  ! grep -q 'Events\.\(external_functions\|inline_assembly\)_properties' "log/PA_AllocRowU_$al_n.log" ||
    { echo "link row: FAILED: AllocRowU.$al_n names an Events.v property axiom"; exit 1; }
done
echo "link row (route (b)): ok, AllocRowU.v in fail mode over the row RowU ($root/build/bridge/link-row/all); rowu_link_asm_behaves (ONE PROGRAM, the link of AllocModelC.prog with AllocLink.export_named's SimplLocals output (export_simpl), compiled separately at ONE COMPILER, Make(RowU) = Endpoint_LinkModel.RowC, from the units to RowVal_LinkModel.asm13 and RowVal_LinkExport.asm13: they link and the link has the behavior Terminates E0 7 and no other, under Archi.win64 = false and Compopts.debug tt = false (E33); no K56, K57; not CompCert's own compiler) and rowu_builtins_in (K61 (1) at both); printed_link_asm_behaves (the third route: the same at the units' assembly programs tm and ta under tm = RowVal_LinkModel.asm13 and ta = RowVal_LinkExport.asm13, which link-row.sh step 4's artifact check shows of ccomp-cert's .s at both rows; printed_link_premises_sat); $(echo $al_ru_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt, Events.v's property axioms only in rowu_link_asm_behaves and printed_link_asm_behaves (assumptions:$(for al_n in $al_ru_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocRowU_$al_n.txt" | tail -1)"; done))"
# 3. The earlier statement of K52, with its own model and export.
al_fz=$root/build/compose-frozen
rm -rf "$al_fz" && mkdir -p "$al_fz/log" || exit 1
cp log/trusted-compiled.txt "$al_fz/log/" || exit 1
for al_f in *.vo; do
  case $al_f in AllocModelC.vo|AllocModel.vo|AllocLink.vo|AllocLinkFalse.vo|AllocInject.vo|AllocRoute.vo|AllocAsm.vo|AsmRename.vo|AllocSep.vo|AsmRenameLink.vo|BuiltinInject.vo|PermDefs.vo|PermInit.vo|PermStep.vo|PermExt.vo|PermExtProps.vo|PermAsm.vo|PermProg.vo|PermPass.vo|PermLink.vo|PA_*|LOC_*) continue ;; esac
  cp -l "$al_f" "$al_fz/" 2>/dev/null || cp "$al_f" "$al_fz/" || exit 1
done
cp ../../audit/compcert/frozen/alloc_model.c ../../audit/compcert/frozen/AllocModel.v \
  ../../audit/compcert/frozen/AllocLink.v ../../audit/compcert/frozen/AllocLinkFalse.v "$al_fz/" || exit 1
cd "$al_fz" || exit 1
[ "$(sha256sum < alloc_model.c | cut -c1-64)" = 4b6960d7a1212d8263aa67d41d1ce12e0e46d93513f74eb875ca68fad86e29cd ] ||
  { echo "alloc link: frozen/alloc_model.c is not the pinned copy (SHA-256)"; exit 1; }
[ "$(sed '1,/^  (end of the frozen-copy header) \*)$/d' AllocLink.v | sha256sum | cut -c1-64)" = \
  76ba9a45091362addddc4670d9bcb04b8fdc4d7eed90008e14338791f8c57bc8 ] ||
  { echo "alloc link: frozen/AllocLink.v below its header is not the pinned copy (SHA-256)"; exit 1; }
[ "$(sed '1,/^  (end of the frozen-copy header) \*)$/d' AllocModel.v | sha256sum | cut -c1-64)" = \
  394fc83854863e01ceda214f183bb7e05608138a7b6ebd46438ff1ab7b2ab051 ] ||
  { echo "alloc link: frozen/AllocModel.v below its header is not the pinned copy (SHA-256)"; exit 1; }
"$tree/clightgen" -o AllocModelC.v alloc_model.c > log/clightgen-alloc-model.txt 2>&1 ||
  { cat log/clightgen-alloc-model.txt; echo "clightgen frozen/alloc_model.c: FAILED"; exit 1; }
for al_f in AllocModelC AllocModel AllocLink AllocLinkFalse; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $al_f.v > log/$al_f.log 2>&1 ||
    { echo "rocq frozen/$al_f: FAILED (log: build/compose-frozen/log/$al_f.log)"; tail -30 log/$al_f.log; exit 1; }
  echo "rocq frozen/$al_f: ok, $(tail -1 log/$al_f.log)"
done
al_fz_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' AllocLink.v)
for al_n in $al_fz_names; do
  pa_check fail AllocLink "$al_n" "Frozen_AllocLink_$al_n" 1 log/trusted-compiled.txt || exit 1
done
pa_check fail AllocLinkFalse export_layout_false Frozen_AllocLinkFalse_export_layout_false 1 log/trusted-compiled.txt ||
  exit 1
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "alloc link: ok, the earlier statement of K52 is false with its own model, contracts and export_named (build/compose-frozen: frozen/alloc_model.c, AllocModel.v and AllocLink.v, the pinned copies by SHA-256, clightgen without lean.h; AllocModelC.v, AllocModel.v, AllocLink.v and AllocLinkFalse.v in fail mode); export_layout_false: ~ export_layout_sim (from LinkPublic.link_no_fsim); $(echo $al_fz_names | wc -w) theorems of the frozen AllocLink.v and export_layout_false with 0 assumptions not in log/trusted-compiled.txt (export_layout_false: $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-Frozen_AllocLinkFalse_export_layout_false.txt | tail -1) assumptions; export_layout_sim's theorem export_runs_as_link_of_layout: $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-Frozen_AllocLink_export_runs_as_link_of_layout.txt | tail -1))"
cd "$root/$work" || exit 1
echo "alloc link (at a linked program): ok, AllocLink.v in fail mode; malloc_at_link, model_found_link and alloc_ctor_externals_link (every link of alloc_model.c's Clight), alloc_link_exists and export_found_link (its link with ccomp's export of WrapOfWrap.c at clightgen's identifiers), alloc_link_wrapof; check_rn_runs_as, export_named_check, export_named_back_check and export_named_runs_as (export_named runs as the export), ext_rename_satisfiable, alloc_link_null_branch; link_runs_at_model (every link of the model simulates its unlinked program at model_sem_at), export_link_runs_at_model, export_runs_as_link_of_layout (given the OPEN export_layout_sim, K52); export_named at the model's tag of lean_object (export_tagged_check, export_named_tags_back_check, export_named_runs_as from Globals.tags_globals_sim; Untagged, the earlier export_named, its two checks and link_core_type_differs word for word, and export_ids_untagged) and link_model_types_agree (the model's three functions at the export's types in the link); layout_no_fsim (no forward_simulation: malloc is public in the link only), export_runs_as_link_of_layout and link_lsim_of_layout at the new K52 (layout_lsim, a lean_forward_simulation, OPEN), lsim_of_ends, caller_layout and caller_runs_as_link (its premise at alloc_caller, every link); LinkPublic.link_no_fsim ($(echo $al_lp_names | wc -w) theorems of LinkPublic.v), layout_no_fsim its instance, layout_lsim_of_fsim and layout_weakening_strict (layout_lsim drops fsim_public_preserved, strictly weaker); ends with a progress premise, caller_layout at it, WeakEnds (the earlier ends and run, word for word) and ends_old; LinkPublic.link_no_inject, layout_no_inject and export_no_inject (no symbols_inject from the program to the unlinked link: malloc), export_layout_vacuous (K52 as stated is vacuous: export_dead, export_named stuck at function_entry2; lsim_of_dead, export_unl_init), export_simpl_runs_as_link_of_layout (given the OPEN export_simpl_layout_sim, K52 at SimplLocals' output); export_simpl_run (an initialized, nonstuck, terminating run of export_simpl in K52's source semantics at every link; stepK_exec_sound, runK_plus_sound, core_oracle_K, run_of_ok), simpl_E2_run (the same run of the route's E2) and simpl_E2_rn (E2 retagged and renamed by export_fwd_pairs is export_simpl at Compopts.debug tt = false); link_inj_symbol, link_inj_injective and link_inj_pub (the global injection meets symbols_inject_pub at every link), simpl_inject_pub (at export_simpl: malloc public in the unlinked link only, no symbols_inject, link_inj meets symbols_inject_pub), eventval_match_inject_pub and eventval_list_match_inject_pub, ext_inject_pub_of_silent and ext_inject_satisfiable (step (3)'s premise with the route's other external premises); $(echo $al_names | wc -w) theorems in fail mode with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for al_n in malloc_at_link alloc_ctor_externals_link alloc_link_exists alloc_link_wrapof export_named_runs_as ext_rename_satisfiable alloc_link_null_branch link_runs_at_model export_link_runs_at_model export_runs_as_link_of_layout link_model_types_agree layout_no_fsim lsim_of_ends link_lsim_of_layout caller_layout caller_runs_as_link layout_lsim_of_fsim layout_weakening_strict export_fsim_false ends_old layout_no_inject export_no_inject lsim_of_dead export_dead export_unl_init export_layout_vacuous export_simpl_ok simpl_link_exists export_simpl_runs_as_link_of_layout entry2_exec_sound step_entry_other stepK_exec_sound runK_sound runK_plus_sound debug_oracle_sound kt_core_sg core_exec_K core_oracle_K run_of_ok export_simpl_run_ok export_simpl_run simpl_E2_exists simpl_E2_run simpl_E2_rn link_inj_symbol link_inj_injective link_inj_pub simpl_inject_pub eventval_match_inject_pub eventval_list_match_inject_pub ext_inject_pub_of_silent ext_inject_satisfiable; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocLink_$al_n.txt" | tail -1)"; done))"
echo "alloc inject: ok, AllocInject.v in fail mode; link_inj is Transport.j0 at every name (link_inj_j0; AllocLink.link_inj_def is the definition); link_init_inject (Transport.init_inject at every program and every link whose unlinked program has each of its definitions at its name; S_fun by TransportCheck.stmt_refs_ok, S_ext and S_var at the set of every name; no premise on public symbols), simpl_defs_agree (computed) and simpl_init_inject (the initial memories of export_simpl and of the unlinked link exist and are related by link_inj, every link), simpl_init_public (with symbols_inject_pub, and no symbols_inject, at the same two environments: LinkPublic.v's case does not arise), init_mem_defs and E2_init_inject (the route's E2 at Compopts.debug tt = false); model_K_core, model_K_hb and model_K_mi (each of the model's contracts in the link has the outcomes of its specification: AllocModel.core_back_at, hb_back_at and mi_back_at back, core_run, hb_run and mi_run forth), void_result_inject, model_kt_inj (each contract of model_kt p meets Transport.kind_inj between every two programs, by alloc_init_inj and readonly_inj), model_kt_step (a Transport.match_states pair at a call of a model external steps by its contract to a matching return state), simpl_initial_match (the initial states of export_simpl and of the unlinked link match, Transport.initial_match), bind_parameter_temps_inject, match_kfree and entry2_match (function_entry2 along match_states: the injection extended through the fresh allocations of the locals, Transport.alloc_variables_inject), model_step_match (every stepK (model_kt p) function_entry2 step from a state that is not an external call or calls a model external, every two programs with one composite environment), model_star_match (its runs), simpl_comp_env (the composite environment of the unlinked link is export_simpl's, link_program_types and simpl_types_link computed), simpl_layout_of_cover (export_simpl_layout_sim, K52, from its one remaining premise at every link: simpl_cover, every reachable state of export_simpl not an external call outside model_kt p or a builtin; OPEN); $(echo $al_ai_names | wc -w) theorems in fail mode with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for al_n in link_init_inject simpl_defs_agree simpl_init_inject simpl_init_public E2_init_inject model_kt_inj model_kt_step simpl_initial_match entry2_match model_step_match model_star_match simpl_comp_env simpl_layout_of_cover; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocInject_$al_n.txt" | tail -1)"; done))"
echo "alloc inject (coverage): ok, AllocInject.v's determinacy section in fail mode (CompCert proves semantics_determinate for Cminor and Asm only): load_bitfield_det, store_bitfield_det, deref_loc_det, assign_loc_det, alloc_variables_det, function_entry2_det, eval_det and eval_exprlist_det (Clight's expressions, lvalues, stores and entries have one outcome), initial_state_det (one initial state per program), step_det (Clight's step is deterministic at every state that is not an Sbuiltin or a Callstate of an External, every entry with one outcome), stepK_clight_inv, stepK_ext_inv and stuck_no_step (SemK.stepK's cases), core_exec_alloc and core_oracle_exact (the core's contract in model_kt has one outcome, core_oracle's), stepK_exec_det (at a builtin-free state every stepK step is stepK_exec's answer) (assumptions:$(for al_n in eval_det step_det initial_state_det core_oracle_exact stepK_exec_det; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocInject_$al_n.txt" | tail -1)"; done))"
echo "alloc inject (at Compopts.debug tt = false): ok, det_run_cover (where the computed check det_run holds from a state, every state that SemK.stepK reaches from it, every run and every outcome of every contract, is not an external call or calls an external with a contract in the table: every table, ge and sound, exact oracles), det_ok_nodebug (the check computed at export_simpl), simpl_cover_nodebug (simpl_cover p at every link p of the model with export_simpl), export_simpl_layout_sim_nodebug (K52 at Compopts.debug tt = false, simpl_layout_of_cover at simpl_cover_nodebug); simpl_cover_debug_false (at Compopts.debug tt = true a run of export_simpl reaches an EF_debug builtin, so simpl_cover p is false at every link: this coverage does not give K52 with debug enabled; AllocRoute.v does) (assumptions:$(for al_n in det_run_cover simpl_cover_nodebug export_simpl_layout_sim_nodebug simpl_cover_debug_false; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocInject_$al_n.txt" | tail -1)"; done))"
echo "alloc inject (at both values of Compopts.debug): ok, AllocInject.v's last section in fail mode; is_debug_inv, ext_sim_debug (Transport.ext_sim at every EF_debug: extcall_debug_sem is silent and takes every argument list, so the same injection and memory answer it; every two programs, every flag and name set), cover_dbg (no_ext, not kfree, or an EF_debug builtin), model_step_match_dbg (model_step_match's statement at cover_dbg: an EF_debug builtin steps along match_states by Transport.step_adm with ext_sim_debug), simpl_layout_of_cover_dbg (export_simpl_layout_sim, K52, from simpl_cover_dbg at every link), step_debug_inv (Clight's step at an EF_debug builtin has one outcome, E0 and Sskip with Vundef, every program), stepK_exec_det_dbg (stepK_exec_det at builtin-free and EF_debug states), det_run_dbg_cover, det_ok_dbg_simpl (the check computed at export_simpl at both values of Compopts.debug), simpl_cover_dbg_all (simpl_cover_dbg p at every link p of the model with export_simpl, no premise on Compopts.debug), export_simpl_layout_sim_holds (K52, no premise) and export_simpl_runs_as_link (AllocLink.export_simpl_runs_as_link_of_layout with K52 discharged) (assumptions:$(for al_n in ext_sim_debug model_step_match_dbg simpl_layout_of_cover_dbg step_debug_inv stepK_exec_det_dbg det_run_dbg_cover det_ok_dbg_simpl simpl_cover_dbg_all export_simpl_layout_sim_holds export_simpl_runs_as_link; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocInject_$al_n.txt" | tail -1)"; done))"
echo "alloc route: ok, AllocRoute.v in fail mode; readonly_se, k_inject_iff, model_kt_k_inject (each of the model's three contracts injects, SemKSimpl.k_inject, at every link of the model with every program), model_simpl_K (SemKSimpl.simpl_K_inject at model_kt p: SimplLocals in the model's contracts, every link and every program), simpl_source_runs_as_link (every program whose SimplLocals output meets K52's form runs as the link at function_entry1), export_named_runs_as_link (its instance at export_named, no premise), export_simpl_kt_none and export_simpl_terminates_K (no other contract of model_kt at the link, and export_simpl's run in K52's source semantics, no premise), export_simpl_link_terminates and export_simpl_link_behaves (Clight.semantics2 of every link of the model with export_simpl terminates with trace E0 and value 7, no premise; Clight level, no assembly program) (assumptions:$(for al_n in model_kt_k_inject model_simpl_K simpl_source_runs_as_link export_simpl_kt_none export_simpl_terminates_K export_named_runs_as_link export_simpl_link_terminates export_simpl_link_behaves; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocRoute_$al_n.txt" | tail -1)"; done))"
echo "alloc asm: ok, AllocAsm.v in fail mode; link_asm_behaves (ClightBackendSemantics.v's back_program_correct at the link: CompCert's passes from Cshmgen on, every program, checked by run.sh's cbs_names block; at every link p of the model with export_simpl and every tp with back_program p = OK tp, Asm.semantics tp has the behavior Terminates E0 (Int.repr 7) and no other; its premise is that compilation equation, PREMISES K55, OPEN; one link compiled as one Clight program) (assumptions:$(for al_n in $al_aa_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocAsm_$al_n.txt" | tail -1)"; done))"
echo "asm rename: ok, AsmRename.v in fail mode; asm_rename_sim (Globals.v's globals_sim at CompCert's x86 assembly: every bijection b of identifiers and every two assembly programs p and tp with tp equal to p renamed by fw b, match_asm_rn, Asm.semantics tp through Globals.rn_sem b simulates Asm.semantics p in lock step, under Globals.ext_rename (fw b), PREMISES K51), asm_rename_terminates (a terminating run of p is one of tp with the trace renamed), terminates_of_behaves (every semantics), output_trace_rtr (every map) and asm_rename_behaves (the behavior Terminates t r of p, t an output trace, gives tp the behavior Terminates (rtr (fw b) t) r and no other), asm_rename_match (asm_rename (fw b) p is p renamed, every p) ($(echo $al_ar_names | wc -w) theorems; assumptions:$(for al_n in asm_rename_sim asm_rename_terminates terminates_of_behaves asm_rename_behaves; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AsmRename_$al_n.txt" | tail -1)"; done))"
echo "alloc sep: ok, AllocSep.v in fail mode; back_separate_list (CompCert's separate compilation from Cshmgen on: the assembly units of linkable Clight units link, and the linked Clight program is simulated by the linked assembly program, every nonempty list of units), link_list_two, layout_separate_asm_behaves (at every unit q with K52's form, every link of the model with q without another contract of model_kt and every run of q in K52's source semantics to an output trace t and a value r, when back_program AllocModelC.prog = OK tm, PREMISES K56, and back_program q = OK tq, PREMISES K58, both OPEN, tm and tq link and the linked program has the behavior Terminates t r and no other), layout_separate_premises_hold (its premises other than K56 and K58 hold together at export_simpl, E0 and 7, no premise) and separate_link_asm_behaves (its instance at export_simpl: when back_program AllocModelC.prog = OK tm, PREMISES K56, and Compiler.transf_clight_program export_named = OK te, PREMISES K57, both OPEN, tm and te link and the linked program has the behavior Terminates E0 (Int.repr 7) and no other; the two units of the one link); layout_separate_asm_behaves_rn (layout_separate_asm_behaves with the linked program renamed: at every bijection b of identifiers, under Globals.ext_rename (fw b), PREMISES K51, every renaming of it by fw b, AsmRename.match_asm_rn, has the behavior Terminates (rtr (fw b) t) r and no other) and separate_link_asm_behaves_ccomp (separate_link_asm_behaves's linked program renamed back to ccomp's identifiers of the export, AsmRename.asm_rename at AllocLink.export_back_pairs, under K51 at that bijection, has the behavior Terminates E0 (Int.repr 7) and no other; ccomp's own assembly of E2 is not covered) (assumptions:$(for al_n in $al_as_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocSep_$al_n.txt" | tail -1)"; done))"
echo "asm rename link: ok, AsmRenameLink.v in fail mode; varinit_rn, fundef_rn, vardef_rn, def_rn and merge_rn (CompCert's linkers of initial data, function definitions, variables, global definitions and optional definitions commute with the renaming, every map of identifiers), defmap_rn and elements_rn (every bijection), link_rename (at every bijection b, two assembly programs that link to tp, renamed by fw b, link to a program that is asm_rename (fw b) tp up to the order of its definitions, perm_defs: Linking.link_prog lists the definitions in PTree.elements' order, so the two orders may differ) and ccomp_link_asm (one program: under K56, K57, K60 (ccomp's assembly of ExportWrapOfWrap.prog is te renamed back to ccomp's identifiers) and K51, all OPEN, every assembly program that ccomp's Clight compiler gives from ExportWrapOfWrap.prog links with the model's renamed to a program that is, up to that order, the renamed link that separate_link_asm_behaves_ccomp gives the behavior Terminates E0 (Int.repr 7) and no other; the linked program's own behavior is not proved: that needs a simulation through a permutation of the global blocks) ($(echo $al_rl_names | wc -w) theorems; assumptions:$(for al_n in link_rename ccomp_link_asm; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AsmRenameLink_$al_n.txt" | tail -1)"; done))"
echo "builtin inject: ok, BuiltinInject.v in fail mode; glob_inject_incr (glob_inject j ge tge at every growth j' of j, inject_incr j j'), symbol_address_glob, eval_builtin_arg_inject and eval_builtin_args_inject (Events.v's values of a builtin argument, or of a list of them, at ge, e, sp and m inject by j into values at tge, e', sp' and m', under glob_inject j ge tge, e x injecting into e' x at every x, sp into sp' and Mem.inject j m m': every memory injection j, argument type, two symbol environments, locations, stack pointers, memories and builtin argument; CompCert's eval_builtin_arg_inject in Unusedglobproof.v is RTL's case at a stack block at offset 0), glob_inject_init (glob_inject and Mem.inject hold together at the flat injection of every program's initial memory) ($(echo $al_bi_names | wc -w) theorems; assumptions:$(for al_n in $al_bi_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-BuiltinInject_$al_n.txt" | tail -1)"; done))"
echo "perm defs (committed): ok, PermDefs.v in fail mode; at every two programs p and q of every language (AST.program F V) whose definitions are a permutation of each other, with the same public names and no name defined twice: norepet_perm, perm_norepet and perm_defmap (q defines no name twice either, and the two programs have the same definition at every name), perm_symbol (a name has a block in one global environment iff it has one in the other), perm_meminj_eq, perm_meminj_invert, perm_meminj_some, perm_meminj_onto, perm_meminj_def and perm_meminj_invert_def (perm_meminj, the block of a name in p to the block of that name in q at offset 0, relates blocks with the same definitions), perm_symbols_inject (Events.symbols_inject at perm_meminj), perm_genv_next (the same next block), perm_bytes_inject, perm_mem_inj, perm_mem_inject and perm_init_mem (when p has an initial memory m, q has one, tm, and perm_meminj injects m into tm) ($(echo $al_pd_names | wc -w) theorems; assumptions:$(for al_n in perm_symbols_inject perm_genv_next perm_init_mem; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermDefs_$al_n.txt" | tail -1)"; done))"
echo "perm init: ok, PermInit.v in fail mode; perm_init (every two programs p and q of every language whose definitions are a permutation of each other, with the same public names and no name defined twice: when p has the initial memory m, q has an initial memory tm with the same next block, PermDefs.perm_meminj p q injects m into tm, glob_inject and symbols_inject hold at it, and it is a bijection between the valid blocks of m and of tm at offset 0), perm_glob_inject, perm_meminj_inj, perm_meminj_below, perm_find_def_sep; glob_sep_refl, glob_sep_step, glob_sep_alloc, glob_sep_below, symbols_inject_sep and glob_inject_sep (every injection that grows j0 above the global blocks keeps symbols_inject and glob_inject) ($(echo $al_pi_names | wc -w) theorems; assumptions:$(for al_n in $al_pi_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermInit_$al_n.txt" | tail -1)"; done))"
echo "perm step: ok, PermStep.v in fail mode; builtin_step_inject_of_props and external_step_inject_of_props (every Asm builtin step and every external-function step at ge is a step at tge from every state related by j, glob_sep ge tge j0 j, Mem.inject and regset_inject, to a state related by a larger injection, under PermExt.v's ext_props_over external_functions_sem inline_assembly_sem, Events.v's two property axioms as a premise; Events.v's public-symbol and volatile-block conditions by symbols_inject_sep, the arguments by eval_builtin_args_inject and extcall_arguments_inject, the call by external_call_inject_of_props and PermExt.v's external_call_props and external_call_nextblock_of_props) and the rest against compose/trusted-assumptions.txt; builtin_step_inject, external_step_inject and external_call_inject (the statements, at the two axioms) against log/trusted-compiled.txt; final_state_inject, perm_step_premises and perm_initial_inject (every premise and the initial states at perm_meminj p q, the same main), perm_ex_premises and perm_ex_initial (NON-VACUITY: two concrete programs) ($(echo $al_ps_names | wc -w) theorems; assumptions:$(for al_n in $al_ps_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermStep_$al_n.txt" | tail -1)"; done))"
echo "perm strict: ok, every Theorem, Lemma and Corollary of BuiltinInject.v ($(echo $al_bi_names | wc -w)), PermDefs.v ($(echo $al_pd_names | wc -w)), PermInit.v ($(echo $al_pi_names | wc -w)), PermExt.v ($(echo $al_pe_names | wc -w); with ext_props_over, external_call_props, builtin_or_external_props, external_call_nextblock_of_props and ext_props_satisfiable, NON-VACUITY: two families with ext_props_over and ext_zero_over) and PermStep.v ($(( $(echo $al_ps_names | wc -w) - $(echo $al_ps_kept | wc -w) )) of $(echo $al_ps_names | wc -w)) against compose/trusted-assumptions.txt, without Events.v's external_functions_properties and inline_assembly_properties; PermStep.v's $al_ps_kept (the statements) refused by it with exactly those two (assumptions/not in the list:$(for al_n in $al_ps_kept; do printf ' %s %s' "$al_n" "$(sed -n '1s/.*: \([0-9]*\) assumptions, \([0-9]*\) not in .*/\1\/\2/p' "log/strict-PermStep_$al_n.txt")"; done))"
echo "perm ext props: ok, PermExtProps.v in fail mode, every Theorem, Lemma and Corollary ($(echo $al_pp_names | wc -w)) against compose/trusted-assumptions.txt; ext_zero_over_not_of_properties (families ES and IA with ext_props_over ES IA, Events.v's extcall_properties at every name and signature, and not ext_zero_over ES IA: nb_sem, which adds an empty block and returns the pointer to it at the block's number as offset, has extcall_properties at malloc's signature (nb_sem_ok) and fails ext_zero (nb_sem_not_ext_zero); with PermExt.v's ext_props_satisfiable, ext_zero_over is independent of ext_props_over; not refuted at CompCert's own families external_functions_sem and inline_assembly_sem, where it stays OPEN)"
echo "perm ext: ok, PermExt.v in fail mode; extcall_zero_delta_of_over (ext_zero_over external_functions_sem inline_assembly_sem gives extcall_zero_delta, the premise of PermAsm.v: external_call at a zero-offset injection gives a zero-offset one; volatile load and store, free, memcpy, annot, annot_val, debug and the known builtins add no block (ext_zero_no_alloc), malloc maps its block at offset 0 (ext_zero_malloc)), ext_zero_over_use (D: with the converse at EF_external and EF_inline_asm, ext_zero_over at CompCert's two families is equivalent to extcall_zero_delta), ext_zero_satisfiable (NON-VACUITY: families with extcall_properties at every name and signature and ext_zero_over, ES := malloc_family (malloc at malloc's signature, at every name) and IA := no_call; a satisfiability instance, not a discharge at CompCert's families) ($(echo $al_pe_names | wc -w) theorems; assumptions:$(for al_n in $al_pe_names; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermExt_$al_n.txt" | tail -1)"; done))"
echo "perm asm: ok, PermAsm.v in fail mode against compose/trusted-assumptions.txt (without Events.v's external_functions_properties and inline_assembly_properties: glob_next gives the next blocks after a call from the injection, by genv_block_symbol); perm_asm_sim (every two x86-64 Asm programs p and q whose definitions are a permutation of each other, with the same public names and main and no name defined twice: under extcall_zero_delta, forward_simulation (Asm.semantics p) (Asm.semantics q)), perm_asm_sim_over (the same under ext_zero_over external_functions_sem inline_assembly_sem, OPEN at CompCert's two families), exec_instr_inject, perm_initial_states, perm_final_states and perm_step (every instruction, builtin and external-function step, the initial and final states); perm_asm_sim_prog and perm_step_of (the same with ext_zero at the external functions of p only, prog_efs p) ($(echo $al_pa_names | wc -w) theorems; assumptions:$(for al_n in perm_asm_sim perm_asm_sim_over perm_asm_sim_prog; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermAsm_$al_n.txt" | tail -1)"; done))"
echo "perm prog: ok, PermProg.v in fail mode against compose/trusted-assumptions.txt; ext_ok p (Events.v's extcall_properties and PermExt.v's ext_zero at every external function of p (PermAsm.v's prog_efs p) that is not ef_safe: EF_external, EF_inline_asm, unknown builtins) and ext_ok_all (then at every external function of p), asm_determinate_prog (EVERY program p whose external functions have extcall_properties: Asm.semantics p is determinate, without Events.v's two property axioms), ef_safe_ok and prog_safe_ok (EVERY program whose external functions are all ef_safe, a computation: no EF_external, no EF_inline_asm, only known builtins, has ext_ok), ext_ok_of_over (EVERY program has ext_ok under PermExt.v's ext_props_over and ext_zero_over at CompCert's two families, both OPEN there), prog_efs_perm and ex1_ok (NON-VACUITY, ONE PROGRAM: malloc, memcpy and free) ($(echo $al_pg_names | wc -w) theorems; assumptions:$(for al_n in asm_determinate_prog prog_safe_ok ext_ok_of_over ex1_ok; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermProg_$al_n.txt" | tail -1)"; done))"
echo "perm link: ok, PermLink.v in fail mode; ccomp_link_asm_behaves_prog (ONE PROGRAM: under ccomp_link_asm's premises K56, K57, K60 (OPEN) and K51 (SATISFIABLE) only: the link tp' of the model's assembly renamed by G with ccomp's assembly of the export exists and, when PermProg.v's ext_ok tp' holds (OPEN: tp' has EF_external definitions), has the behavior Terminates E0 (Int.repr 7) and no other), perm_terminates_prog (EVERY two programs, under ext_ok, against compose/trusted-assumptions.txt), ccomp_link_asm_behaves and perm_terminates (the statements, under extcall_zero_delta (OPEN), their corollaries at Events.v's external_call_spec; perm_terminates refused by compose/trusted-assumptions.txt with exactly Events.v's two property axioms), fsim_terminates and link_norepet ($(echo $al_pl_names | wc -w) theorems; assumptions:$(for al_n in ccomp_link_asm_behaves_prog ccomp_link_asm_behaves perm_terminates_prog perm_terminates; do printf ' %s %s' "$al_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-PermLink_$al_n.txt" | tail -1)"; done))"
includes=$al_includes0
cd "$root" || exit 1
