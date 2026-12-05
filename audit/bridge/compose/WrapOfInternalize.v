(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * wrapOf's field entry along the route at Clight's semantics2

    [ContractEntry.wrapof_field_behaves] takes the project's record
    [BackendCertificateSemantics.lean_forward_simulation] from [Clight.semantics1 cq] to the
    assembly, not CompCert's [forward_simulation], where [cq] is the translation of wrapOf's
    field entry and [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set] are external
    functions of [cq].  The incoming simulation of both theorems here is a premise ([FR] in the
    proofs), the project's [lean_forward_simulation] from [Clight.semantics1 cq] to
    [Clight.semantics1] of [E] with [lean_alloc_ctor]'s body replaced by an external, and no
    proof constructs it yet.  This file states its conclusion at a
    compiled program [E] that has the real body of [lean_alloc_ctor], along
    [CallsAdmitted.ctor_route]: SimplLocals translates [E] to [E2], whose body at
    [lean_alloc_ctor] meets the field [alloc_init_sem ctor_spec] at [function_entry2] with the
    exact final memory, and CompCert's compiler compiles [E] to the assembly [tp]
    ([Compiler.transf_clight_program E = OK tp]: CompCert's own proofs of SimplLocals and of
    the passes from Cshmgen on, ClightBackendSemantics.v's [simpl_correct] and [back_correct],
    give the simulations, and [Asm.semantics_determinate] the determinacy of the assembly).

    - [wrapof_field_route]: [wrapof_field_behaves] with its simulation premise at [cq]
      replaced by the facts of the route at [E], the front-end comparison
      [BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq)
      (Clight.semantics1 (ext_prog t E))] (the project's record, without CompCert's
      [fsim_public_preserved], which [WrapOfComparison.wrapof_export_comparison_false] shows
      false at the export), where
      [ext_prog t E] is [E] with the body of [lean_alloc_ctor] replaced by the external
      [ctor_ef] (the comparison with the helpers' bodies replaced by externals), and the
      compilation of [E] (never of [E2] or [ext_prog t E]).

    - [wrapof_export_route]: its instance at [E] = ccomp's export of WrapOfWrap.c
      ([HelperExports.ExportWrapOfWrap.prog]: wrapOf's emitted C, build/frontend/c/WrapOf.c,
      and a main that returns the field of wrapOf at the word 7, the C text of
      [wrapOfFieldMain 7]; helper_exports.sh writes it) and the word 7.  SimplLocals
      succeeds at the export (by computation), and the facts at [E2] (distinct names, the
      body at [lean_alloc_ctor] and its field, [prog_ok ctor_adm]) are discharged by
      [HelperExports.CtorWrapOfWrap.alloc_ctor_export] and
      [HelperExports.AdmWrapOfWrap.export_check] (computation at the export).

    Scope: one program, wrapOf's field entry at every word [x] ([wrapof_field_route], a
    compiled [E]) and at the word 7 compiled as the export ([wrapof_export_route]).  Premises
    of both: the runtime, initializer and helper records, the bound statement
    [Box FieldRunsOfRules] and the front-end comparison (no file proves it yet); the
    conclusion holds at the assembly [tp] of each compilation of [E].  [extcall_properties] at
    [lean_alloc_ctor] (through [InternalizeOn.ext_meets_on]) is CompCert's
    [Events.external_functions_properties] inside [CallsAdmitted.ctor_route]. *)

From Stdlib Require Import String.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Clight Globalenvs Events
  Smallstep.
From compcert Require Behaviors Asm SimplLocals Compiler.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Expr Bridge.Function Bridge.Program.
Require Import Bridge.Internalize Bridge.InternalizeOn.
Require Bridge.EvalExpr Bridge.CallsAdmitted Bridge.LeanRuntimeContracts
  Bridge.LeanRuntimeHelpers Bridge.BackendCertificateSemantics Bridge.ContractEntry.
Require HelperExports.ExportWrapOfWrap HelperExports.CtorWrapOfWrap HelperExports.AdmWrapOfWrap.
From Frontend Require LeanSim.

(** The input of wrapOf's field entry at the word [x]: [ContractEntry.wrapof_field_behaves]'s.  The
    imported constants are named by their paths in Bridge.ImportStep (no module alias, so the
    import flags of Print Assumptions name no alias of this file). *)
Definition wrapof_input x :=
  Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram
    Bridge.ImportStep.BridgeWrapOf_wrapOfInput Bridge.ImportStep.BridgeShortPath_entryIdentifier
    (Bridge.ImportStep.BridgeWrapOf_wrapOfFieldMain x).

(** WRAPOF'S FIELD ENTRY AT A COMPILED PROGRAM WITH THE REAL BODY OF [lean_alloc_ctor]: under the
    premises of [ContractEntry.wrapof_field_behaves] (the three contract records and the bound
    statement [FieldRunsOfRules]), the translation [cq] of wrapOf's field entry exists.  Let SimplLocals
    translate a program [E] to [E2], let [E2]'s definitions have distinct names, let [E2]
    define [i] as an internal function [f] whose body meets the field [alloc_init_sem
    ctor_spec] at [function_entry2] at every symbol environment, and let [E2] with the external
    [ctor_ef] at [i] pass [prog_ok ctor_adm].  Then the assembly [tp] of every compilation of
    [E] ([Compiler.transf_clight_program E = OK tp]) behaves as [Terminates E0 x] and has no
    other behavior, given that [Clight.semantics1 cq] is simulated by [Clight.semantics1] of [E]
    with the external at [i] (the front-end comparison).  The proof composes the front-end
    comparison with [CallsAdmitted.ctor_route] (CompCert's proofs at [E]'s compilation) by
    [LeanSim.lean_compose_fsim] and gives the composite to [wrapof_field_behaves],
    with [Asm.semantics_determinate].  One program, every word. *)
Theorem wrapof_field_route x inits init_run mark_run io_error :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  exists cq, program_of_lean (wrapof_input x) = OK cq /\
  forall (E E2: Clight.program) i f tp,
  SimplLocals.transf_program E = OK E2 ->
  list_norepet (prog_defs_names E2) ->
  (prog_defmap E2) ! i = Some (AST.Gfun (Ctypes.Internal f)) ->
  (forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (Clight.globalenv E2)) ->
  CallsAdmitted.prog_ok CallsAdmitted.ctor_adm
    (CallsAdmitted.ext_prog ((i, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil) E2) = true ->
  BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq)
    (Clight.semantics1 (CallsAdmitted.ext_prog ((i, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil) E)) ->
  Compiler.transf_clight_program E = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean x)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean x)).
Proof.
  intros Rc Mi Rh F.
  destruct (ContractEntry.wrapof_field_behaves x inits init_run mark_run io_error Rc Mi Rh F)
    as (cq & Q & B).
  exists cq. split; [exact Q|]. intros E E2 i f tp T NR DM BM OK FR C.
  apply B; [|exact (Asm.semantics_determinate tp)].
  exact (LeanSim.lean_compose_fsim _ _ _ FR
    (CallsAdmitted.ctor_route E E2 i f tp Rc T NR DM BM OK C)).
Qed.

(** WRAPOF'S FIELD ENTRY AT THE WORD 7, COMPILED AS CCOMP'S EXPORT: [wrapof_field_route] at the
    word 7 ([uint32_to_lean (Int.repr 7)]) and at [E] = [HelperExports.ExportWrapOfWrap.prog],
    ccomp's export of wrapOf's emitted C with a main that returns the field of wrapOf at 7.
    SimplLocals translates the export to some [E2]; [E2] defines [lean_alloc_ctor] as an
    internal function [f] (with the real body); and the assembly [tp] of every compilation of
    the export ([Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp])
    behaves as [Terminates E0 (Int.repr 7)] and has no other behavior, given that
    [Clight.semantics1 cq] is simulated by [Clight.semantics1] of the export with the external
    [ctor_ef] at [lean_alloc_ctor] (the front-end comparison).  The facts at [E2] that [wrapof_field_route]
    takes (distinct names, the field of [f] at [function_entry2], [prog_ok ctor_adm]) are
    [CtorWrapOfWrap.alloc_ctor_export] and [AdmWrapOfWrap.export_check].  One program, one
    word. *)
Theorem wrapof_export_route inits init_run mark_run io_error :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  exists cq, program_of_lean (wrapof_input (uint32_to_lean (Int.repr 7))) = OK cq /\
  exists E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 /\
  exists f, (prog_defmap E2) ! HelperExports.ExportWrapOfWrap._lean_alloc_ctor =
    Some (AST.Gfun (Ctypes.Internal f)) /\
  forall tp,
  BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq)
    (Clight.semantics1 (CallsAdmitted.ext_prog
      ((HelperExports.ExportWrapOfWrap._lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil)
      HelperExports.ExportWrapOfWrap.prog)) ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK tp ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros Rc Mi Rh F.
  destruct (wrapof_field_route (uint32_to_lean (Int.repr 7)) inits init_run mark_run io_error
    Rc Mi Rh F) as (cq & Q & R).
  rewrite uint32_of_to in R.
  exists cq. split; [exact Q|].
  destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [E2|m] eqn:T;
    [|vm_compute in T; discriminate T].
  exists E2. split; [reflexivity|].
  destruct (HelperExports.CtorWrapOfWrap.alloc_ctor_export E2 T init_run mark_run io_error Rh)
    as (f & (b & S & P) & BM).
  assert (DM: (prog_defmap E2) ! HelperExports.ExportWrapOfWrap._lean_alloc_ctor =
    Some (AST.Gfun (Ctypes.Internal f))).
  { apply Genv.find_def_symbol. exists b. split; [exact S|]. apply Genv.find_funct_ptr_iff. exact P. }
  pose proof (HelperExports.AdmWrapOfWrap.export_check E2 T) as C. rewrite DM in C.
  cbv beta iota in C. apply andb_prop in C. destruct C as (NR & OK).
  exists f. split; [exact DM|]. intros tp FR C.
  apply (R HelperExports.ExportWrapOfWrap.prog E2 HelperExports.ExportWrapOfWrap._lean_alloc_ctor f tp T);
    [| exact DM | exact BM | exact OK | exact FR | exact C].
  destruct (list_norepet_dec ident_eq (prog_defs_names E2)); [assumption | discriminate NR].
Qed.
