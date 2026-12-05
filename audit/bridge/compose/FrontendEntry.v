(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The front end at every imported entry and every table of admitted externals: from
    [Entry.RunsAt] to ccomp's assembly

  An imported entry [e] (compose/GeneralEntryStatement.lean, [BridgeGeneralEntry.Entry]: an
  input, an entry identifier, the C0 wrapper [ShortPath.entry_function e] and a word) has the
  entry program [entry_program e], the bridge's translation of [zeroParameterProgram] at [e]'s
  input and [entry_function e] (our Clight program of the emitted C with the C0 [main]).  Every
  theorem here is stated at a table [A] of admitted external functions and a family [rt] of
  Lean runtimes (one at each Clight program, as in [ShortPath.entry_runs_terminates]) that
  meets [A] ([runtime_meets A rt]: at each external of [A] the Lean step at [rt cq] is one of
  CompCert's steps in [cq]), so an entry whose run calls the externals of [A] is an instance
  (L5's second part); the boolean checks are [entry_check_adm_b A e] (the bridge
  check with the externals of [A] admitted), [entry_chain_adm_b A e Eall] (the entry chain)
  and [TransportCheck.adm_ext_b A Ern] (the renaming of globals).
  [entry_compiled_at], the theorem of c5.sh's rows, is the instance at the runtime [no_runtime]
  from [Entry.Runs e] (every runtime), which meets every table (L5); [entry_compiled]
  is it at the empty table: tier 1, so its instances call no external function and run no
  builtin.
  compose/FrontendTable.v gives the instance at the contract runtime of a table of contracts
  ([ContractEntry.contract_runtime T]), whose premise at [A] is [ContractEntry.table_allows T]
  at each external of [A].  For every entry [e], table [A], runtime family [rt] and every
  three Clight programs [Eall], [Ern] and [E] (at a row of the entry table: ccomp's export of
  the C0 wrapper with its tags renamed, the same with C4's tags renaming, and the export
  itself; c5.sh checks their bytes), this file proves (all instances, not one example):

  - [entry_program_cenv]: a translation of the entry program gives [e]'s input CompCert's
    composite environment (the premise [C] of [ShortPath.entry_runs_terminates]);
  - [entry_check_terminates]: [runtime_meets A rt], [Entry.RunsAt e (rt cq)] at every
    translation [cq] and [entry_check_adm_b A e] ([EntryCheck.entry_check] at [e]'s input and
    C0 wrapper with the externals of [A] admitted, [TransportCheck.ef_in A], a boolean) give
    the run of the translation to [e]'s word ([entry_word e]) with the empty trace
    ([ShortPath.entry_runs_terminates] at the check [ef_in A] and [rt]);
  - [entry_export_terminates]: with [entry_chain_adm_b A e Eall] (a boolean:
    TransportCheck's entry chain [chain_adm_b A] from the translation [cq] to [Eall], that is
    the composite tables by [Cenv.defs_ok_b], T3's checks at [A] and [Skip.check_norm], and
    [MainCheck.main_call_adm_b A] at [main_swap (with_types cq Eall) Eall] and [Eall];
    [entry_chain_b] is it at the empty table) and a list [rows] that meets [Transport.row_ok]
    at every pair of programs and lists each external of [A], [Eall] itself terminates with
    [E0] and [entry_word e] ([TransportCheck.chain_terminates_adm],
    [MainCheck.main_call_adm_b_terminates]);
  - [entry_export_behaves]: with C4's two renaming checks [Tags.check_tags mt Eall Ern] and
    [Globals.check_rn m Ern E], [Inject.side_b Ern Ern] and [TransportCheck.adm_ext_b A Ern]
    (every external function reachable from [Ern]'s [main], and every builtin run there, is in
    [A]), [Globals.ext_rename_at] at [A] for [check_rn]'s renaming, a forward simulation of [E]
    by an assembly [tp] and the determinacy of [tp]'s semantics, [tp] terminates with [E0] and
    [entry_word e] and has no other behaviour ([Tags.check_tags_sim],
    [TransportCheck.NoExtRn.rn_terminates_adm]).  It is the step that needs nothing from
    CompCert's proofs: its assumptions are all in compose/trusted-assumptions.txt;
  - [entry_compiled_adm]: the same at every assembly [tp] with
    [Compiler.transf_clight_program E = OK tp], by CompCert's own proofs.  The simulation is
    [ClightBackendSemantics.lean_transf_clight_program_correct] (audit/compcert: CompCert 3.18's
    pass theorems composed, no premise) and the determinacy is CompCert's
    [Asm.semantics_determinate] (x86/Asm.v:1177);
  - [entry_compiled_at], THE FRONT-END THEOREM OF THE ROWS (L5): [entry_compiled_adm]
    at the runtime [no_runtime], which meets every table [A]
    ([External.step1_lean_matched_no_runtime]: a Lean run at [no_runtime] calls no runtime
    function), where [Entry.Runs e] gives [Entry.RunsAt] at [no_runtime].  The externals of [A]
    may be reachable from [Ern]'s [main] ([TransportCheck.adm_ext_b A Ern]); [rows], the
    inclusion and [ext_rename_at] at [A] stay premises (at a nonempty table they are met by one
    external semantics with CompCert's [extcall_properties]: compose/FrontendTable.v's
    [big_nat_satisfiable] at [lean_big_usize_to_nat]);
  - [entry_compiled]: [entry_compiled_adm] at the empty table ([TransportCheck.noext_b Ern],
    tier 1: no function reachable from [Ern]'s [main] is external or runs a builtin) and the
    runtime [no_runtime], where [runtime_meets], [rows], the inclusion and [ext_rename_at] hold
    with no premise (the statement of [entry_compiled_at] at [A = nil], without the External.L
    import flags of [step1_lean_matched_no_runtime]).

  The same four steps hold at every C0 main, not only an entry's wrapper:
  [main_check_terminates], [main_export_terminates], [main_export_behaves] and
  [main_compiled_adm] are stated at an input [i], an entry identifier [x], a C0 [main] and a
  word [w] (the translation [main_program i x main] of [zeroParameterProgram i x main], the
  run [MainRunsAt i x main w] at [rt], the checks [main_check_adm_b A i main] and
  [main_chain_adm_b fb A i x main Eall]), and the [entry_*] theorems are their instances at
  [e]'s input, identifier, wrapper and word.  compose/FrontendTable.v applies
  [main_check_terminates] to WrapOf's field main, which is not an entry.

  The main check of the chain is the either-main check
  [main_any_b fb] (head of this file): C0's [MainCheck.main_call_adm_b], or a second check [fb] whose soundness at [Eall],
  [main_sound_at fb A rows Eall], is a premise of [main_export_terminates],
  [main_export_behaves] and [main_compiled_adm] ([main_any_b_terminates]).  The [entry_*]
  theorems take [fb := fun _ _ => false], sound with no premise ([main_sound_at_false]);
  FrontendTable.v's [main_compiled_ext] takes every [fb], and FieldMain.v's field check
  [field_call_adm_b] (WrapOf's field main) is sound where the export's helpers run as
  lean.h's ([FieldMain.field_main_sound]).

  What stays a premise: the Lean run ([Entry.RunsAt e] at [rt], or [Entry.Runs e] in
  [entry_compiled_at] and [entry_compiled]; Lean's kernel proves it, imported), [runtime_meets A rt] (no premise at the
  empty table; FrontendTable.v reduces it to [table_allows] at the contract runtime), the
  boolean checks (c5.sh's generated file for a row computes each by [lazy] or [vm_compute] and
  applies [entry_compiled], or [entry_compiled_at] at the row's table, once) and CompCert's compilation equation
  [transf_clight_program E = OK tp] (at a row: for every [tp]).  CompCert's proofs rest on three
  axioms, Stdlib's [Eqdep.Eq_rect_eq.eq_rect_eq] (compose/ProofIrr.v proves its statement from
  [Classical_Prop.classic]) and CompCert's [Events.external_functions_properties] and
  [Events.inline_assembly_properties], and the definition of [transf_clight_program] reads
  CompCert Parameters: audit/bridge/frontend/compiler-statement.txt lists both kinds, and
  compose/run.sh checks the assumptions of [entry_compiled], [entry_compiled_at] and
  [entry_compiled_adm] in fail mode against that list and compose/trusted-assumptions.txt together (those of
  [entry_export_behaves] against the second alone).  No public-symbol equality is assumed or proved. *)

From compcert Require Import Coqlib AST Smallstep Behaviors.
From compcert Require Errors Events Integers Clight Asm Compiler.
From Bridge Require BackendCertificateSemantics ShortPath ClightBackendSemantics.
From Frontend Require Tags Globals Temps Transport FrontendCompare Inject TransportCheck.
Require Bridge.Program Bridge.EvalExpr Bridge.EntryCheck Bridge.External Bridge.KeepOpt Bridge.Layout.

Local Abbreviation LEntry := Bridge.ImportStep.BridgeGeneralEntry_Entry.
Local Abbreviation LRuntime := Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LZero := Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** * Either main by one check

    [main_any_b fb A eqd p q]: [MainCheck.main_call_adm_b A eqd p q] (C0's main,
    [return (int)g(al); return z]) or a second main check [fb p q] at the same programs.
    compose/FieldMain.v's [main_any_adm_b] is it at [fb := field_call_adm_b A eqd
    obj get unbox] (the export's field main through the helpers [get] and [unbox]).  The second
    check is a parameter here, and its soundness a premise ([main_sound_at]), because this
    file is also compiled in c5.sh's certify context, which has none of the helper files
    (HelperBodies, HelperSetters1) that [field_call_adm_b] and its proof need. *)
Definition main_any_b (fb : Clight.program -> Clight.program -> bool) (A : list external_function)
    (eqd : globdef Clight.fundef Ctypes.type -> globdef Clight.fundef Ctypes.type -> bool)
    (p q : Clight.program) : bool :=
  TransportCheck.MainCheck.main_call_adm_b A eqd p q || fb p q.

(** The second check [fb] is sound at [q], the table [A] and the list [rows]: from every
    program [p] that it accepts with [q], under [q]'s composite table and [rows] meeting
    [Transport.row_ok] from [p] to [q] and listing each external of [A], every terminating run
    of [p] has the empty trace when each row is [kind_E0] and is a run of [q] with the same
    trace and result (the conclusion of [MainCheck.main_call_adm_b_terminates]).  It holds at
    [fb := fun _ _ => false] ([main_sound_at_false]) and at FieldMain.v's field check when
    [q]'s [get] and [unbox] run as lean.h's [lean_ctor_get] and [lean_unbox]
    ([FieldMain.field_main_sound]). *)
Definition main_sound_at (fb : Clight.program -> Clight.program -> bool) (A : list external_function)
    (rows : list (external_function * Events.extcall_sem)) (q : Clight.program) : Prop :=
  forall p, fb p q = true -> Ctypes.prog_comp_env q = Ctypes.prog_comp_env p ->
  Forall (Transport.row_ok p q) rows -> incl A (map fst rows) -> forall t r,
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 q) t r.

Lemma main_sound_at_false (A : list external_function) rows q : main_sound_at (fun _ _ => false) A rows q.
Proof. intros p F. discriminate F. Qed.

(** EITHER MAIN BY THE CHECK: when [main_any_b fb] holds, the composite tables are equal, a list
    [rows] meets [Transport.row_ok] from [p] to [q] and lists each external of [A], and [fb]'s
    transport holds at [p] and [q] when [fb] is the check that holds, every terminating run of
    [p] gives one of [q] with the same trace and result
    ([MainCheck.main_call_adm_b_terminates] or the premise).  Every second check, program pair
    and table. *)
Theorem main_any_b_terminates fb (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') p q :
  main_any_b fb A eqd p q = true -> Ctypes.prog_comp_env q = Ctypes.prog_comp_env p ->
  Forall (Transport.row_ok p q) rows -> incl A (map fst rows) ->
  (fb p q = true -> forall t r,
   BackendCertificateSemantics.lean_terminates (Clight.semantics1 p) t r ->
   (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
   BackendCertificateSemantics.lean_terminates (Clight.semantics1 q) t r) ->
  forall t r, BackendCertificateSemantics.lean_terminates (Clight.semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 q) t r.
Proof.
  unfold main_any_b. intros B CENV ROWS INC FB t r R.
  apply Bool.orb_true_iff in B as [M | F].
  - exact (TransportCheck.MainCheck.main_call_adm_b_terminates A rows eqd EQD p q M CENV ROWS INC t r R).
  - exact (FB F t r R).
Qed.

(** The bridge's translation of [e]'s entry program ([e]'s input with the C0 wrapper
    [ShortPath.entry_function e] appended as [main]). *)
Definition entry_program (e : LEntry) : Errors.res Clight.program :=
  Bridge.Program.program_of_lean (Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e) (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e)
    (ShortPath.entry_function e)).

(** The word of [e] as CompCert's [int]. *)
Definition entry_word (e : LEntry) : Integers.int :=
  Bridge.Expr.uint32_of_lean (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e).

(** [EntryCheck.entry_check] at [e]'s input and C0 wrapper, at a table [A] of admitted
    externals: an external function passes when it is in [A] ([TransportCheck.ef_in A]), at
    every argument and result type and calling convention.  [entry_check_b] is it at the empty
    table (no external function admitted). *)
Definition entry_check_adm_b (A : list external_function) (e : LEntry) : bool :=
  Bridge.EntryCheck.entry_check (fun ef _ _ _ => TransportCheck.ef_in A ef)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e) (ShortPath.entry_function e).

Definition entry_check_b (e : LEntry) : bool := entry_check_adm_b nil e.

(** A family [rt] of Lean runtimes, one at each Clight program, meets the table [A]: at every
    checked program [p], Clight program [cq] and external function [ef] of [A], the Lean step
    at [rt cq] from [ef]'s [Callstate] is matched by CompCert's [step1] in [cq] with the empty
    trace ([Layout.step1_lean_matched], the premise of [ShortPath.entry_runs_terminates] at
    [ef]).  Every family meets the empty table. *)
Definition runtime_meets (A : list external_function) (rt : Clight.program -> LRuntime) : Prop :=
  forall p cq ef tys ty cc vargs k m, In ef A ->
  Bridge.Layout.step1_lean_matched p (rt cq) cq (Clight.Callstate (Ctypes.External ef tys ty cc) vargs k m).

(** TransportCheck's entry chain at a table [A] of admitted externals from the translation of
    [e]'s entry program to [Eall] ([TransportCheck.chain_adm_b]), and the either-main check
    [main_any_b] at the chain's last program and [Eall], whose second check is [false]: an
    entry's [main] is C0's wrapper [ShortPath.entry_function e], and the field check of
    FieldMain.v cannot be named in c5.sh's certify context (above), so at an entry the check
    is [MainCheck.main_call_adm_b]'s.  [entry_chain_b] is it at the empty table.
    [entry_chain_adm_b A e] is [main_chain_adm_b (fun _ _ => false) A] at [e]'s input,
    identifier and wrapper (by conversion), so the [entry_*] theorems below are the [main_*]
    ones there. *)
Definition entry_chain_adm_b (A : list external_function) (e : LEntry) (Eall : Clight.program) : bool :=
  match entry_program e with
  | Errors.OK cq =>
      TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq Eall &&
      main_any_b (fun _ _ => false) A FrontendCompare.globdef_b
        (TransportCheck.main_swap (TransportCheck.with_types cq Eall) Eall) Eall
  | Errors.Error _ => false
  end.

Definition entry_chain_b (e : LEntry) (Eall : Clight.program) : bool := entry_chain_adm_b nil e Eall.

(** * The same theorems at a C0 main of any program input

    The entry theorems below are these at an entry [e]: its input, entry identifier, C0 wrapper
    [ShortPath.entry_function e] and word.  A main that is not an [Entry] (WrapOf's field main,
    compose/FrontendTable.v) takes them here. *)

(** The bridge's translation of the input [i] with [main] appended as the C0 main [x]. *)
Definition main_program i x main : Errors.res Clight.program :=
  Bridge.Program.program_of_lean (LZero i x main).

(** [EntryCheck.entry_check] at [i] and [main] at the table [A] ([entry_check_adm_b] at an entry). *)
Definition main_check_adm_b (A : list external_function) i main : bool :=
  Bridge.EntryCheck.entry_check (fun ef _ _ _ => TransportCheck.ef_in A ef) i main.

(** [entry_chain_adm_b] at the translation of [i] and [main], with the either-main check
    [main_any_b fb] at a second check [fb] ([fb := fun _ _ => false] gives
    [MainCheck.main_call_adm_b] alone, and FieldMain.v's [field_call_adm_b]
    takes WrapOf's field main). *)
Definition main_chain_adm_b (fb : Clight.program -> Clight.program -> bool) (A : list external_function)
    i x main (Eall : Clight.program) : bool :=
  match main_program i x main with
  | Errors.OK cq =>
      TransportCheck.chain_adm_b A FrontendCompare.globdef_b cq Eall &&
      main_any_b fb A FrontendCompare.globdef_b
        (TransportCheck.main_swap (TransportCheck.with_types cq Eall) Eall) Eall
  | Errors.Error _ => false
  end.

Lemma main_program_cenv i x main cq : main_program i x main = Errors.OK cq ->
  exists ce, Ctypes.build_composite_env (Bridge.Stmt.list_of_lean Bridge.Program.composite_of_lean
    (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = Errors.OK ce.
Proof.
  unfold main_program, Bridge.Program.program_of_lean. intros P.
  apply Bridge.Program.make_program_fields in P. destruct P as (_ & _ & _ & _ & B).
  exists (Ctypes.prog_comp_env cq). exact B.
Qed.

(** The run of the translation of [i] and [main] at a table [A] and a runtime family [rt] that
    meets it ([ShortPath.main_runs_terminates] at the check [ef_in A]). *)
Theorem main_check_terminates i x main w (A : list external_function) (rt : Clight.program -> LRuntime) cq :
  runtime_meets A rt ->
  (forall cq', main_program i x main = Errors.OK cq' ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq'))) ->
  main_check_adm_b A i main = true -> main_program i x main = Errors.OK cq ->
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 cq) Events.E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros MT Hr EC P. pose proof (main_program_cenv i x main cq P) as CE.
  assert (IN : forall ef, TransportCheck.ef_in A ef = true -> In ef A).
  { intros ef I. unfold TransportCheck.ef_in in I. apply existsb_exists in I as (e' & I' & EQ). cbv beta in EQ.
    destruct (external_function_eq e' ef) as [Q|]; [subst; exact I' | discriminate EQ]. }
  assert (H : exists cq', Bridge.Program.program_of_lean (LZero i x main) = Errors.OK cq' /\
    BackendCertificateSemantics.lean_terminates (Clight.semantics1 cq') Events.E0 (Bridge.Expr.uint32_of_lean w)).
  { refine (ShortPath.main_runs_terminates i x main w (fun ef _ _ _ => TransportCheck.ef_in A ef) rt CE _
      (fun cq' _ ef tys ty cc vargs k m' I => MT _ cq' ef tys ty cc vargs k m' (IN ef I)) Hr).
    intros cq' Q. destruct (Bridge.KeepOpt.checked_program _ CE) as [cp P'].
    exact (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ CE) cp _ x main cq' P' EC Q). }
  destruct H as (cq' & P' & H). unfold main_program in P. rewrite P in P'. injection P' as <-. exact H.
Qed.

(** [entry_export_terminates] at [i] and [main], at every second main check [fb] that is sound at
    [Eall] ([main_sound_at fb A rows Eall]; at [fb := fun _ _ => false] by
    [main_sound_at_false]). *)
Theorem main_export_terminates fb i x main w (Eall : Clight.program) (A : list external_function)
  (rt : Clight.program -> LRuntime) (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  main_check_adm_b A i main = true -> main_chain_adm_b fb A i x main Eall = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  main_sound_at fb A rows Eall ->
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 Eall) Events.E0 (Bridge.Expr.uint32_of_lean w).
Proof.
  intros MT R EC K ROWS INC FB. unfold main_chain_adm_b in K.
  pose proof (fun cq => main_check_terminates i x main w A rt cq MT R EC) as T0. clear R.
  destruct (main_program i x main) as [cq|] eqn:P; [|discriminate].
  apply andb_prop in K as [K M].
  pose proof (T0 cq ltac:(first [exact P | reflexivity])) as H0.
  pose proof (proj2 (TransportCheck.chain_terminates_adm _ Globals.globdef_b_eq A rows cq Eall K (ROWS _ _) INC _ _
    H0)) as H.
  exact (proj2 (main_any_b_terminates fb A rows _ Globals.globdef_b_eq _ Eall M eq_refl (ROWS _ _) INC
    (fun F => FB _ F eq_refl (ROWS _ _) INC) _ _ H)).
Qed.

(** [entry_export_behaves] at [i] and [main], at every second main check [fb] sound at [Eall]. *)
Theorem main_export_behaves fb i x main w (Eall Ern E : Clight.program) (mt m : list (ident * ident))
  (tp : Asm.program) (A : list external_function) (rt : Clight.program -> LRuntime)
  (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  main_check_adm_b A i main = true -> main_chain_adm_b fb A i x main Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  main_sound_at fb A rows Eall ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) (fun ef => In ef A) ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics tp) ->
  determinate (Asm.semantics tp) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros MT R EC K T N SA ROWS INC FB EX C D. apply andb_prop in SA as [SD AD].
  exact (ShortPath.terminates_behaves_unique _ _ _
    (TransportCheck.fsim_terminates _ _ C _ _
      (proj2 (TransportCheck.NoExtRn.rn_terminates_adm _ _ _ _ _ N SD AD (ROWS Ern Ern) INC EX _ _
        (TransportCheck.fsim_terminates _ _ (Tags.check_tags_sim _ _ _ T) _ _
          (main_export_terminates fb i x main w Eall A rt rows MT R EC K ROWS INC FB)))))
    I D).
Qed.

(** [entry_compiled_adm] at [i] and [main]: the front end down to assembly by CompCert's own
    proofs at [transf_clight_program E = OK tp], at every second main check [fb] sound at
    [Eall]. *)
Corollary main_compiled_adm fb i x main w (Eall Ern E : Clight.program) (mt m : list (ident * ident))
  (tp : Asm.program) (A : list external_function) (rt : Clight.program -> LRuntime)
  (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, main_program i x main = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_MainRunsAt i x main w (rt cq))) ->
  main_check_adm_b A i main = true -> main_chain_adm_b fb A i x main Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  main_sound_at fb A rows Eall ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) (fun ef => In ef A) ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros MT R EC K T N SA ROWS INC FB EX P.
  exact (main_export_behaves fb i x main w Eall Ern E mt m tp A rt rows MT R EC K T N SA ROWS INC FB EX
    (ClightBackendSemantics.lean_transf_clight_program_correct E tp P) (Asm.semantics_determinate tp)).
Qed.

Lemma entry_program_cenv e cq : entry_program e = Errors.OK cq ->
  exists ce, Ctypes.build_composite_env (Bridge.Stmt.list_of_lean Bridge.Program.composite_of_lean
    (Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes
      (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e))) = Errors.OK ce.
Proof.
  exact (main_program_cenv (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e) (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e)
    (ShortPath.entry_function e) cq).
Qed.

(** The run of the translation at a table [A] and a runtime family [rt] that meets it:
    [ShortPath.entry_runs_terminates] at the check [ef_in A] (each external it admits is in
    [A], so [runtime_meets A rt] gives its step) and [rt], with [EntryCheck.entry_bridge_check]
    for the bridge check at every translation. *)
Theorem entry_check_terminates e (A : list external_function) (rt : Clight.program -> LRuntime) cq :
  runtime_meets A rt ->
  (forall cq', entry_program e = Errors.OK cq' ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e (rt cq'))) ->
  entry_check_adm_b A e = true -> entry_program e = Errors.OK cq ->
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 cq) Events.E0 (entry_word e).
Proof.
  exact (main_check_terminates (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e) (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e)
    (ShortPath.entry_function e) (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e) A rt cq).
Qed.

(** The chain and the main call at a table [A] ([TransportCheck.chain_terminates_adm],
    [MainCheck.main_call_adm_b_terminates]), for every list [rows] that meets [Transport.row_ok]
    at every pair of programs and lists each external of [A]: the run of the translation with
    the empty trace is one of [Eall]. *)
Theorem entry_export_terminates e (Eall : Clight.program) (A : list external_function)
  (rt : Clight.program -> LRuntime) (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e (rt cq))) ->
  entry_check_adm_b A e = true -> entry_chain_adm_b A e Eall = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  BackendCertificateSemantics.lean_terminates (Clight.semantics1 Eall) Events.E0 (entry_word e).
Proof.
  intros MT R EC K ROWS INC.
  exact (main_export_terminates (fun _ _ => false) (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e) (ShortPath.entry_function e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e) Eall A rt rows MT R EC K ROWS INC (main_sound_at_false A rows Eall)).
Qed.

(** The chain at a table [A] of admitted externals ([entry_export_terminates]), the renaming
    stage at [A] ([TransportCheck.NoExtRn.rn_terminates_adm]: for every [Ern] with
    [side_b Ern Ern] and [adm_ext_b A Ern], every list [rows] that meets [Transport.row_ok] at
    every pair of programs (so from [Ern] to itself) and lists each external of [A], under
    [Globals.ext_rename_at] at [A] for [check_rn]'s renaming), then the backend simulation. *)
Theorem entry_export_behaves e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (A : list external_function) (rt : Clight.program -> LRuntime)
  (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e (rt cq))) ->
  entry_check_adm_b A e = true -> entry_chain_adm_b A e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) (fun ef => In ef A) ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics tp) ->
  determinate (Asm.semantics tp) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (entry_word e)).
Proof.
  intros MT R EC K T N SA ROWS INC.
  exact (main_export_behaves (fun _ _ => false) (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e) (ShortPath.entry_function e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e) Eall Ern E mt m tp A rt rows MT R EC K T N SA ROWS INC
    (main_sound_at_false A rows Eall)).
Qed.

(** THE FRONT END DOWN TO ASSEMBLY AT A TABLE, by CompCert's own proofs: [entry_export_behaves]
    with CompCert's simulation ([ClightBackendSemantics.lean_transf_clight_program_correct],
    CompCert 3.18's pass theorems composed) and its determinacy ([Asm.semantics_determinate],
    x86/Asm.v:1177) at [transf_clight_program E = OK tp].  Every entry, every three Clight
    programs, every assembly [tp], every table [A], every runtime family [rt] that meets [A]
    and every list [rows] as in [entry_export_behaves]; compose/FrontendTable.v states it at
    the contract runtime of a table of contracts. *)
Corollary entry_compiled_adm e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (A : list external_function) (rt : Clight.program -> LRuntime)
  (rows : list (external_function * Events.extcall_sem)) :
  runtime_meets A rt ->
  (forall cq, entry_program e = Errors.OK cq ->
   Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_RunsAt e (rt cq))) ->
  entry_check_adm_b A e = true -> entry_chain_adm_b A e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) (fun ef => In ef A) ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (entry_word e)).
Proof.
  intros MT R EC K T N SA ROWS INC.
  exact (main_compiled_adm (fun _ _ => false) (Bridge.ImportStep.BridgeGeneralEntry_Entry_input e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry e) (ShortPath.entry_function e)
    (Bridge.ImportStep.BridgeGeneralEntry_Entry_word e) Eall Ern E mt m tp A rt rows MT R EC K T N SA ROWS INC
    (main_sound_at_false A rows Eall)).
Qed.

(** THE FRONT-END THEOREM OF THE ROWS AT A TABLE [A] of admitted externals: [entry_compiled_adm]
    at the runtime [no_runtime], which meets every table ([External.step1_lean_matched_no_runtime]:
    a Lean run at [no_runtime] calls no runtime function), where [Entry.Runs e] (every runtime)
    gives [Entry.RunsAt] at [no_runtime].  The externals of [A] may be reachable from [Ern]'s
    [main]; their premises are [Transport.row_ok] for a list [rows] that lists each of them and
    [Globals.ext_rename_at] at [A], at CompCert's [external_functions_sem].  Every entry, every
    three Clight programs, every assembly [tp], every table [A] and every list [rows]. *)
Corollary entry_compiled_at e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (A : list external_function) (rows : list (external_function * Events.extcall_sem)) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  entry_check_adm_b A e = true -> entry_chain_adm_b A e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.adm_ext_b A Ern = true ->
  (forall p q, Forall (Transport.row_ok p q) rows) -> incl A (map fst rows) ->
  Globals.ext_rename_at (Temps.sw_app (Temps.sw_build m nil)) (fun ef => In ef A) ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (entry_word e)).
Proof.
  intros [Hr].
  exact (entry_compiled_adm e Eall Ern E mt m tp A (fun _ => Bridge.External.no_runtime) rows
    (fun p cq ef tys ty cc vargs k mem _ => Bridge.External.step1_lean_matched_no_runtime p cq ef tys ty cc vargs k mem)
    (fun _ _ => Bridge.EvalExpr.box _ (fun q' E' => Hr q' E' Bridge.External.no_runtime))).
Qed.

(** THE FRONT-END THEOREM OF THE ROWS, tier 1: [entry_compiled_adm] at the empty table and the
    runtime [no_runtime], where [runtime_meets], the rows, the inclusion and [ext_rename_at]
    hold with no premise and [Entry.Runs e] (every runtime) gives [Entry.RunsAt] at
    [no_runtime].  Every tier-1 entry, every three Clight programs and every assembly [tp].
    (At [A = nil] [runtime_meets] holds with no premise, so this path takes none of the
    External.L import flags of [entry_compiled_at]'s [step1_lean_matched_no_runtime].) *)
Corollary entry_compiled e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  entry_check_b e = true -> entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (entry_word e)).
Proof.
  intros [Hr] EC K T N SN P.
  exact (entry_compiled_adm e Eall Ern E mt m tp nil (fun _ => Bridge.External.no_runtime) nil
    (fun _ _ _ _ _ _ _ _ _ F => False_ind _ F)
    (fun _ _ => Bridge.EvalExpr.box _ (fun q' E' => Hr q' E' Bridge.External.no_runtime))
    EC K T N SN (fun _ _ => Forall_nil _) (fun x (H : In x nil) => False_ind _ H) (fun _ _ _ _ F => False_ind _ F) P).
Qed.

(** * One table of admitted externals and their rows

    The table [A] of admitted externals and the list [rows] of their contracts, two arguments of
    [entry_compiled_at], as ONE table [T] of rows: [A] is [map fst T] and [rows] is [T].
    [table_ok T]: CompCert's semantics meets each row of [T] ([Transport.row_ok] at every pair of
    programs) and renames each call of its externals ([Globals.ext_rename_at] at every renaming);
    compose/FrontendTable.v's [table_ok_satisfiable] shows it at one semantics with
    [extcall_properties] at the nonempty [Transport.helper_rows].  [entry_table_b T]: the three
    boolean checks of [entry_compiled_at] at [map fst T], one boolean: the bridge check, the
    entry chain, and [side_b] with [adm_ext_b] (every external reachable from [Ern]'s [main] is
    an external of [T]). *)
Definition table_ok (T : list (external_function * Events.extcall_sem)) : Prop :=
  (forall p q, Forall (Transport.row_ok p q) T) /\
  (forall g, Globals.ext_rename_at g (fun ef => In ef (map fst T))).

Definition entry_table_b (T : list (external_function * Events.extcall_sem)) (e : LEntry)
    (Eall Ern : Clight.program) : bool :=
  entry_check_adm_b (map fst T) e && entry_chain_adm_b (map fst T) e Eall &&
  (Inject.side_b Ern Ern && TransportCheck.adm_ext_b (map fst T) Ern).

(** THE FRONT-END THEOREM OF THE ROWS AT ONE TABLE: [entry_compiled_at] at [A := map fst T] and
    [rows := T], whose premises at CompCert's semantics are [table_ok T] (the renaming at
    [check_rn]'s map [sw_app (sw_build m nil)] among them) and whose boolean checks are
    [entry_table_b T e Eall Ern].  Every entry, three Clight programs, assembly [tp] and table
    of rows [T]; at [T := nil] its premises are [entry_compiled]'s ([table_ok_nil],
    [entry_table_b_nil]). *)
Corollary entry_table_compiled e (Eall Ern E : Clight.program) (mt m : list (ident * ident)) (tp : Asm.program)
  (T : list (external_function * Events.extcall_sem)) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  table_ok T -> entry_table_b T e Eall Ern = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (entry_word e)).
Proof.
  intros B [ROWS RN] H Tg Rn C. unfold entry_table_b in H.
  apply andb_prop in H as [H SA]. apply andb_prop in H as [EC K].
  exact (entry_compiled_at e Eall Ern E mt m tp (map fst T) T B EC K Tg Rn SA ROWS (incl_refl _) (RN _) C).
Qed.

(** The empty table meets [table_ok] (no row, no external). *)
Lemma table_ok_nil : table_ok nil.
Proof. split; [intros p q; exact (Forall_nil _) | intros g; exact (fun _ _ _ _ F => False_ind _ F)]. Qed.

(** At the empty table [entry_table_b] is [entry_compiled]'s three tier-1 checks. *)
Lemma entry_table_b_nil e Eall Ern :
  entry_table_b nil e Eall Ern =
  entry_check_b e && entry_chain_b e Eall && (Inject.side_b Ern Ern && TransportCheck.noext_b Ern).
Proof. reflexivity. Qed.

Print Assumptions entry_export_behaves.
Print Assumptions entry_compiled_adm.
Print Assumptions entry_compiled.
Print Assumptions entry_compiled_at.
Print Assumptions entry_table_compiled.
Print Assumptions table_ok_nil.
Print Assumptions entry_table_b_nil.
