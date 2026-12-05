(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The ExitSeven program with the [int (void)] entry, run by CompCert's own Clight semantics

  [run_program_rec] of audit/compcert/ClightExec.v, evaluated by
  [vm_compute] on [entry_program] (EntryInitialState.v: the assembled
  program of LeanCodegen.EndToEnd.ExitSeven, [main : IO UInt32 := pure 7],
  with [lean_codegen_entry] as [prog_main]), reaches the final result 7 with
  the empty trace.  [lean_codegen_entry] calls the emitted [run_main]
  directly, so the program is run as it is: no [wrap_run_main], and no call
  of [lean_run_main].  The external calls are answered by
  [contract_oracle], which answers each runtime function by its contract in
  [LeanRuntimeContracts] (audit/compcert/LeanRuntimeContracts.v) and each
  module initializer by [ModuleInitializerContracts].

  - [entry_clight_terminates]: if [external_functions_sem] satisfies
    [LeanRuntimeContracts] and [ModuleInitializerContracts entry_inits],
    then [Clight.semantics1] of [entry_program] has the behaviour
    [Terminates E0 7].
  - [entry_asm_terminates]: if moreover CompCert's [transf_clight_program]
    compiles the program to [tp], then the assembly [tp] has the behaviour
    [Terminates E0 7] and no other.
  - [entry_recorded_calls]: the run makes 25 external calls (in order:
    [lean_setup_args], [lean_initialize], the three initializers of
    [entry_inits] (the first twice), each followed by
    [lean_io_result_is_error] and [lean_dec_ref], [lean_box_uint32],
    [lean_mark_persistent], [lean_alloc_ctor], [lean_ctor_set],
    [lean_io_mark_end_initialization], [lean_dec_ref],
    [lean_init_task_manager], then in [run_main] [lean_alloc_ctor] and
    [lean_ctor_set], then [lean_finalize_task_manager] and [lean_dec_ref]);
    every recorded external call is a member of
    [external_functions_sem] under the contracts and of the model
    [lean_runtime_model entry_inits], and is a call of a runtime function or
    of an initializer of [entry_inits].
  - [entry_contracts_satisfiable]: the contracts have a model that
    satisfies [extcall_properties]. *)

From Coq Require Import String List ZArith.
From compcert Require Import Coqlib AST Integers Values Memory Events Globalenvs.
From compcert Require Import Ctypes Clight Smallstep Behaviors Errors.
From compcert Require Asm Compiler.
Require Import ClightExec LeanRuntimeContracts EntryInitialState.
Require DeterminateTermination.

Local Open Scope string_scope.
Local Open Scope list_scope.

(** The module initializers that the initializer of the module calls: the
  imports of LeanCodegen.EndToEnd.ExitSeven. *)
Definition entry_inits : list string :=
  "initialize_Init" :: "initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record"
  :: "initialize_leanCodegen_LeanCodegen_Tactic_Kernel" :: nil.

Lemma entry_inits_disjoint: initializers_disjoint entry_inits = true.
Proof. vm_compute. reflexivity. Qed.

Definition ef_name (ef: external_function) : string :=
  match ef with EF_external name _ => name | _ => "other" end.

(** The external calls of the run, in order, its trace and its result. *)
Eval vm_compute in
  match run_program_rec entry_program
          (contract_oracle (Clight.globalenv entry_program) entry_inits) 20000 with
  | Some (t, r, cs) => Some (t, r, map (fun c => ef_name c.(c_ef)) cs)
  | None => None
  end.

Lemma entry_run_shape:
  match run_program_rec entry_program
          (contract_oracle (Clight.globalenv entry_program) entry_inits) 20000 with
  | Some (t, r, _) => t = E0 /\ r = Int.repr 7
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Theorem entry_clight_terminates:
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts entry_inits external_functions_sem ->
  program_behaves (semantics1 entry_program) (Terminates E0 (Int.repr 7)).
Proof.
  intros C MI.
  exact (run_contracts_terminates entry_program entry_inits 20000 E0 (Int.repr 7)
           C MI entry_run_shape).
Qed.

(** The calls of the run.  The run is written out in the statement (not
  behind a constant), so that only [vm_compute] evaluates it. *)
Theorem entry_recorded_calls:
  match run_program_rec entry_program
          (contract_oracle (Clight.globalenv entry_program) entry_inits) 20000 with
  | Some (_, _, calls) =>
      length calls = 25%nat /\
      (LeanRuntimeContracts external_functions_sem ->
       ModuleInitializerContracts entry_inits external_functions_sem ->
       Forall (CallSound (Clight.globalenv entry_program)) calls) /\
      Forall (CallIn (lean_runtime_model entry_inits) (Clight.globalenv entry_program)) calls /\
      Forall (CallContracted entry_inits) calls
  | None => False
  end.
Proof.
  assert (L: match run_program_rec entry_program
                 (contract_oracle (Clight.globalenv entry_program) entry_inits) 20000 with
             | Some (_, _, calls) => length calls = 25%nat
             | None => False
             end) by (vm_compute; reflexivity).
  destruct (run_program_rec entry_program
              (contract_oracle (Clight.globalenv entry_program) entry_inits) 20000)
    as [[[t r] calls]|] eqn:R; [|contradiction].
  split; [exact L | split; [|split]].
  - intros C MI. exact (recorded_calls_sound _ _ _ _ _ _ C MI R).
  - exact (recorded_calls_in_model _ _ _ _ _ _ entry_inits_disjoint R).
  - exact (recorded_calls_contracted _ _ _ _ _ _ R).
Qed.

Theorem entry_contracts_satisfiable:
  exists sem: string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\
    LeanRuntimeContracts sem /\ ModuleInitializerContracts entry_inits sem.
Proof. exact (lean_runtime_contracts_satisfiable entry_inits entry_inits_disjoint). Qed.

(** Through [clight_asm_terminates] (audit/compcert/DeterminateTermination.v):
  if CompCert compiles the program, the assembly terminates with 7 and has
  no other behaviour. *)
Theorem entry_asm_terminates:
  forall tp,
  LeanRuntimeContracts external_functions_sem ->
  ModuleInitializerContracts entry_inits external_functions_sem ->
  Compiler.transf_clight_program entry_program = OK tp ->
  program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7)) /\
  (forall b, program_behaves (Asm.semantics tp) b -> b = Terminates E0 (Int.repr 7)).
Proof.
  intros tp C MI T. apply (DeterminateTermination.clight_asm_terminates entry_program tp).
  - exact T.
  - exact (entry_clight_terminates C MI).
  - simpl; auto.
Qed.

Print Assumptions entry_clight_terminates.
Print Assumptions entry_recorded_calls.
Print Assumptions entry_contracts_satisfiable.
Print Assumptions entry_asm_terminates.
