(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Step 3 of the setters, the run up to a memory injection

  SetterInject.v proves the steps of the match of the Lean run to the program [q] with the nine
  store setters internal at the calls.  This file puts them together with
  [Frontend.Transport.step_adm] (every other step, at [SetterInject.ext_sim_self]) into the
  match of the run, at every value of Transport.v's flags:

  - [lean_step q]: the Lean-side step at [q], a Clight step of [q] ([step1]), or the call of a
    function that runs as a setter of [lean_setters] under [function_entry1]
    ([HelperSetters1.setter_runs1]) taken in one step to the outcome of the Clight assignment of
    the setter's value (the outcome [setter_table] records), not to the body's own return
    (whose memory has the freed parameter blocks).
  - [lean_step_inject]: every Lean-side step from a state related to a real state by
    [Transport.match_states] of [q] to itself with every name in [S] is a run of the real
    state, with the same trace, to a related state; [lean_run_inject]: every Lean-side run;
    [lean_run_final_inject]: a Lean-side run to a final state with return word [r] is a real
    run to a final state with the same [r].

  The premise, no volatile global variable in [q] ([ContractEntry.globdef_not_volatile] at
  every definition, a check by computation), and the premises [SetterInject.es_inject
  external_functions_sem] and [SetterInject.es_inject inline_assembly_sem] (in place
  of CompCert's axioms [Events.external_functions_properties] and
  [Events.inline_assembly_properties]; satisfiable, [SetterInject.es_inject_exists]) are those
  of [SetterInject.ext_sim_self].  These theorems are checked against
  compose/trusted-assumptions.txt. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
Require Import Bridge.HelperSetters Bridge.HelperSetters1 Bridge.SetterInject.
Require Bridge.ContractEntry.
From Frontend Require Transport Globals.

(** The Lean-side step at [q]. *)
Inductive lean_step (q: program) : state -> trace -> state -> Prop :=
  | lean_clight: forall st t st', step1 (globalenv q) st t st' -> lean_step q st t st'
  | lean_setter: forall s f k m b o i x m', In s lean_setters -> setter_runs1 (globalenv q) s f ->
      val_casted x (set_vty s) ->
      assign_loc (globalenv q) (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m' ->
      lean_step q (Callstate (Internal f) (set_args s (Vptr b o) i x) k m) E0 (Returnstate Vundef k m').

(** One Lean-side step at the match: a Clight step by [Transport.step_adm], every external
    function and builtin meeting [Transport.ext_sim] ([ext_sim_self]); a setter call by
    [setter_match_inject]. *)
Theorem lean_step_inject: forall BOK XOK q,
  es_inject external_functions_sem -> es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall st t st', lean_step q st t st' ->
  forall ts, Transport.match_states BOK XOK q q (fun _ => true) st ts ->
  exists ts', star step1 (globalenv q) ts t ts' /\ Transport.match_states BOK XOK q q (fun _ => true) st' ts'.
Proof.
  intros BOK XOK q EXT ASM NV st t st' LS.
  destruct LS as [st0 t0 st0' ST | s f k m b o i x m' I R VC AL]; intros ts MS.
  - pose proof (Transport.ax_mono (fun _ => True) _ (fun ef _ => ext_sim_self BOK XOK q EXT ASM NV ef) st0
      (Globals.ax_true st0)) as AX.
    destruct (Transport.step_adm BOK XOK q q (fun _ => true) eq_refl _ _ MS _ _ ST AX) as (ts' & ST' & MS').
    exists ts'. split; [apply star_one; exact ST' | exact MS'].
  - destruct (setter_match_inject BOK XOK q s f I R _ k m b o i x m' ts MS eq_refl VC AL) as (ts' & ST & MS').
    exists ts'. split; [exact ST | exact MS'].
Qed.

(** Every Lean-side run at the match. *)
Theorem lean_run_inject: forall BOK XOK q,
  es_inject external_functions_sem -> es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall st t st', star (fun _ => lean_step q) (globalenv q) st t st' ->
  forall ts, Transport.match_states BOK XOK q q (fun _ => true) st ts ->
  exists ts', star step1 (globalenv q) ts t ts' /\ Transport.match_states BOK XOK q q (fun _ => true) st' ts'.
Proof.
  intros BOK XOK q EXT ASM NV st t st' RUN. induction RUN as [s0 | s1 t1 s2 t2 s3 t3 LS RUN IH TR]; intros ts MS.
  - exists ts. split; [apply star_refl | exact MS].
  - destruct (lean_step_inject BOK XOK q EXT ASM NV _ _ _ LS ts MS) as (ts2 & ST1 & MS2).
    destruct (IH ts2 MS2) as (ts3 & ST2 & MS3).
    exists ts3. split; [eapply star_trans; [exact ST1 | exact ST2 | exact TR] | exact MS3].
Qed.

(** A Lean-side run to a final state: the real run reaches a final state with the same word. *)
Theorem lean_run_final_inject: forall BOK XOK q,
  es_inject external_functions_sem -> es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall st t st' r, star (fun _ => lean_step q) (globalenv q) st t st' -> final_state st' r ->
  forall ts, Transport.match_states BOK XOK q q (fun _ => true) st ts ->
  exists ts', star step1 (globalenv q) ts t ts' /\ final_state ts' r.
Proof.
  intros BOK XOK q EXT ASM NV st t st' r RUN F ts MS.
  destruct (lean_run_inject BOK XOK q EXT ASM NV st t st' RUN ts MS) as (ts' & ST & MS').
  exists ts'. split; [exact ST | eapply Transport.final_match; eassumption].
Qed.
