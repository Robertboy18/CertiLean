(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Step 3 of the setters, the run from the start

  SetterRun.v matches every Lean-side run at the program [q] with the nine store setters
  internal ([SetterRun.lean_step q]) from a state related to a real one by
  [Frontend.Transport.match_states] of [q] to itself with every name in [S].  This file gives
  the relation at the start and the whole run:

  - [fun_ok_all]: every function meets [Transport.fun_ok] with every name in [S] and every
    builtin allowed ([TransportCheck.stmt_refs_ok] at a predicate that holds everywhere).
  - [initial_match_self]: every initial state of [q] is related to itself by that relation
    with both flags [fun _ => True] ([Transport.initial_match] at [p = q], [S = fun _ => true]).
  - [lean_run_terminates_inject]: a Lean-side run of [q] from an initial state to a final state
    with return word [r] is a real run of [q] ([Clight.step1], the setters run as their bodies,
    with their parameter blocks) from an initial state to a final state with the same [r] and
    the same trace, at every program with no volatile global variable
    ([ContractEntry.globdef_not_volatile] at every definition).

  [lean_run_terminates_inject] takes the premises [SetterInject.es_inject
  external_functions_sem] and [SetterInject.es_inject inline_assembly_sem] of
  [SetterInject.ext_sim_self] (not CompCert's axioms
  [Events.external_functions_properties] and [Events.inline_assembly_properties]) and is
  checked against compose/trusted-assumptions.txt. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
Require Import Bridge.SetterRun.
Require Bridge.ContractEntry.
From Frontend Require Transport TransportCheck.

(** Every function meets [Transport.fun_ok] at [S = fun _ => true], builtins allowed. *)
Lemma fun_ok_all: forall f, Transport.fun_ok (fun _ => True) (fun _ => true) f.
Proof.
  intros f. unfold Transport.fun_ok.
  refine (proj1 (proj1 (TransportCheck.stmt_refs_ok (fun _ => True) _ (fun _ => I)) (fn_body f) nil _)).
  intros x _. left. reflexivity.
Qed.

(** THE START OF THE MATCH: every initial state of [q] is related to itself by
    [Transport.match_states] of [q] to itself with every name in [S], both flags
    [fun _ => True]. *)
Theorem initial_match_self: forall (q: program) s0, initial_state q s0 ->
  exists ts0, initial_state q ts0 /\
    Transport.match_states (fun _ => True) (fun _ => True) q q (fun _ => true) s0 ts0.
Proof.
  intros q s0 I0.
  assert (TIM: exists tm0, Genv.init_mem q = Some tm0) by (inversion I0; eauto).
  destruct TIM as [tm0 TIM].
  exact (Transport.initial_match (fun _ => True) (fun _ => True) q q (fun _ => true) (fun _ _ _ D => D)
    (fun _ f _ _ => fun_ok_all f) (fun _ _ _ _ _ _ _ => I) (fun _ _ _ _ _ _ _ => eq_refl)
    eq_refl eq_refl s0 tm0 I0 TIM).
Qed.

(** THE LEAN-SIDE RUN FROM THE START, UP TO THE INJECTION: at every program [q] with no
    volatile global variable, a Lean-side run ([SetterRun.lean_step q]: Clight steps of [q],
    and the calls of functions that run as setters of [lean_setters] under [function_entry1]
    taken in one step to the outcome of the Clight assignment) from an initial state of [q] to
    a final state with word [r] is a real run of [q] ([Clight.step1]) from an initial state of
    [q], with the same trace, to a final state with the same word [r]. *)
Theorem lean_run_terminates_inject: forall q,
  SetterInject.es_inject external_functions_sem -> SetterInject.es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall s0 t st' r, initial_state q s0 -> star (fun _ => lean_step q) (globalenv q) s0 t st' ->
  final_state st' r ->
  exists ts0 ts', initial_state q ts0 /\ star step1 (globalenv q) ts0 t ts' /\ final_state ts' r.
Proof.
  intros q EXT ASM NV s0 t st' r I0 RUN F.
  destruct (initial_match_self q s0 I0) as (ts0 & I0' & MS).
  destruct (lean_run_final_inject _ _ q EXT ASM NV s0 t st' r RUN F ts0 MS) as (ts' & ST & F').
  exists ts0, ts'. split; [exact I0' | split; [exact ST | exact F']].
Qed.
