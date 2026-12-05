# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The setter injection, setter run and setter start blocks of compose/run.sh (compose/SetterInject.v,
# SetterRun.v and SetterStart.v).  Sourced by run.sh at $root, after the front-end
# block and before the certify --bridge block, with run.sh's variables ($work, $includes,
# $fe_includes_here, $time_cmd) and its pa_check; it runs in $root/$work and leaves the cwd there.
cd "$root/$work" || exit 1
# compose/SetterInject.v, the match of the Lean run to the program q with the nine setters
# internal up to a memory injection j (under function_entry1 the setter bodies allocate and
# free their parameters, HelperSetters1.v above), at Frontend.Transport.match_states of q to
# itself with every name in S, every value of Transport.v's flags.  setter_match_inject: at a
# call of a function that runs as a setter of lean_setters (HelperSetters1.setter_runs1) and the
# Clight assignment of the setter's value (the outcome setter_table records), the related real
# state runs with no event to a state related to the Lean-side return, at the same j
# (setter_call_inject: the body's run from injected arguments and memory, from
# Frontend.Transport.assign_loc_inject and HelperSetters1.setter1_inject); ext_sim_self: every
# external function meets Frontend.Transport.ext_sim of q to itself at programs with no volatile
# global variable (ContractEntry.globdef_not_volatile at every definition, a check by
# computation; symbols_inject_gmatch by ContractEntry.no_volatile_sound), at the premises
# es_inject external_functions_sem and es_inject inline_assembly_sem
# (sem_inject, the clauses ec_mem_inject and ec_valid_block of Events.extcall_properties, at
# every name and signature; external_call_inject by cases on the external function), not at
# CompCert's axioms Events.external_functions_properties and Events.inline_assembly_properties
# (through Events.external_call_mem_inject_gen); es_inject_of: extcall_properties
# gives es_inject; es_inject_exists: a concrete family (es_none) meets it (NON-VACUITY).  Every
# theorem of SetterInject.v is checked in fail mode against compose/trusted-assumptions.txt.
cp ../../audit/bridge/compose/SetterInject.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here SetterInject.v > log/SetterInject.log 2>&1 ||
  { echo "rocq SetterInject: FAILED (log: $work/log/SetterInject.log)"; tail -20 log/SetterInject.log; exit 1; }
echo "rocq SetterInject: ok, $(tail -1 log/SetterInject.log)"
si_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SetterInject.v)
[ "$(echo $si_names | wc -w)" -eq 11 ] ||
  { echo "setter injection steps: expected 11 theorems, found: $si_names"; exit 1; }
si_includes0=$includes
includes=$fe_includes_here
si_counts=""
for name in $si_names; do
  si_list=../../audit/bridge/compose/trusted-assumptions.txt
  pa_check fail SetterInject "$name" "SetterInject_$name" 1 "$si_list" || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $si_names; do
  si_counts="$si_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SetterInject_$name.txt" | tail -1)"
done
includes=$si_includes0
echo "setter injection steps (es_inject): ok, setter_match_inject for every setter of lean_setters and ext_sim_self (every external function, at es_inject external_functions_sem and es_inject inline_assembly_sem, es_inject_exists) at Frontend.Transport.match_states; $(echo $si_names | wc -w) theorems of SetterInject.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$si_counts)"

# compose/SetterRun.v, the steps of SetterInject.v and
# Frontend.Transport.step_adm put together: lean_step q, the Lean-side step at the program q
# with the setters internal (a Clight step, or a setter call taken in one step to the outcome
# of the Clight assignment); lean_step_inject, lean_run_inject and lean_run_final_inject: every
# Lean-side step and run from a state related to a real one by Frontend.Transport.match_states
# of q to itself is a real run to a related state, and a Lean-side run to a final state with
# word r a real run to a final state with r, at programs with no volatile global variable.
# The three take the premises es_inject external_functions_sem and es_inject
# inline_assembly_sem of SetterInject.ext_sim_self (in place of
# Events.external_functions_properties): checked in fail mode against
# compose/trusted-assumptions.txt.
cp ../../audit/bridge/compose/SetterRun.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here SetterRun.v > log/SetterRun.log 2>&1 ||
  { echo "rocq SetterRun: FAILED (log: $work/log/SetterRun.log)"; tail -20 log/SetterRun.log; exit 1; }
echo "rocq SetterRun: ok, $(tail -1 log/SetterRun.log)"
sr_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SetterRun.v)
[ "$(echo $sr_names | wc -w)" -eq 3 ] ||
  { echo "setter run: expected 3 theorems, found: $sr_names"; exit 1; }
sr_includes0=$includes
includes=$fe_includes_here
sr_counts=""
for name in $sr_names; do
  pa_check fail SetterRun "$name" "SetterRun_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $sr_names; do
  sr_counts="$sr_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SetterRun_$name.txt" | tail -1)"
done
includes=$sr_includes0
echo "setter run: ok, lean_step_inject, lean_run_inject and lean_run_final_inject at Frontend.Transport.match_states; $(echo $sr_names | wc -w) theorems of SetterRun.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$sr_counts)"

# compose/SetterStart.v, fun_ok_all (every function
# meets Frontend.Transport.fun_ok with every name in S, builtins allowed:
# Frontend.TransportCheck.stmt_refs_ok), initial_match_self (every initial state of q is
# related to itself by Frontend.Transport.match_states of q to itself with every name in S:
# Transport.initial_match at p = q) and lean_run_terminates_inject (a Lean-side run of q from an
# initial state to a final state with word r is a real run of q from an initial state, with
# the same trace, to a final state with r, at programs with no volatile global variable).
# lean_run_terminates_inject takes the premises es_inject external_functions_sem and
# es_inject inline_assembly_sem of SetterInject.ext_sim_self (in place of
# Events.external_functions_properties); all three are checked in fail mode against
# compose/trusted-assumptions.txt.
cp ../../audit/bridge/compose/SetterStart.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here SetterStart.v > log/SetterStart.log 2>&1 ||
  { echo "rocq SetterStart: FAILED (log: $work/log/SetterStart.log)"; tail -20 log/SetterStart.log; exit 1; }
echo "rocq SetterStart: ok, $(tail -1 log/SetterStart.log)"
ss_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SetterStart.v)
[ "$(echo $ss_names | wc -w)" -eq 3 ] ||
  { echo "setter start: expected 3 theorems, found: $ss_names"; exit 1; }
ss_includes0=$includes
includes=$fe_includes_here
ss_counts=""
for name in $ss_names; do
  ss_list=../../audit/bridge/compose/trusted-assumptions.txt
  pa_check fail SetterStart "$name" "SetterStart_$name" 1 "$ss_list" || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $ss_names; do
  ss_counts="$ss_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SetterStart_$name.txt" | tail -1)"
done
includes=$ss_includes0
echo "setter start: ok, initial_match_self and lean_run_terminates_inject; $(echo $ss_names | wc -w) theorems of SetterStart.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$ss_counts)"
