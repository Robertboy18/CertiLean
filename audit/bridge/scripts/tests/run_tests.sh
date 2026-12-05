#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Tests of check_premises.py.  From the repository root:
#   bash audit/bridge/scripts/tests/run_tests.sh            # check the committed logs
#   bash audit/bridge/scripts/tests/run_tests.sh --regen W  # first rebuild the PS_*.log files
# W is a compose work directory of audit/bridge/compose/run.sh (build/compose),
# where Bridge.LeanRuntimeContracts, Bridge.LeanRuntimeHelpers and
# Bridge.EntryCompose are compiled and
# run.sh has written .includes; --regen compiles each PS_*.v there with the
# same rocq command as run.sh and writes the logs here.
#
# The committed logs audit/bridge/compose/logs/PA_<key>.log and their summaries
# assumptions-<key>.txt (check_assumptions.py) come in pairs: a summary without
# its log, or a log without its summary, is an unexpected result (a log that is
# not committed is a log that nothing checks).  One check_premises.py call checks
# every PA_ log (every compose and rocq .v file as --source), each of which must
# pass, and classifies it (--classify compose/trusted-assumptions.txt --statement
# frontend/compiler-statement.txt); the logs whose class is not accepted must be
# exactly those of expected-classes.txt, one line "<class> <PA_ file name>",
# sorted.
#
# The PS_*.log files are the logs of real theorems (a Check and a Print
# Assumptions) and must pass.  The pass_*.log files must pass; each is a
# form that a line-by-line parser gets wrong:
#   pass_where_implicit.log the raw log of HelperBodies.last_two: a Check whose
#                           type has the evar ?A, then the where block
#                           "?A : [ |- Type]", ended by "Closed under the
#                           global context";
#   pass_where_context.log  the raw log of AllocCtorMatch.bind_some, edited: a
#                           where block of four evars, three with a context
#                           ("?B : [x : ?A |- Type]"), one wrapped onto an
#                           indented line, ended by a blank line before "Axioms:";
#   pass_wrapped_flag.log   PA_AllocCtorMatch_size_carrier_match.log with the two
#                           flags of the raw log of the deleted
#                           AllocCtorMatch.alloc_ctor_memory_match, whose long
#                           name Rocq wraps before "relies on an unsafe
#                           hierarchy." (the second line unindented, then
#                           indented, as Rocq prints it).
#   pass_section_vars.log   PS_run_contracts_terminates.log with a "Section
#                           Variables:" block before "Axioms:":
#                           runs in Rocq 9.2's two-line form (the name alone,
#                           then ": T"), one assumption and not two
#                           unparsed lines, and w : T with T wrapped onto an
#                           indented line.
# The hand_*.log files are edited by hand from PS_run_contracts_terminates.log
# (hand_where_unknown.log from pass_where_implicit.log) and must fail; no
# committed file declares the axioms they name:
#   hand_lean_name.log      an axiom Hand.lean_dec_ref_cold_spec added (a lean_ name);
#   hand_cold_spec.log      the same axiom named Hand.cold_spec, so only its type
#                           (the string "lean_dec_ref_cold" in the String/Ascii
#                           form Rocq prints) shows it;
#   hand_noreturn.log       an axiom Hand.never_returns that the panic function has
#                           no behaviour (a negative fact, as the field
#                           contract_internal_panic_unreachable), so only the
#                           string "lean_internal_panic_unreachable" of its type
#                           shows it;
#   hand_record_axiom.log   an axiom Hand.assumed_hold whose type is the record
#                           LeanRuntimeContracts external_functions_sem;
#   hand_extcall_param.log  a Parameter Hand.alloc_sem : signature -> extcall_sem
#                           and its extcall_properties axiom;
#   hand_helper_module.log  an axiom LeanRuntimeHelpers.layout_ok : Prop (a
#                           constant of the second contracts file);
#   hand_mixed.log          the first premise's -> changed to <-> in the Check;
#   hand_unparsed.log       two lines the script does not know;
#   hand_no_statement.log   the Check removed;
#   hand_where_unknown.log  a line "Hand.hidden : False" in the where block, which
#                           is not an evar declaration.
# A log that does not exist (does_not_exist.log) fails as a missing log.
# A log checked against log/trusted-compiled.txt (compose/trusted-assumptions.txt and
# frontend/compiler-statement.txt together) has 0 names in its summary, and
# its class comes from its names not in compose/trusted-assumptions.txt, recomputed from
# the log (check_premises.py, 4.): PA_hand_union.log (PA_CallsAdmitted_ext_route.log,
# 34 assumptions, the CompCert Parameters and proof axioms among them) is
# statement-only (as are the eight committed logs of
# the theorems that apply CompCert's proofs, which expected-classes.txt lists as
# statement-only), and PA_hand_union_stale.log, whose summary names an assumption
# that the log does not list, fails as a stale summary.
# With --allow, a log passes only if each of its axioms and flags is a trusted
# assumption of the given file: PA_box_squash.log passes with
# compose/trusted-assumptions.txt, PS_run_contracts_terminates.log fails with
# an empty file, and so does pass_wrapped_flag.log, on the flag that its two
# wrapped lines make.  A section variable is X@section-variable:T, as
# check_assumptions.py names it: pass_section_vars.log against a list with
# its axioms, runs with its type and w by name only fails on w alone, named with its
# whole type.  PA_hand_section.log is PA_hand_union.log with pass_section_vars.log's
# two variables; its summary (check_assumptions.py against log/trusted-compiled.txt)
# names them with their types, so it is neither stale nor
# unparsed, and its class is report-only.
set -u
cd "$(dirname "$0")/../../../.." || exit 2
T=audit/bridge/scripts/tests
P=audit/bridge/compose/logs
C="python3 audit/bridge/scripts/check_premises.py"
if [ "${1:-}" = --regen ]; then
  W=$2; inc=$(cat "$W/.includes") || { echo "no $W/.includes (written by compose/run.sh)"; exit 2; }
  for v in "$T"/PS_*.v; do
    b=$(basename "$v" .v); cp "$v" "$W/"
    # shellcheck disable=SC2086
    ( cd "$W" && rocq compile -test-mode -w -register-all $inc "$b.v" > "log/$b.log" 2>&1 ) ||
      { echo "rocq $b: FAILED"; exit 1; }
    grep -v '^TIME_' "$W/log/$b.log" > "$T/$b.log"
  done
fi
fails=0
expect() {  # expect pass|fail LOG PATTERN [ARGS...]
  local want=$1 log=$2 pat=$3; shift 3
  out=$($C "$@" "$log" 2>&1); code=$?
  if [ "$want" = pass ] && [ $code -eq 0 ]; then echo "ok   pass  $log"
  elif [ "$want" = fail ] && [ $code -eq 1 ] && grep -q -- "$pat" <<<"$out"; then
    echo "ok   fail  $log: $(grep -m1 -- "$pat" <<<"$out" | sed 's/^ *//')"
  else echo "BAD  expected $want (exit $code) $log"; echo "$out"; fails=$((fails + 1)); fi
}
S=$(for v in audit/bridge/compose/*.v audit/bridge/rocq/*.v; do printf -- "--source %s " "$v"; done)
nsum=0
for s in "$P"/assumptions-*.txt; do
  k=${s#"$P"/assumptions-}; k=${k%.txt}; nsum=$((nsum + 1))
  [ -f "$P/PA_$k.log" ] || { echo "BAD  the summary $s has no log $P/PA_$k.log"; fails=$((fails + 1)); }
done
logs=("$P"/PA_*.log)
for l in "${logs[@]}"; do
  k=${l#"$P"/PA_}; k=${k%.log}
  [ -f "$P/assumptions-$k.txt" ] || { echo "BAD  the log $l has no summary $P/assumptions-$k.txt"; fails=$((fails + 1)); }
done
# shellcheck disable=SC2086
all=$($C $S --classify audit/bridge/compose/trusted-assumptions.txt \
  --statement audit/bridge/frontend/compiler-statement.txt "${logs[@]}" 2>&1); code=$?
# The failure count of each log: the last line of its block ("<log>: theorem ...").
declare -A nfail
while read -r l k; do nfail[$l]=$k; done < <(awk '/^[^ ]+: theorem / {l = substr($1, 1, length($1) - 1)}
  / [0-9]+ failures$/ && l != "" {print l, $(NF - 1); l = ""}' <<<"$all")
npass=0
for l in "${logs[@]}"; do
  if [ "${nfail[$l]:-}" = 0 ]; then echo "ok   pass  $l"; npass=$((npass + 1))
  else echo "BAD  expected pass $l"; awk -v l="$l: " 'index($0, l) == 1 {on = 1; print; next}
      on && /^ / {print; next} {on = 0}' <<<"$all"; fails=$((fails + 1)); fi
done
case $code in 0|1) ;; *) echo "BAD  check_premises.py exit $code"; tail -5 <<<"$all"; fails=$((fails + 1));; esac
E=$T/expected-classes.txt
nst=$(grep -c '^STATUS ' <<<"$all")
[ "$nst" -eq ${#logs[@]} ] || { echo "BAD  $nst STATUS lines for ${#logs[@]} PA_ logs"; fails=$((fails + 1)); }
d=$(diff <(LC_ALL=C sort "$E") <(grep '^STATUS ' <<<"$all" |
  awk '$3 != "accepted" {n = split($2, p, "/"); print $3, p[n]}' | LC_ALL=C sort))
if [ -n "$d" ]; then
  echo "BAD  the PA_ logs not accepted differ from $E (< expected, > found):"; grep '^[<>]' <<<"$d"; fails=$((fails + 1))
else echo "ok   classes  the $(grep -c . "$E") PA_ logs not accepted are those of $E"; fi
grep '^check_premises classes: ' <<<"$all"
for l in "$T"/PS_*.log "$T"/pass_*.log; do expect pass "$l" ""; done
expect fail $T/hand_lean_name.log 'axiom Hand.lean_dec_ref_cold_spec is a runtime-contract assumption: a lean_/contract_ name'
expect fail $T/hand_cold_spec.log 'axiom Hand.cold_spec is a runtime-contract assumption: its type mentions the string "lean_dec_ref_cold"'
expect fail $T/hand_noreturn.log 'axiom Hand.never_returns is a runtime-contract assumption: its type mentions the string "lean_internal_panic_unreachable"'
expect fail $T/hand_record_axiom.log 'axiom Hand.assumed_hold is a runtime-contract assumption: its type mentions LeanRuntimeContracts'
expect fail $T/hand_extcall_param.log 'axiom Hand.alloc_sem is a runtime-contract assumption: its type mentions extcall_sem'
expect fail $T/hand_helper_module.log 'axiom LeanRuntimeHelpers.layout_ok is a runtime-contract assumption: a constant of LeanRuntimeHelpers.v'
expect fail $T/hand_mixed.log 'is in a mixed position or an argument, not a premise'
expect fail $T/hand_unparsed.log 'unparsed line'
expect fail $T/hand_no_statement.log 'no statement of'
expect fail $T/hand_where_unknown.log 'unparsed line 7 in a where block: Hand.hidden : False'
expect fail $T/does_not_exist.log 'missing log'
# shellcheck disable=SC2086
expect pass $P/PA_box_squash.log "" $S --allow audit/bridge/compose/trusted-assumptions.txt
expect fail $T/PS_run_contracts_terminates.log 'axiom ClassicalDedekindReals.sig_not_dec is not a trusted assumption of /dev/null' --allow /dev/null
expect fail $T/pass_wrapped_flag.log 'flag EvalExpr.L.LeanCodegen_CompCert_V318_Concrete_Runtime_ConstructorAllocationMemoryCore@unsafe-hierarchy is not a trusted assumption of /dev/null' --allow /dev/null
CL="--classify audit/bridge/compose/trusted-assumptions.txt --statement audit/bridge/frontend/compiler-statement.txt"
# shellcheck disable=SC2086
out=$($C $CL "$T/PA_hand_union.log" 2>&1); code=$?
if [ $code -eq 0 ] && grep -qx "STATUS $T/PA_hand_union.log statement-only" <<<"$out"; then
  echo "ok   class $T/PA_hand_union.log: statement-only"
else echo "BAD  expected pass and statement-only (exit $code) $T/PA_hand_union.log"; echo "$out"; fails=$((fails + 1)); fi
# shellcheck disable=SC2086
expect fail $T/PA_hand_union_stale.log 'which the log does not list (a stale summary)' $CL
al=$(mktemp)
{ grep -v '^#' audit/bridge/compose/trusted-assumptions.txt; grep -v '^#' audit/bridge/frontend/compiler-statement.txt
  echo 'runs@section-variable:ImportStep.BridgeCertifyEntry_S_Runs the variable with its type'
  echo 'w@section-variable the variable by name only'; } > "$al"
out=$($C --allow "$al" "$T/pass_section_vars.log" 2>&1); code=$?
if [ $code -eq 1 ] && [ "$(grep -c '  FAIL: ' <<<"$out")" -eq 1 ] &&
    grep -q 'FAIL: section variable w@section-variable:forall x : nat, x = x is not a trusted assumption' <<<"$out"; then
  echo "ok   fail  $T/pass_section_vars.log --allow: w alone, with its whole type"
else echo "BAD  expected one failure, at w (exit $code) $T/pass_section_vars.log --allow"; echo "$out"; fails=$((fails + 1)); fi
rm -f "$al"
# shellcheck disable=SC2086
out=$($C $CL "$T/PA_hand_section.log" 2>&1); code=$?
if [ $code -eq 0 ] && grep -qx "STATUS $T/PA_hand_section.log report-only" <<<"$out" && ! grep -q 'FAIL' <<<"$out"; then
  echo "ok   class $T/PA_hand_section.log: report-only, the summary's section variables not stale"
else echo "BAD  expected pass and report-only (exit $code) $T/PA_hand_section.log"; echo "$out"; fails=$((fails + 1)); fi
echo "check_premises tests: $npass PA_ logs parsed of $nsum summaries, $fails unexpected results"
[ $fails -eq 0 ]
