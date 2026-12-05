#!/usr/bin/env bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Tests of audit/bridge/scripts/check_assumptions.py: a flag whose long
# name Rocq wraps onto the next line ("relies on ..." alone, indented or not) is one flag, never
# an "unparsed line:".  From the repository root:
#   bash audit/bridge/scripts/tests/check_assumptions_test.sh [SCRIPT]
# SCRIPT (default audit/bridge/scripts/check_assumptions.py) is the script under test; a
# script that splits a wrapped flag fails cases 1 to 3 (each on an "unparsed line:").  Cases:
#   1. pass_wrapped_flag.log (the raw wrapped flags of AllocCtorMatch.alloc_ctor_memory_match,
#      one unindented and one indented "relies on" line) in report mode against an empty list:
#      both wrapped flags are reported by name and kind, and no line is unparsed;
#   2. a hand log (one axiom whose type wraps, one plain flag, two wrapped flags) in fail mode
#      against a list with its four assumptions: exit 0, "4 assumptions, 0 not in";
#   3. the same log against the list without the indented wrapped flag: exit 1, and that flag
#      is the one assumption printed;
#   4. a "relies on" line after a line that is not a lone name: exit 1 on an unparsed line.
# Section variables: Rocq 9.2 prints one on two lines, the name alone and then ": T"
# (printer.ml); the name and the type are one assumption X@section-variable:T.  A script that
# reads the name alone as an unparsed line fails cases 5 to 8.
#   5. a log with one section variable in that form (runs, of the Box statement's type) and one axiom,
#      in fail mode against a list with both: exit 0, "2 assumptions, 0 not in";
#   6. the same variable at the type False: exit 1, runs@section-variable:False the one name;
#   7. a variable of the listed type under another name: exit 1, that variable the one name;
#   8. a one-line variable whose type wraps onto an indented line, against a list with the
#      variable by name only (X@section-variable): exit 1, the variable printed with its whole
#      type, each run of white space one space.
# Exit 1 unless every case passes; the last line counts the cases.
set -u
cd "$(dirname "$0")/../../../.." || exit 2
S=${1:-audit/bridge/scripts/check_assumptions.py}
T=audit/bridge/scripts/tests
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ok=0 bad=0
pass() { echo "PASS $1"; ok=$((ok + 1)); }
fail() { echo "FAIL $1: $2"; bad=$((bad + 1)); }
core=EvalExpr.L.LeanCodegen_CompCert_V318_Concrete_Runtime_ConstructorAllocationMemoryCore
: > "$tmp/empty.txt"
out=$(python3 "$S" "$tmp/empty.txt" "$T/pass_wrapped_flag.log" report 2>&1)
if echo "$out" | grep -q 'unparsed line'; then fail 1 "an unparsed line: $(echo "$out" | grep 'unparsed line' | head -1)"
elif ! echo "$out" | grep -qx "  $core@unsafe-hierarchy" || ! echo "$out" | grep -qx "  ${core}_mk@unsafe-hierarchy"; then
  fail 1 "the two wrapped flags are not reported by name"
else pass "1 wrapped flags of pass_wrapped_flag.log, unindented and indented"; fi
cat > "$tmp/hand.log" <<'LOG'
Check Hand.t.
Axioms:
Hand.ax : forall x : nat,
  x = x
Hand.Short relies on definitional UIP.
Hand.A_name_long_enough_that_Rocq_wraps_it_before_the_kind_of_the_flag_it_names
relies on an unsafe hierarchy.
Hand.Another_name_long_enough_that_Rocq_wraps_it_before_the_kind_of_the_flag_mk
  relies on an unsafe hierarchy.
LOG
cat > "$tmp/all.txt" <<'LIST'
Hand.ax an axiom
Hand.Short@definitional-UIP a flag
Hand.A_name_long_enough_that_Rocq_wraps_it_before_the_kind_of_the_flag_it_names@unsafe-hierarchy a wrapped flag
Hand.Another_name_long_enough_that_Rocq_wraps_it_before_the_kind_of_the_flag_mk@unsafe-hierarchy an indented wrapped flag
LIST
out=$(python3 "$S" "$tmp/all.txt" "$tmp/hand.log" fail 2>&1); rc=$?
if [ $rc -eq 0 ] && echo "$out" | grep -q ': 4 assumptions, 0 not in '; then pass "2 every assumption listed: exit 0, 4 assumptions"
else fail 2 "exit $rc: $out"; fi
grep -v '^Hand.Another' "$tmp/all.txt" > "$tmp/three.txt"
out=$(python3 "$S" "$tmp/three.txt" "$tmp/hand.log" fail 2>&1); rc=$?
if [ $rc -eq 1 ] && [ "$(echo "$out" | grep -c '^  ')" -eq 1 ] &&
   echo "$out" | grep -qx '  Hand.Another_name_long_enough_that_Rocq_wraps_it_before_the_kind_of_the_flag_mk@unsafe-hierarchy'; then
  pass "3 the indented wrapped flag not listed: exit 1, that flag named"
else fail 3 "exit $rc: $out"; fi
printf 'Axioms:\nHand.ax : True\nrelies on an unsafe hierarchy.\n' > "$tmp/orphan.log"
out=$(python3 "$S" "$tmp/all.txt" "$tmp/orphan.log" fail 2>&1); rc=$?
if [ $rc -eq 1 ] && echo "$out" | grep -q 'unparsed line: relies on an unsafe hierarchy.'; then pass "4 a relies-on line without a name: exit 1, unparsed"
else fail 4 "exit $rc: $out"; fi
runs=ImportStep.BridgeCertifyEntry_S_Runs
printf 'Section Variables:\nruns\n: %s\nAxioms:\nHand.ax : True\n' "$runs" > "$tmp/sv.log"
printf 'runs@section-variable:%s the section variable of a statement\nHand.ax an axiom\n' "$runs" > "$tmp/sv.txt"
out=$(python3 "$S" "$tmp/sv.txt" "$tmp/sv.log" fail 2>&1); rc=$?
if [ $rc -eq 0 ] && echo "$out" | grep -q ': 2 assumptions, 0 not in '; then pass "5 a two-line section variable listed with its type: exit 0, 2 assumptions"
else fail 5 "exit $rc: $out"; fi
printf 'Section Variables:\nruns\n: False\nAxioms:\nHand.ax : True\n' > "$tmp/sv_false.log"
out=$(python3 "$S" "$tmp/sv.txt" "$tmp/sv_false.log" fail 2>&1); rc=$?
if [ $rc -eq 1 ] && [ "$(echo "$out" | grep -c '^  ')" -eq 1 ] && echo "$out" | grep -qx '  runs@section-variable:False'; then
  pass "6 the listed name at an unlisted type: exit 1, runs@section-variable:False"
else fail 6 "exit $rc: $out"; fi
printf 'Section Variables:\nother\n: %s\nAxioms:\nHand.ax : True\n' "$runs" > "$tmp/sv_name.log"
out=$(python3 "$S" "$tmp/sv.txt" "$tmp/sv_name.log" fail 2>&1); rc=$?
if [ $rc -eq 1 ] && [ "$(echo "$out" | grep -c '^  ')" -eq 1 ] && echo "$out" | grep -qx "  other@section-variable:$runs"; then
  pass "7 the listed type under an unlisted name: exit 1, that variable"
else fail 7 "exit $rc: $out"; fi
printf 'Section Variables:\nw : forall x : nat,\n    x = x\nAxioms:\nHand.ax : True\n' > "$tmp/sv_wrap.log"
printf 'w@section-variable by name only\nHand.ax an axiom\n' > "$tmp/sv_wrap.txt"
out=$(python3 "$S" "$tmp/sv_wrap.txt" "$tmp/sv_wrap.log" fail 2>&1); rc=$?
if [ $rc -eq 1 ] && [ "$(echo "$out" | grep -c '^  ')" -eq 1 ] && echo "$out" | grep -qx '  w@section-variable:forall x : nat, x = x'; then
  pass "8 a wrapped type, the variable listed by name only: exit 1, the whole type"
else fail 8 "exit $rc: $out"; fi
echo "check_assumptions tests: $ok passed, $bad failed, of 8"
[ $bad -eq 0 ]
