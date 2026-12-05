#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# c5-wrong-row.sh: a deliberately wrong certify row fails `c5.sh --table` (a row that is reached and fails is a failure of the table whether or not
# certify-must-pass.txt lists it).
#
# The wrong row is the first row of CERT's table audit/bridge/certify/entries.txt with its expected
# int raised by one (lowered at 2147483647, the largest signed int), in a one-row copy of the
# table (build/frontend/c5-wrong-row/entries.txt), and
# the must-pass list is empty, so the row is not must-pass.  `c5.sh --table` runs with the two
# (C5_CERTIFY_TABLE, C5_MUST_LIST) after the real run (it needs the real run's
# build/frontend/c4/Compare<S>Wrap.vo for the row to be reached), and the test passes when it
# exits 1, prints the row as "not must-pass: failed" with its first failing check at the wrong
# int (the row's Entry file, whose <tag>_word lemma states it), and names the row among the
# failed rows of its summary line.  The table run rewrites build/frontend/c5 and, in
# build/frontend/c4, the row's files and the common files it compiles first (FrontendEntry, Main,
# Inject, Transport, TransportCheck); the test saves build/frontend/c5 and all of
# build/frontend/c4 first and puts them back, so the real run's files with their times (which
# compose/run.sh copies into its log, and whose .vo the release record requires not older than
# their inputs) are the ones left.  It prints
# `c5-wrong-row: ok: ...` or `c5-wrong-row: FAIL: ...` and exits 0 or 1.
#
# Usage: sh audit/bridge/frontend/tests/c5-wrong-row.sh  (OCAMLPATH, LEAN_IMPORT, COMPCERT_TREE
# and BRIDGE_BUILD as for c5.sh).
set -u
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
t=build/frontend/c5-wrong-row
rm -rf "$t"; mkdir -p "$t/saved"
row=$(grep -v '^#' audit/bridge/certify/entries.txt | awk 'NF > 0' | head -1)
[ -n "$row" ] || { echo "c5-wrong-row: FAIL: audit/bridge/certify/entries.txt has no row"; exit 1; }
m=$(echo "$row" | awk '{ print $1 }'); f=$(echo "$row" | awk '{ print $2 }'); const=$(echo "$row" | awk '{ print $3 }')
word=${row##* }
# the expected int as c5.sh and release.py read it (audit/bridge/certify/expected.py: a signed
# decimal in the signed 32-bit range), and the wrong one next to it in that range
if ! wcheck=$(python3 audit/bridge/certify/expected.py "$word"); then echo "c5-wrong-row: FAIL: ($m, $f): $wcheck"; exit 1; fi
[ "$const" != - ] || { echo "c5-wrong-row: FAIL: ($m, $f) names no Lean Entry constant"; exit 1; }
if [ "$word" = 2147483647 ]; then wrong=$((word - 1)); else wrong=$((word + 1)); fi
echo "${row% *} $wrong" > "$t/entries.txt"
: > "$t/must-pass.txt"
x=${const##*.}Wrap
rowid=${x}_$(printf %s "$f" | tr -c 'A-Za-z0-9_' _)
[ -f "build/frontend/c4/Compare$x.vo" ] ||
  { echo "c5-wrong-row: FAIL: no build/frontend/c4/Compare$x.vo (run diff-asm.sh, wrap-run.sh, c4.sh and c5.sh --table first)"; exit 1; }
[ -d build/frontend/c5 ] && cp -a build/frontend/c5 "$t/saved/c5"
cp -a build/frontend/c4 "$t/saved/c4"
rc=0
C5_CERTIFY_TABLE=$t/entries.txt C5_MUST_LIST=$t/must-pass.txt sh audit/bridge/frontend/c5.sh --table > "$t/c5.out" 2>&1 < /dev/null || rc=$?
cp "build/frontend/c5/row-$x-$(printf %s "$f" | tr -c 'A-Za-z0-9_' _).out" "$t/row.out" 2>/dev/null || true
rm -rf build/frontend/c5
[ -d "$t/saved/c5" ] && cp -a "$t/saved/c5" build/frontend/c5
rm -rf build/frontend/c4
cp -a "$t/saved/c4" build/frontend/c4
line=$(grep -m 1 "^c5 table: certify row 1 ($m, $f): not must-pass: failed " "$t/c5.out" || true)
summary=$(grep '^# c5 table' "$t/c5.out" || true)
first=$(grep -m 1 ': FAIL' "$t/row.out" 2>/dev/null || true)
echo "c5-wrong-row: ($m, $f) at the expected int $wrong (the table's is $word), not must-pass: c5.sh --table exit $rc"
echo "c5-wrong-row: the row's line: $(echo "$line" | cut -c1-400)"
echo "c5-wrong-row: summary: $(echo "$summary" | cut -c1-400)"
if [ "$rc" != 1 ]; then echo "c5-wrong-row: FAIL: c5.sh --table exits $rc, not 1"; exit 1; fi
if [ -z "$line" ]; then echo "c5-wrong-row: FAIL: no \"not must-pass: failed\" line for the row ($t/c5.out)"; exit 1; fi
case $summary in
  *"failed (must-pass or not): $m.$f"*) ;;
  *) echo "c5-wrong-row: FAIL: the summary does not name $m.$f among the failed rows"; exit 1 ;;
esac
case $first in
  *"Entry$rowid"*) ;;
  *) echo "c5-wrong-row: FAIL: the first failing check is not the row's Entry file (at the wrong int): $first"; exit 1 ;;
esac
grep -qxF "c5 $x $f: table $t/entries.txt: ${row% *} $wrong" "$t/row.out" ||
  { echo "c5-wrong-row: FAIL: the row's run ($t/row.out) is not at the wrong row of $t/entries.txt"; exit 1; }
echo "c5-wrong-row: ok: the reached row ($m, $f) at a wrong expected int fails the table though it is not must-pass (first failing check: $(echo "$first" | cut -c1-300))"
