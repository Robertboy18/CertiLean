#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# C7 (README.md of this directory, section C7): the literal objects of Lean's emitted C that
# ccomp 3.18 rejects, and the reason "literal outside ccomp's C" of `lake exe certify --compcert`
# (LeanCodegenCertify/Literals.lean). Run from the repository root after `lake build`:
#
#   CCOMP=/path/to/ccomp audit/bridge/frontend/c7.sh [FILE.c...]
#
# The files are by default the emitted C (.lake/build/ir/<M>.c) of the repository modules of the
# corpus (audit/corpus/repository.txt); the fixture c7/Spellings.c (the emitter's spellings of
# every literal kind, among them an unused zero-capture closure `.m_objs = {} }`, other spacings of
# the braces and braces inside a string) is always checked too.
#  1. c7.py runs the installed ccomp on each file until it accepts it and checks that the lines it
#     rejects are exactly the literal objects that the file uses or whose initializer has an empty
#     brace list (the description of Literals.lean); build/frontend/c7/table.md and table.lines.
#  2. `lake env lean --run c7/Lines.lean` prints the lines LeanCodegenCertify.Literals.rejected
#     lists for each file; they must be table.lines.
#  3. `lake exe certify --compcert` must exit 1 with the reason on c7/LiteralMain.lean (a main
#     that uses a static string object) and exit 0 on LeanCodegenTest.CompCert.Twice (no literal
#     object), whose two Rocq files must be the files of certify without this check (byte for
#     byte, if PREVIOUS_TWICE names a directory with them).
# Exits 1 when a check fails or a file is missing; prints the number of checks passed.
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
ccomp=${CCOMP:?set CCOMP to the ccomp binary of an installed CompCert 3.18}
out=build/frontend/c7
mkdir -p "$out"
checks=0
failed=0
pass() { checks=$((checks + 1)); echo "ok: $1"; }
fail() { checks=$((checks + 1)); failed=$((failed + 1)); echo "FAILED: $1"; }

[ -x "$ccomp" ] || { echo "c7.sh: $ccomp missing"; exit 1; }
if [ "$#" -eq 0 ]; then
  missing=0
  for m in $(grep -v '^#' audit/corpus/repository.txt); do
    f=.lake/build/ir/$(echo "$m" | tr . /).c
    if [ -f "$f" ]; then set -- "$@" "$f"; else echo "c7.sh: $f missing (lake build $m)"; missing=$((missing + 1)); fi
  done
  [ "$missing" -eq 0 ] || { echo "c7.sh: $missing emitted C files missing"; exit 1; }
fi
set -- "$@" audit/bridge/frontend/c7/Spellings.c

prefix=$(lean --print-prefix)
rm -rf "$out/include"
mkdir -p "$out/include"
cp -R "$prefix/include/lean" "$out/include/lean"
patch -s -p3 -d "$out/include" < audit/compcert/lean_is_scalar_adapted.patch
flags="-DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $root/$out/include"

if python3 audit/bridge/frontend/c7.py "$ccomp" "$flags" "$out/table.md" "$@" > "$out/c7py.log" 2>&1; then
  pass "c7.py: $(tail -1 "$out/c7py.log")"
else
  grep -v '^|' "$out/c7py.log" | head -20; fail "c7.py: $(tail -1 "$out/c7py.log")"
fi

if lake env lean --run audit/bridge/frontend/c7/Lines.lean "$@" > "$out/lean.lines" 2> "$out/lean.log" &&
   cmp -s "$out/table.lines" "$out/lean.lines"; then
  pass "Literals.rejected lists the lines ccomp rejects in $# files"
else
  diff "$out/table.lines" "$out/lean.lines" | head -20 || true; cat "$out/lean.log"
  fail "Literals.rejected and ccomp differ"
fi

lake build certify > "$out/build-certify.log" 2>&1 || { tail -20 "$out/build-certify.log"; fail "lake build certify"; }
code=0
rm -rf "$out/literal"
lake exe certify --compcert --package leanCodegen audit.bridge.frontend.c7.LiteralMain "$out/literal" \
  > "$out/literal.out" 2> "$out/literal.err" || code=$?
if [ "$code" -eq 1 ] && grep -q "audit.bridge.frontend.c7.LiteralMain: literal outside ccomp's C: " "$out/literal.err" &&
   [ ! -e "$out/literal/LeanCodegenProgram.v" ]; then
  pass "certify --compcert LiteralMain: exit 1, $(cat "$out/literal.err")"
else
  cat "$out/literal.out" "$out/literal.err"; fail "certify --compcert LiteralMain: exit $code"
fi
code=0
rm -rf "$out/twice"
lake exe certify --compcert --package leanCodegen LeanCodegenTest.CompCert.Twice "$out/twice" \
  > "$out/twice.out" 2> "$out/twice.err" || code=$?
if [ "$code" -eq 0 ] && [ ! -s "$out/twice.err" ] && [ -f "$out/twice/LeanCodegenProgram.v" ]; then
  pass "certify --compcert Twice: exit 0, no message on stderr"
else
  cat "$out/twice.out" "$out/twice.err"; fail "certify --compcert Twice: exit $code"
fi
if [ -n "${PREVIOUS_TWICE:-}" ]; then
  for f in LeanCodegenProgram.v LeanCodegenRun.v; do
    if cmp -s "$PREVIOUS_TWICE/$f" "$out/twice/$f"; then pass "Twice $f: the file of certify without the check"
    else fail "Twice $f differs from $PREVIOUS_TWICE/$f"; fi
  done
fi

echo "c7.sh: $checks checks, $((checks - failed)) passed, $failed failed"
[ "$failed" -eq 0 ]
