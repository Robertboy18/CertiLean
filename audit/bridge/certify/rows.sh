#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The release batch (README.md here, "The release batch", ROWS): the release
# application at every certified row in the release scope of the named corpus modules, not only
# at the default requests of run.sh.
#
#   OCAMLPATH=... LEAN_IMPORT=... COMPCERT_TREE=... \
#     [ROWS_JOBS=1..8] [FRONTEND_HELPERS=<dir>] [ROWS_ONLY=<list>] sh audit/bridge/certify/rows.sh <copy> <Module>...
#   ... ROWS_REQUESTS=<file> [ROWS_JOBS=...] [FRONTEND_HELPERS=...] \
#     sh audit/bridge/certify/rows.sh <copy>
#
# ROWS_REQUESTS (ROWS: the usePick row of LeanCodegenTest.Codegen.Calls, a module without a
# corpus report) is a file of the batch's requests, lines `<Module> <function> <point>` (select's
# form, the triples of run.sh certify; `#` lines are comments; rows.py requests checks it before the
# copy is made): the modules are the file's, measure and select are not run and requests.txt is the
# file's requests, so a module that certify takes needs no corpus report (requests.py rows exits 1
# at one).  The rows are `requested`, not in the release scope of scope.py (which reads the corpus
# report): after the certify stage, failed or not, rows.py requested writes measure/requests.tsv
# from certify's logs (the outcome of each request, as summary.py gives it), and the summary
# counts `N of M requested rows`.  Not together with ROWS_ONLY.
#
# <copy> is a new directory: rows.sh clones this tree's commit there (`git clone --shared`, the
# committed files only) with a copy of its .lake, and runs every stage in the copy, because the
# front-end scripts read the certify table at the fixed path audit/bridge/certify/entries.txt
# (EmitRows.lean, diff-asm.sh, c5.sh), which the batch replaces there; this tree is not written.
# The stages, each logged as <copy>/build/bridge/rows/<stage>.log with one line `<stage> <exit>
# <seconds>` in build/bridge/rows/stages.txt:
#
#   build     (Lean) lake build certify LeanCodegen.Tactic.Codegen.Total and the modules in the
#             copy: measure.sh runs the certify executable it finds and Points.lean, and builds
#             neither (a stale executable would measure the batch);
#             a module whose .olean the toolchain ships (`lean --print-libdir`: Init, Std, Lean,
#             Lake, Init.System.Uri) is prebuilt and no lake target, so it is left out
#             of this command (rows.sh's names are dotted names without `«»` quoting);
#   measure   (Lean, Python) measure/measure.sh --jobs ROWS_JOBS over the modules: requests.py
#             rows (every certified row of the corpus reports), Points.lean (the point of each
#             row), certify --bridge once per module at all its rows, summary.py (the outcome of
#             each row and the class of each refusal, the rows in the release scope apart);
#             (not run with ROWS_REQUESTS);
#   select    (Python) rows.py select: the in-scope bridged rows with their points (not run with
#             ROWS_REQUESTS: its requests are the file's); with ROWS_ONLY,
#             a file of lines `<Module> <function>` (measure/must-pass.txt's form,
#             `#` comments), only the rows it lists: the others are left out of requests.txt and of
#             measure/requests.tsv (the full one kept as measure/requests-full.tsv), so the stages
#             and the summary count the listed rows only (a listed row that select does not give is
#             named and left out);
#   certify   (Lean) run.sh certify at those rows (CERTIFY_JOBS=ROWS_JOBS): a module whose rows
#             are all bridged gets its complete bridge module BridgeCertify.<tag>, which the
#             Rocq and front-end stages import (a module with a refused row has only a
#             BridgePartial module);
#   generate  (Python) generate.py, as run.sh rocq: each row's Rocq instance Certify<i>_<f>.v,
#             BridgeCertifyEntries.lean, bind.txt, entries.txt and compose.sh;
#   compose   (Lean, Rocq) compose.sh: the export, the bridge and the instances compiled, with
#             ROOTS_AUTO set to the functions of all the batch's rows (the
#             caller's value is not used): compose/run.sh's hook runs lerefl.py --auto over them,
#             which writes the checked flag-free replacement of each theorem or definition of
#             their closure that reaches an unsafe-hierarchy import flag outside
#             compose/trusted-assumptions.txt and nothing for a row whose closure reaches none (some
#             rows of measure/must-pass.txt need it), and
#             CERTIFY_REFUSED=build/bridge/rows/refused.tsv: an
#             instance whose assumption check fails is refused, its line
#             `<instance>\t<class>\t<detail>` (rows.py refusal) written there, and the others are
#             checked;
#   table     the batch's entries.txt without the rows of the refused instances installed as
#             audit/bridge/certify/entries.txt of the copy; the front-end and release stages
#             are not run when no row is left;
#   c0        (Lean, C) audit/bridge/frontend/diff-asm.sh: EmitRows.lean's C file of each row;
#   c4        (Rocq) audit/bridge/frontend/c4.sh: each row's wrapper export against its bridge;
#   c5        (Rocq) audit/bridge/frontend/c5.sh --table: each row's <t>_entry_compiled, with the
#             must-pass list C5_MUST_LIST=build/bridge/rows/must-pass.txt: the
#             rows of measure/must-pass.txt that are rows of the table at c5 (rows.py must);
#   frontend  (Rocq) run.sh frontend: when a row of the table has the
#             admitted-call form (c5.sh --table at C5_ADM=1), generate.py --frontend's frontend.sh
#             compiles compose/FrontendTable.v and its Require closure at this batch's own row
#             compose (one Bridge.ImportStep with the rows), HelperExports.<P> from FRONTEND_HELPERS
#             (helper_exports.sh's directory; default build/helper-exports of this tree, as an
#             absolute path, because the copy has none), then big_nat_satisfiable's Print
#             Assumptions in fail mode: the compiled witness that the release stage's release.py
#             --witness reads for those rows' satisfiability premise; with no such row it compiles
#             nothing.  A failure here refuses those rows at release, not the batch;
#   release   (Python, Rocq) run.sh release: release.py --generate, each Release<id>.v and its
#             Print Assumptions compiled, release.py --apply in fail mode;
#   summary   (Python) rows.py summary: one result per in-scope row, `compiled` or `refused` at
#             its first failing stage with its class, and the count per module and in total;
#             then rows.py kept: every row of measure/must-pass.txt in the batch is `compiled`.
#
# Exits 1 when a stage fails as a whole (build, measure without requests.tsv, certify, generate,
# compose, c0, c4, or release with exit 2: inconsistent inputs), or when a row of
# measure/must-pass.txt in the batch is not compiled, wherever it stopped (a row that
# once passed must keep passing); another row that compose.sh's assumption check, c4.sh, c5.sh or
# release.py fails is a refused row of the count, not a failure of the batch.
set -eu

src=$(cd "$(dirname "$0")/../../.." && pwd)
requests=${ROWS_REQUESTS:-}
case $requests in ''|/*) ;; *) requests=$(pwd)/$requests ;; esac
if [ -n "$requests" ]; then
  [ $# -eq 1 ] || { echo "usage: ROWS_REQUESTS=<file> rows.sh <copy> (the modules are the file's)"; exit 2; }
  [ -f "$requests" ] || { echo "rows.sh: ROWS_REQUESTS=$requests is no file"; exit 2; }
  [ -z "${ROWS_ONLY:-}" ] || { echo "rows.sh: ROWS_ONLY and ROWS_REQUESTS together (the file lists the rows)"; exit 2; }
  python3 "$src/audit/bridge/certify/rows.py" requests "$requests" > /dev/null || exit 2
else
  [ $# -ge 2 ] || { echo "usage: rows.sh <copy> <Module>..."; exit 2; }
fi
copy=$1
shift
[ ! -e "$copy" ] || { echo "rows.sh: $copy exists (give a new directory)"; exit 2; }
jobs=${ROWS_JOBS:-1}
case $jobs in [1-8]) ;; *) echo "rows.sh: ROWS_JOBS=$jobs, not 1 to 8"; exit 2 ;; esac
: "${LEAN_IMPORT:?set LEAN_IMPORT}" "${COMPCERT_TREE:?set COMPCERT_TREE}"
only=${ROWS_ONLY:-}
case $only in ''|/*) ;; *) only=$(pwd)/$only ;; esac
[ -z "$only" ] || [ -f "$only" ] || { echo "rows.sh: ROWS_ONLY=$only is no file"; exit 2; }
commit=$(git -C "$src" rev-parse HEAD)
git clone -q --shared "$src" "$copy"
git -C "$copy" checkout -q --detach "$commit"
cp -a "$src/.lake" "$copy/.lake"
fe_helpers=${FRONTEND_HELPERS:-$src/build/helper-exports}
case $fe_helpers in /*) ;; *) fe_helpers=$(pwd)/$fe_helpers ;; esac
copy=$(cd "$copy" && pwd)
cd "$copy"
w=build/bridge/rows
mkdir -p "$w"
: > "$w/stages.txt"
if [ -n "$requests" ]; then
  mkdir -p "$w/measure"
  cp "$requests" "$w/requests-given.txt"
  python3 audit/bridge/certify/rows.py requests "$requests" > "$w/requests.txt"
  # shellcheck disable=SC2046
  set -- $(awk '!seen[$1]++ { print $1 }' "$w/requests.txt")
fi
echo "rows: tree $(git rev-parse --short=12 HEAD) in $copy, modules: $*, ROWS_JOBS=$jobs"

# stage NAME KIND COMMAND...: runs COMMAND with its output in $w/NAME.log and records its exit
# code and seconds.
stage() {
  s_name=$1; s_kind=$2; shift 2
  s_start=$(date +%s)
  s_rc=0
  "$@" > "$w/$s_name.log" 2>&1 || s_rc=$?
  s_sec=$(( $(date +%s) - s_start ))
  echo "$s_name $s_rc $s_sec" >> "$w/stages.txt"
  echo "rows: stage $s_name ($s_kind): exit $s_rc, $s_sec s (log: $copy/$w/$s_name.log)"
  return "$s_rc"
}

summary() {
  python3 audit/bridge/certify/rows.py summary "$w/measure" build/bridge/certify "$w/stages.txt" \
    "$w/c5.log" build/bridge/certify/release.txt "$w/rows.tsv" | tee "$w/summary.log"
}

finish() {
  [ -z "$requests" ] || python3 audit/bridge/certify/rows.py requested "$w/requests.txt" build/bridge/certify "$w/measure" ||
    echo "rows: rows.py requested failed: no measure/requests.tsv for the summary"
  summary
  python3 audit/bridge/certify/rows.py kept audit/bridge/certify/measure/must-pass.txt "$w/rows.tsv" || set -- 1
  echo "rows: stages: $(tr '\n' ';' < "$w/stages.txt")"
  echo "rows: EXIT $1"
  exit "$1"
}

libdir=$(lean --print-libdir)
targets=
for m in "$@"; do
  [ -f "$libdir/$(printf '%s' "$m" | tr . /).olean" ] || targets="$targets $m"
done
echo "rows: lake targets:$targets (prebuilt in $libdir: the others)"
# shellcheck disable=SC2086
stage build Lean lake build certify LeanCodegen.Tactic.Codegen.Total $targets || finish 1
measure() { sh audit/bridge/certify/measure/measure.sh --jobs "$jobs" --work "$copy/$w/measure" "$@"; }
if [ -z "$requests" ]; then
  stage measure "Lean, Python" measure "$@" || true
  grep '^measure: \|^rows in the release scope\|^all certified rows\|: exit [0-9]' "$w/measure.log" | cut -c1-300 || true
  [ -f "$w/measure/requests.tsv" ] || { echo "rows: measure.sh wrote no requests.tsv"; finish 1; }
  stage select Python sh -c "python3 audit/bridge/certify/rows.py select '$w/measure' > '$w/requests.txt'" || finish 1
fi
if [ -n "$only" ]; then
  grep -v '^#' "$only" | awk 'NF >= 2 { print $1 "\t" $2 }' > "$w/only.tsv"
  mv "$w/requests.txt" "$w/requests-all.txt"
  awk 'FILENAME == ARGV[1] { split($0, a, "\t"); k[a[1] " " a[2]] = 1; next } (($1 " " $2) in k)' \
    "$w/only.tsv" "$w/requests-all.txt" > "$w/requests.txt"
  cp "$w/measure/requests.tsv" "$w/measure/requests-full.tsv"
  awk -F'\t' 'FILENAME == ARGV[1] { k[$1 "\t" $2] = 1; next } (($1 "\t" $2) in k)' \
    "$w/only.tsv" "$w/measure/requests-full.tsv" > "$w/measure/requests.tsv"
  awk 'FILENAME == ARGV[1] { k[$1 "\t" $2] = 1; next } !(($1 "\t" $2) in k)' "$w/requests.txt" "$w/only.tsv" |
    while IFS='	' read -r o_module o_function; do
      echo "rows: ROWS_ONLY: ($o_module, $o_function) is no in-scope bridged row of select: left out"
    done
  echo "rows: ROWS_ONLY $only: $(wc -l < "$w/requests.txt") of the $(wc -l < "$w/requests-all.txt") selected rows, $(wc -l < "$w/measure/requests.tsv") rows of measure/requests.tsv kept"
fi
if [ -n "$requests" ]; then
  echo "rows: ROWS_REQUESTS $requests: $(wc -l < "$w/requests.txt") requests of $# modules (no measure, no select)"
else
  echo "rows: $(wc -l < "$w/requests.txt") in-scope bridged rows of $(grep -c '	in scope	' "$w/measure/requests.tsv") in-scope rows"
fi
[ -s "$w/requests.txt" ] || finish 0
set -f
# shellcheck disable=SC2046
set -- $(cat "$w/requests.txt")

certify() { CERTIFY_JOBS=$jobs sh audit/bridge/certify/run.sh certify "$@"; }
stage certify Lean certify "$@" || finish 1
stage generate Python python3 audit/bridge/certify/generate.py build/bridge/certify entry_runs_arguments "$@" ||
  finish 1
: > "$w/refused.tsv"
roots_auto=$(awk '{ print $2 }' "$w/requests.txt" | paste -sd, -)
echo "rows: ROOTS_AUTO: the $(awk '{ print $2 }' "$w/requests.txt" | wc -l) functions of the batch's rows"
stage compose "Lean, Rocq" env CERTIFY_REFUSED="$copy/$w/refused.tsv" ROOTS_AUTO="$roots_auto" \
  sh build/bridge/certify/compose.sh || finish 1
grep '^lerefl.py --auto \|^certify bridge: ' "$w/compose.log" | cut -c1-600 || true
while IFS='	' read -r r_name r_class r_detail; do
  echo "rows: refused at compose.sh's assumption check: $r_name ($r_class): $r_detail"
done < "$w/refused.tsv"

awk 'FILENAME == ARGV[1] { split($0, a, "\t"); r["BridgeCertifyEntry." a[1]] = 1; next } !($3 in r)' \
  "$w/refused.tsv" build/bridge/certify/entries.txt > audit/bridge/certify/entries.txt
echo "table 0 0" >> "$w/stages.txt"
echo "rows: table: $(wc -l < audit/bridge/certify/entries.txt) rows of $(wc -l < build/bridge/certify/entries.txt) installed as $copy/audit/bridge/certify/entries.txt ($(wc -l < "$w/refused.tsv") refused)"
[ -s audit/bridge/certify/entries.txt ] || finish 0

stage c0 "Lean, C" sh audit/bridge/frontend/diff-asm.sh || finish 1
c4() { BRIDGE_BUILD=build/bridge/certify/compose C5_JOBS=$jobs sh audit/bridge/frontend/c4.sh; }
c4_rc=0
stage c4 Rocq c4 || c4_rc=$?
grep '^# c4:\|^certify rows: ' "$w/c4.log" | cut -c1-300 || true
if [ "$c4_rc" -ne 0 ]; then
  # A row whose module fails c4.sh is refused at c4 with its reason (c4-failed.tsv) and
  # left out of the table; the other rows go on to c5, release and the summary.  A failure that is not a
  # certify row's (a common file, one of c4.sh's own modules, c4.py table) stops every row, as before.
  python3 audit/bridge/certify/rows.py c4 build/frontend/c4/failed.txt build/frontend/c/certify-runs.txt \
    audit/bridge/certify/entries.txt "$w/c4-failed.tsv" || finish 1
  echo "c4-rows 0 0" >> "$w/stages.txt"
  while IFS='	' read -r r_name r_detail; do
    echo "rows: refused at c4: $r_name: $r_detail"
  done < "$w/c4-failed.tsv"
  echo "rows: table after c4: $(wc -l < audit/bridge/certify/entries.txt) rows"
  [ -s audit/bridge/certify/entries.txt ] || finish 0
fi
python3 audit/bridge/certify/rows.py must audit/bridge/certify/measure/must-pass.txt audit/bridge/certify/entries.txt \
  "$w/must-pass.txt" || finish 1
c5() {
  BRIDGE_BUILD=build/bridge/certify/compose C5_JOBS=$jobs C5_MUST_LIST=$w/must-pass.txt \
    sh audit/bridge/frontend/c5.sh --table
}
stage c5 Rocq c5 || true
grep '^# c5 table' "$w/c5.log" | cut -c1-600 || true
frontend() { FRONTEND_HELPERS=$fe_helpers sh audit/bridge/certify/run.sh frontend; }
stage frontend Rocq frontend || true
grep '^frontend: \|FAILED' "$w/frontend.log" | cut -c1-600 || true
release() { sh audit/bridge/certify/run.sh release; }
rel_rc=0
stage release "Python, Rocq" release || rel_rc=$?
tail -1 build/bridge/certify/release.txt 2>/dev/null | cut -c1-600 || true
[ "$rel_rc" -ne 2 ] || finish 1
finish 0
