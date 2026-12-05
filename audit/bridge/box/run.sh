#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The import of a certify row's Lean run PROOF into Rocq:
# BridgeCertifyEntry.<S>_runs : BridgeCertifyEntry.<S>_Runs, the Lean theorem of
# certify's entries module, imported on top of Bridge.ImportStep (../rocq/ImportStep.v over the
# certify step export, the statement import that the release theorem's premise
# Box Bridge.ImportStep.BridgeCertifyEntry_<S>_Runs names), in Error Mode "Fail".
#
#   LEAN4EXPORT=... LEAN_IMPORT=... audit/bridge/box/run.sh prep <S>...   (Lean and Python)
#   LEAN_IMPORT=... OCAMLPATH=... audit/bridge/box/run.sh rocq <S>...     (Rocq)
#     BOX_JOBS=<n> (default 1): n rows at a time, one rocq process each (the 14 rows: 4, at most
#     3 GB each); prep exports and splits BOX_JOBS rows at a time too; BOX_DEADLINE=<seconds since the epoch>: each compile gets the time left, a row
#     that would start less than 60 s before it is reported "not run (BOX_DEADLINE)"; BOX_DIAG=<n>:
#     the diagnostic of the first n failed rows only (default all); BOX_TIME=1: the time of each sentence
#     of a row (each Lean Import range, each Load) in rocq/log/Box_<S>.time; BOX_KEEP_PROOF=1 (prep):
#     keep each row's proof export out/proof-<S>.ndjson (removed by default once the delta is written;
#     the input of ../roots/gen_sparse.py eqs, for its tests at a row); BOX_LINE_SCALE=<k> (rocq):
#     every Line Timeout of ImportStep.v and of each Box_<S>.v times k, for a run on shared cores (the timeout is wall-clock; the checks are the same); default 1.
#
# (OCAMLPATH with yojson, as for ../run.sh: README.md, "Setup".)
#
# Input: certify/run.sh certify's outputs and generate.py's (build/bridge/certify: lean/, entries.txt,
# entries/BridgeCertifyEntries.lean, compose.sh).  Work directory build/box.
#
# prep, Lean: the seven bridge statement modules of ../compose/run.sh and BridgeCertifyEntries
# compiled into build/box/lit; the step export, with the roots of the generated compose.sh (the
# step that certify's ImportStep imports), into out/step.ndjson, and ImportStep.v with its split
# lines; for each S, lean4export of BridgeCertifyEntry.<S>_runs alone (out/proof-<S>.ndjson).
# prep, Python: delta.py (the bind checks of ../scripts/bind_statement.py, then the proof export
# without the declarations that step.ndjson declares, each checked identical) into
# out/delta-<S>.ndjson; ../uint/split.py writes Box_<S>.v, the import of the delta in Error Mode
# "Fail" with a Line Timeout of 30 s and every checked replacement of ../roots/lists.sh that the
# delta declares, loaded just before its line, after `Require Import Bridge.ImportStep.`, and those of
# ../roots/gen_sparse.py eqs for the equations of the matches compiled with _sparseCasesOn.
# rocq: compiles ImportStep.v (checks 0 skipped entries and its four replacements), then each
# Box_<S>.v: the line "box <S>: ok (Error Mode Fail), <n> entries imported, 0 skipped, <k> checked
# replacements used, TIME_...; assumptions Box_<S>: ok, ..." when every entry is accepted, the
# imported theorem has the type Bridge.ImportStep.BridgeCertifyEntry_<S>_Runs (a Check in the file)
# and its Print Assumptions passes box/assumptions.sh against compose/trusted-assumptions.txt (in
# PA_Box_<S>.v, after `Require Bridge.Box_<S>.`: check_assumptions.py in fail mode, import flags
# under a module alias Located), "box <S>: FAILED ..." with the plugin's error or the
# assumptions outside the list otherwise (exit 1 at the end when a row failed).
#   audit/bridge/box/run.sh boxed WORK C4 <S>... (Python, then Rocq): for each row
# whose last rocq stage was ok, boxed.py's Boxed<rowid>.v in WORK/release, compiled with certify/run.sh
# release's options (Bridge.box.Box_<S> compiled again in WORK/compose/box over WORK/compose's
# ImportStep.vo), and box/assumptions.sh on Release.Boxed<rowid>.<tag>_boxed against
# compose/trusted-assumptions.txt and frontend/compiler-statement.txt; a row that fails either is
# FAILED (exit 1).  After a failed row, a
# diagnostic that is never the result: the same file in Error Mode "Skip" (log/Box_<S>_skip.log)
# and ../scripts/root_table.py's table of the roots of its skipped entries (log/roots-<S>.tsv),
# so one job names every constant that the row still needs a fix for.  Every row's Fail run comes
# before the first diagnostic; the first entry a diagnostic skips is the entry the row's Fail run
# stopped at ("stops at line <l>, <name>").  A row that stops outside an entry (Rocq's own error, as
# the Stack overflow of a Loaded replacement) names the sentence of Box_<S>.v that Rocq's
# error points to, or the Load of the file Rocq's error is in ("stops at the Load of <file> at
# Box_<S>.v:<n> ..."); a row cut by BOX_DEADLINE, the last entry it reached.
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
stage=${1:?usage: run.sh prep|rocq|boxed ...}
shift
[ $# -gt 0 ] || { echo "run.sh: no row"; exit 2; }
certify=build/bridge/certify
work=${BOX_WORK:-build/box}   # BOX_WORK: another work directory, relative to the root
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge"
set -f   # the names contain "?"

prep() {
  export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
  [ -s "$certify/entries/BridgeCertifyEntries.lean" ] && [ -s "$certify/compose.sh" ] ||
    { echo "prep: no generate.py output in $certify (run certify/run.sh certify and generate.py first)"; exit 1; }
  rm -rf "$work/out" "$work/log" "$work/rocq"
  mkdir -p "$work/lit" "$work/out" "$work/log" "$work/rocq"
  lit=$root/$work/lit
  lean_path=$(lake env printenv LEAN_PATH):$root/$certify/lean
  # A module is compiled again unless its copy in lit/ is the same text with an .olean at least
  # as new, and every module before it was up to date too (the order is the import order).
  fresh=1
  for pair in audit/bridge/lean/Emitted.lean:BridgeEmitted audit/bridge/compose/Statement.lean:BridgeCompose \
      audit/bridge/compose/EmptyByteStatement.lean:BridgeComposeEmptyByte \
      audit/bridge/compose/EntryStatement.lean:BridgeComposeEntry \
      audit/bridge/compose/GeneralEntryStatement.lean:BridgeGeneralEntry \
      audit/bridge/compose/ToneEntryStatement.lean:BridgeShortPath \
      audit/bridge/compose/WrapOfEntryStatement.lean:BridgeWrapOf \
      "$certify/entries/BridgeCertifyEntries.lean:BridgeCertifyEntries"; do
    src=${pair%:*} m=${pair##*:}
    if [ "$fresh" = 1 ] && cmp -s "$src" "$lit/$m.lean" && [ -s "$lit/$m.olean" ] && \
        [ ! "$lit/$m.lean" -nt "$lit/$m.olean" ]; then
      echo "lean $m: up to date"
      continue
    fi
    fresh=0
    cp "$src" "$lit/$m.lean"
    LEAN_PATH="$lean_path:$lit" $time_cmd lean --root="$lit" -o "$lit/$m.olean" "$lit/$m.lean" \
      > "$work/log/lean-$m.log" 2>&1 || { echo "lean $m: FAILED"; tail -20 "$work/log/lean-$m.log"; exit 1; }
    echo "lean $m: ok, $(tail -1 "$work/log/lean-$m.log")"
  done
  # The step export of the generated compose.sh (its command, its roots), here into out/step.ndjson.
  python3 - "$certify/compose.sh" "$work/log/export-step.sh" <<'PY'
import sys
text = open(sys.argv[1]).read()
start = text.index('LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" \\\n')
end = text.index('> "$work/out/step.ndjson" 2> "$work/log/export-step.log"\n', start)
open(sys.argv[2], "w").write(text[start:end] + '> "$work/out/step.ndjson" 2> "$work/log/export-step.log"\n')
PY
  V=LeanCodegen.CompCert.V318
  C=$V.Concrete
  # shellcheck disable=SC1090
  . "$work/log/export-step.sh" || { echo "export step: FAILED"; tail -5 "$work/log/export-step.log"; exit 1; }
  echo "export step: $(wc -l < "$work/out/step.ndjson") lines, $(tail -1 "$work/log/export-step.log")"
  # The split lines of ImportStep.v, as ../compose/run.sh fills them in.
  cp audit/bridge/rocq/ImportStep.v audit/bridge/rocq/CharOfNatAux.v audit/bridge/rocq/DenoteToNormPoly.v \
    audit/bridge/rocq/MulAddDiv.v audit/bridge/rocq/RuntimeLimitsLean64.v "$work/rocq/"
  names=$(python3 audit/bridge/scripts/ndjson_names.py "$work/out/step.ndjson")
  line() { echo "$names" | awk -v n="$1" '$3 == n { print $1; exit }'; }
  char=$(line Char.ofNatAux) norm=$(line Nat.Internal.Linear.ExprCnstr.denote_toNormPoly) mad=$(line Nat.mul_add_div._f)
  sparse=$(line "$C.Scalar.comparisonOfOperation._sparseCasesOn_1")
  limits=$(line LeanCodegen.RuntimeLimits.lean64._proof_1)
  for n in "$char" "$norm" "$mad" "$sparse" "$limits"; do
    [ -n "$n" ] || { echo "step.ndjson: a split entry of ImportStep.v is missing"; exit 1; }
  done
  sparse_end=$(echo "$names" | awk -v l="$sparse" '$1 > l { print $1; exit }')
  sed -i "s/@CHAR_LINE@/$char/g; s/@NORM_LINE@/$norm/g; s/@MAD_LINE@/$mad/g; s/@SPARSE_LINE@/$sparse/g" \
    "$work/rocq/ImportStep.v"
  sed -i "s/@SPARSE_END@/$sparse_end/g; s/@LIMITS_LINE@/$limits/g" "$work/rocq/ImportStep.v"
  sed -i 's|"out/step.ndjson"|"../out/step.ndjson"|g' "$work/rocq/ImportStep.v"
  grep -q '"../out/step.ndjson"' "$work/rocq/ImportStep.v" || { echo "ImportStep.v: the export path was not found"; exit 1; }
  set +f
  cp audit/bridge/uint/*.v audit/bridge/lcnf/*.v audit/bridge/roots/*.v "$work/rocq/"
  set -f
  # the rows, BOX_JOBS at a time (each writes only its own files)
  printf '%s\n' "$@" | xargs -P "${BOX_JOBS:-1}" -I{} sh "$root/audit/bridge/box/run.sh" prep-row {} || exit 1
}

# `prep-row <S>`, run by prep: the proof export, the delta and Box_<S>.v of one row.
prep_row() {
  export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
  lit=$root/$work/lit
  lean_path=$(lake env printenv LEAN_PATH):$root/$certify/lean
  . audit/bridge/roots/lists.sh
  s=$1
  {
    thm=BridgeCertifyEntry.${s}_runs
    stmt=BridgeCertifyEntry.${s}_Runs
    LEAN_PATH="$lean_path:$lit" $time_cmd "$export_bin" BridgeCertifyEntries -- "$thm" \
      > "$work/out/proof-$s.ndjson" 2> "$work/log/export-proof-$s.log" ||
      { echo "export proof $s: FAILED"; tail -5 "$work/log/export-proof-$s.log"; exit 1; }
    echo "export proof $s: $(wc -l < "$work/out/proof-$s.ndjson") lines, $(tail -1 "$work/log/export-proof-$s.log")"
    python3 audit/bridge/box/delta.py "$work/out/proof-$s.ndjson" "$work/out/step.ndjson" "$thm" "$stmt" \
      "$work/out/delta-$s.ndjson" > "$work/log/delta-$s.log" 2>&1 || { cat "$work/log/delta-$s.log"; exit 1; }
    grep '^bind: \|^delta: ' "$work/log/delta-$s.log" | sed "s/^/$s: /"
    declared=$(python3 audit/bridge/scripts/ndjson_names.py "$work/out/delta-$s.ndjson" | awk '{print $3}')
    # The equations match_<n>.eq_<k> of the matches compiled with _sparseCasesOn that the delta declares
    # (the rows stopped at CType.structuralEq.match_1.eq_20): the checked
    # replacements of ../roots/gen_sparse.py eqs, written to rocq/, from the proof export (the whole closure:
    # the inductive of a pattern can be in the step); the same name is the same file in every row.
    echo "$declared" > "$work/log/declared-$s.txt"
    eqp=$(python3 audit/bridge/roots/gen_sparse.py eqs "$work/out/proof-$s.ndjson" "$work/rocq" \
      --declared "$work/log/declared-$s.txt" 2> "$work/log/eqs-$s.txt") || { cat "$work/log/eqs-$s.txt"; exit 1; }
    sed "s/^/$s: /" "$work/log/eqs-$s.txt"
    # The replacements of the _sparseCasesOn definitions over CType, read from the proof export
    # (../roots/lists.sh poly_export: lists.sh binds no file to a _sparseCasesOn by number).
    poly_export "$work/out/proof-$s.ndjson" "$work/rocq" "$work/log/declared-$s.txt" 2> "$work/log/poly-$s.txt" ||
      { cat "$work/log/poly-$s.txt"; exit 1; }
    sed "s/^/$s: /" "$work/log/poly-$s.txt"
    [ -n "${BOX_KEEP_PROOF:-}" ] || rm -f "$work/out/proof-$s.ndjson"
    has() { echo "$declared" | grep -qxF "$1"; }
    roots_pairs
    pairs="$pairs $eqp"
    # The Line Timeout of 30 s from the first entry on (the step import set it before its own
    # entries; Char.ofNatAux is in the step, not in the delta).
    # shellcheck disable=SC2086
    python3 audit/bridge/uint/split.py "$work/out/delta-$s.ndjson" "$work/rocq/Box_$s.v" Fail - $pairs \
      > "$work/log/at-$s.txt"
    sed -i '1a Require Import Bridge.ImportStep.' "$work/rocq/Box_$s.v"
    printf 'Check (%s : Bridge.ImportStep.%s).\nPrint Assumptions %s.\n' "$(echo "$thm" | tr . _)" \
      "$(echo "$stmt" | tr . _)" "$(echo "$thm" | tr . _)" >> "$work/rocq/Box_$s.v"
    echo "$s: Box_$s.v, $(grep -c '^Load ' "$work/rocq/Box_$s.v") replacement files loaded ($(awk '{print $1}' "$work/log/at-$s.txt" | tr '\n' ' '))"
  }
}

# The time left before BOX_DEADLINE (seconds since the epoch), or 0 when it is not set.
left() { [ -n "${BOX_DEADLINE:-}" ] && echo $((BOX_DEADLINE - $(date +%s))) || echo 0; }

# `row fail <S>` or `row skip <S>`, run in $work/rocq by rocq_stage: one rocq compile of Box_<S>.v
# (Error Mode Fail) or of its copy Box_<S>_skip.v (Error Mode Skip, the diagnostic), with
# BOX_DEADLINE given the time left; its result in log/result-<S>.txt (fail: the first line `ok`,
# `failed` or `deadline`, the second the line rocq_stage prints) or log/diag-<S>.txt (skip).
row() {
  mode=$1 s=$2 limit=
  if [ -n "${BOX_DEADLINE:-}" ]; then
    t=$(left)
    if [ "$t" -lt 60 ]; then
      [ "$mode" = fail ] && printf 'deadline\nbox %s: not run (BOX_DEADLINE)\n' "$s" > "log/result-$s.txt"
      [ "$mode" = skip ] && echo "box $s: diagnostic not run (BOX_DEADLINE)" > "log/diag-$s.txt"
      return 0
    fi
    limit="timeout $t"
  fi
  rc=0
  if [ "$mode" = fail ]; then
    # BOX_TIME=1: the time of each sentence (each Lean Import range and each Load) in log/Box_<S>.time
    $limit $time_cmd rocq compile -test-mode -w -register-all ${BOX_TIME:+-time-file "log/Box_$s.time"} $includes "Box_$s.v" \
      > "log/Box_$s.log" 2>&1 || rc=$?
    n=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' "log/Box_$s.log" | tail -1)
    sk=$(grep -c '^Skipping' "log/Box_$s.log" || true)
    used=$(grep -c ' is replaced by ' "log/Box_$s.log" || true)
    if [ "$rc" -ne 0 ] || [ "$sk" -ne 0 ] || [ -z "$n" ]; then
      # The entry the import stopped at: the plugin's "Error at line <l> (for <name>)".
      at=$(sed -n 's/.*Error at line \([0-9]*\) (for \([^)]*\)).*/line \1, \2/p' "log/Box_$s.log" | head -1)
      # Rocq's own error outside an entry (for example a Stack overflow in a Loaded replacement): the
      # sentence of Box_<S>.v at Rocq's last `File "./Box_<S>.v", line <n>`, or else, for an error that
      # Rocq locates inside a file <f> that Box_<S>.v Loads (its last `File "<dir>/<f>", line <m>`),
      # that Load; a Load names its file, the constants it registers and the export line the import
      # continues at (that constant's line)
      ln=$(sed -n "s/^File \"\.\/Box_$s\.v\", line \([0-9]*\), characters .*/\1/p" "log/Box_$s.log" | tail -1) inner=
      if [ -z "$ln" ]; then
        inner=$(sed -n 's/^File "\(.*\/\)\{0,1\}\([^"/]*\)", line \([0-9]*\), characters .*/\2:\3/p' "log/Box_$s.log" | tail -1)
        [ -n "$inner" ] && ln=$(grep -n -F -x "Load \"${inner%:*}\"." "Box_$s.v" | head -1 | cut -d: -f1)
      fi
      if [ -z "$at" ] && [ -n "$ln" ]; then
        ld=$(sed -n "${ln}s/^Load \"\([^\"]*\)\"\.\$/\1/p" "Box_$s.v")
        if [ -n "$ld" ]; then
          nx=$(sed -n "$((ln + 1))s/^Lean Import \"[^\"]*\" \([0-9]*\) .*/\1/p" "Box_$s.v")
          regs=$(sed -n 's/^Register [^ ]* as lean\.\(.*\)\.checked\.$/\1/p' "$ld" 2>/dev/null | tr '\n' ' ' | sed 's/ $//')
          at="the Load of $ld at Box_$s.v:$ln${inner:+, error at $inner} (registers $regs${nx:+, before export line $nx})"
        else
          at="Box_$s.v:$ln, $(sed -n "${ln}p" "Box_$s.v" | cut -c1-200)"
        fi
      fi
      [ -z "$at" ] && [ "$rc" -eq 124 ] && at="BOX_DEADLINE after $(grep '^line [0-9]*: ' "log/Box_$s.log" | tail -1)"
      # the error itself: the plugin's "Error at line" or Rocq's "Error:" at the start of a line (a
      # plain 'Error' also matches Lean names such as LeanCodegen.EmitC.Resolve.Error)
      printf 'failed\nbox %s: FAILED, rocq exit %s%s, %s skipped, stops at %s (log: %s): %s\n' "$s" "$rc" \
        "$([ "$rc" -eq 124 ] && echo ' (BOX_DEADLINE)')" "$sk" "${at:-no entry named}" "$work/rocq/log/Box_$s.log" \
        "$(grep -m1 -A6 '^Error\|Error at line [0-9]* (for ' "log/Box_$s.log" | tr '\n' ' ' | cut -c1-900)" > "log/result-$s.txt"
    elif ! gate=$(BOX_INCLUDES="$includes" sh "$root/audit/bridge/box/assumptions.sh" . "Box_$s" "Bridge.Box_$s" \
        "Bridge.Box_$s.BridgeCertifyEntry_${s}_runs" "$root/audit/bridge/compose/trusted-assumptions.txt"); then
      # The import is clean but the imported theorem's Print Assumptions names an axiom, an import
      # flag or a section variable outside compose/trusted-assumptions.txt: the row fails.
      printf 'failed\nbox %s: FAILED, %s entries imported, 0 skipped, %s checked replacements used, %s; %s\n' \
        "$s" "$n" "$used" "$(tail -1 "log/Box_$s.log")" "$gate" > "log/result-$s.txt"
    else
      printf 'ok\nbox %s: ok (Error Mode Fail), %s entries imported, 0 skipped, %s checked replacements used, %s; %s\n' \
        "$s" "$n" "$used" "$(tail -1 "log/Box_$s.log")" "$gate" > "log/result-$s.txt"
    fi
    return 0
  fi
  sed 's/^Set Lean Error Mode "Fail"\.$/Set Lean Error Mode "Skip"./; /^Check (/d; /^Print Assumptions [^ ]*_runs\.$/d' \
    "Box_$s.v" > "Box_${s}_skip.v"
  $limit $time_cmd rocq compile -test-mode -w -register-all $includes "Box_${s}_skip.v" > "log/Box_${s}_skip.log" 2>&1 || rc=$?
  python3 "$root/audit/bridge/scripts/root_table.py" \
    "$(sed -n 's/^Lean Import "\([^"]*\)".*/\1/p' "Box_$s.v" | head -1)" \
    --notes="$root/audit/bridge/roots/roots.notes" "log/Box_${s}_skip.log" \
    > "log/roots-$s.tsv" 2> "log/roots-$s.err" || true
  echo "box $s: diagnostic (Error Mode Skip, rocq exit $rc$([ "$rc" -eq 124 ] && echo ', stopped at BOX_DEADLINE'))," \
    "$(grep -c '^Skipping' "log/Box_${s}_skip.log" || true) skipped entries, $(($(wc -l < "log/roots-$s.tsv") - 1)) roots" \
    "(log/roots-$s.tsv), $(tail -1 "log/Box_${s}_skip.log")" > "log/diag-$s.txt"
}

# ImportStep.v, then every row in Error Mode Fail, BOX_JOBS rows at a time (default 1; one rocq
# process each), then the diagnostic of each failed row in the order given, BOX_JOBS at a time.
rocq_stage() {
  cd "$work/rocq"
  mkdir -p log
  # BOX_LINE_SCALE=<k>: every Line Timeout of ImportStep.v and of the rows' files times k, each line
  # marked with its default so that a later run scales it again (k=1 writes the default back).
  python3 - "${BOX_LINE_SCALE:-1}" ImportStep.v $(printf 'Box_%s.v ' "$@") <<'EOF'
import os, re, sys
k = int(sys.argv[1])
pat = re.compile(r'^Set Lean Line Timeout (\d+)\.(?: \(\* the line timeout, (\d+) s by default \*\))?$', re.M)
def scaled(m):
    n = int(m.group(2) or m.group(1))
    return 'Set Lean Line Timeout %d.' % n if k == 1 else \
        'Set Lean Line Timeout %d. (* the line timeout, %d s by default *)' % (n * k, n)
for f in sys.argv[2:]:
    if os.path.exists(f):
        with open(f) as h:
            s = h.read()
        t = pat.sub(scaled, s)
        if t != s:
            with open(f, 'w') as h:
                h.write(t)
EOF
  [ "${BOX_LINE_SCALE:-1}" = 1 ] || echo "rocq: every Line Timeout times ${BOX_LINE_SCALE} (BOX_LINE_SCALE)"
  if ! $time_cmd rocq compile -test-mode -w -register-all $includes ImportStep.v > log/ImportStep.log 2>&1; then
    echo "rocq ImportStep: FAILED (log: $work/rocq/log/ImportStep.log)"; tail -20 log/ImportStep.log; exit 1
  fi
  n=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' log/ImportStep.log | tail -1)
  sk=$(grep -c '^Skipping' log/ImportStep.log || true)
  [ -n "$n" ] && [ "$sk" -eq 0 ] || { echo "rocq ImportStep: FAILED, $sk skipped entries"; exit 1; }
  for c in Char_ofNatAux_checked denote_toNormPoly_checked mul_add_div_f_checked lean64_proof_1_checked; do
    grep -q "is replaced by $c (type and body convertible)" log/ImportStep.log ||
      { echo "rocq ImportStep: the replacement $c was not used"; exit 1; }
  done
  echo "rocq ImportStep: ok (Error Mode Fail), $n entries imported, 0 skipped, 4 checked replacements used, $(tail -1 log/ImportStep.log)"
  jobs=${BOX_JOBS:-1}
  rm -f log/result-*.txt log/diag-*.txt
  printf '%s\n' "$@" | xargs -P "$jobs" -I{} sh "$root/audit/bridge/box/run.sh" row fail {} || true
  failed= ok=0
  for s in "$@"; do
    [ -s "log/result-$s.txt" ] || printf 'failed\nbox %s: FAILED, no result\n' "$s" > "log/result-$s.txt"
    sed -n 2p "log/result-$s.txt"
    if [ "$(head -1 "log/result-$s.txt")" = ok ]; then ok=$((ok + 1)); else failed="$failed $s"; fi
  done
  # shellcheck disable=SC2086
  diag=$(printf '%s\n' $failed | head -n "${BOX_DIAG:-1000}")
  [ -z "$diag" ] || printf '%s\n' $diag | xargs -P "$jobs" -I{} sh "$root/audit/bridge/box/run.sh" row skip {} || true
  for s in $diag; do
    cat "log/diag-$s.txt" 2>/dev/null || echo "box $s: diagnostic, no result"
    [ -s "log/roots-$s.tsv" ] && cut -f1-6 "log/roots-$s.tsv" | head -40
  done
  [ "$ok" -eq $# ] || { echo "box: $ok of $# rows imported,$failed FAILED"; exit 1; }
  echo "box: ok, $# of $# rows imported"
}

# `boxed WORK C4 <S>...`: the boxed application of each row whose last rocq stage was ok.
boxed_stage() {
  bwork=$(cd "${1:?usage: run.sh boxed WORK C4 <S>...}" && pwd)
  c4=$(cd "${2:?usage: run.sh boxed WORK C4 <S>...}" && pwd)
  shift 2
  tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
  [ -s "$bwork/compose/ImportStep.vo" ] && [ -d "$bwork/release" ] ||
    { echo "boxed: FAILED, $bwork has no compose/ImportStep.vo or release/ (certify/run.sh release first)"; exit 1; }
  rel_includes="-Q $plugin/src LeanImport -I $plugin/src -R $bwork/compose Bridge -R $c4 Frontend -R . Release"
  for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
    rel_includes="$rel_includes -R $tree/$dir compcert.$dir"
  done
  rel_includes="$rel_includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
  rows= bad=
  for s in "$@"; do
    if [ "$(head -1 "$work/rocq/log/result-$s.txt" 2>/dev/null)" = ok ]; then rows="$rows $s"; else
      echo "boxed $s: not run, the row's import is not ok ($work/rocq/log/result-$s.txt)"; bad="$bad $s"; fi
  done
  mkdir -p "$bwork/compose/box"
  for s in $rows; do
    # Box_<S>.v again, as Bridge.box.Box_<S> over the work directory's ImportStep.vo: the files it
    # Loads next to it, its export path absolute.
    sed -n 's/^Load "\([^"]*\)"\.$/\1/p' "$work/rocq/Box_$s.v" | while read -r f; do cp "$work/rocq/$f" "$bwork/compose/box/"; done
    sed "s|^Lean Import \"[^\"]*\"|Lean Import \"$root/$work/out/delta-$s.ndjson\"|" "$work/rocq/Box_$s.v" > "$bwork/compose/box/Box_$s.v"
    # shellcheck disable=SC2086
    if ! (cd "$bwork/compose/box" && $time_cmd rocq compile -test-mode -w -all \
        -Q "$plugin/src" LeanImport -I "$plugin/src" -R "$bwork/compose" Bridge "Box_$s.v") > "$bwork/compose/box/Box_$s.log" 2>&1; then
      echo "boxed $s: FAILED, $bwork/compose/box/Box_$s.v does not compile over $bwork/compose/ImportStep.vo"; bad="$bad $s"
    fi
  done
  set -- $rows
  [ $# -eq 0 ] || python3 audit/bridge/box/boxed.py audit/bridge/certify/entries.txt "$bwork/release" "$@" || exit 1
  [ $# -eq 0 ] || while read -r f thm; do
    s=$(sed -n 's/.*Bridge\.box\.Box_\([A-Za-z0-9_]*\)\.BridgeCertifyEntry_.*/\1/p' "$bwork/release/$f.v" | head -1)
    case " $bad " in *" $s "*) continue ;; esac
    # shellcheck disable=SC2086
    if ! (cd "$bwork/release" && command rocq compile -w -all $rel_includes "$f.v") > "$bwork/release/$f.out" 2>&1; then
      echo "boxed $s: FAILED, $bwork/release/$f.v does not compile: $(grep -m1 -A3 '^Error' "$bwork/release/$f.out" | tr '\n' ' ' | cut -c1-300)"
      bad="$bad $s"; continue
    fi
    if out=$(BOX_INCLUDES="$rel_includes" sh audit/bridge/box/assumptions.sh "$bwork/release" "$f" "Release.$f" "Release.$f.$thm" \
        audit/bridge/compose/trusted-assumptions.txt audit/bridge/frontend/compiler-statement.txt); then
      echo "boxed $s: ok, Release.$f.$thm compiles; $out"
    else
      echo "boxed $s: FAILED, $out"; bad="$bad $s"
    fi
  done < "$bwork/release/boxed.txt"
  [ -z "$bad" ] || { echo "boxed: FAILED at$bad"; exit 1; }
  echo "boxed: ok, $# rows"
}

case $stage in
  prep) prep "$@" ;;
  prep-row) prep_row "$1" ;;
  rocq) rocq_stage "$@" ;;
  boxed) boxed_stage "$@" ;;
  row) cd "$work/rocq"; row "$@" ;;
  *) echo "usage: run.sh prep|rocq <S>... or run.sh boxed WORK C4 <S>... (row fail|skip <S>: one row, from rocq)"; exit 2 ;;
esac
