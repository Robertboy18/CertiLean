#!/usr/bin/env bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# audit/bridge/certify/tests/check_boxc_reuse.sh [<boxc.sh>]:
# params/boxc.sh's reuse of an fe stage (BOXC_STAGE=fe) by a row job (BOXC_FE), on a fixture with every
# compile stubbed (no Lean, no Rocq, no CompCert).  The fixture is a scratch git tree that holds the
# boxc.sh under test (default: this tree's params/boxc.sh) at audit/bridge/certify/params/ beside stub
# scripts for every step boxc.sh starts (rowgen.py, chain_names.py, check-asmbridge.sh, check-c4link.sh,
# frontend/diff-asm.sh, wrap-run.sh, tests/wrap-run-duplicate.sh, c4.sh, c5.sh) and stub lake, lean and
# rocq commands, a compose directory and log (start, "certify bridge: ok", "helper export equality:
# ok", "asmbridge: ok", "front end at every row ...: ok", an EXIT line), a saved bridge over the Box run's step
# (BOXC_BRIDGE) and a Box run's chain CertBox.S000..S001 whose log has the "run end" and "bx: end" lines.
# Each stub appends its name to a call log, so a case reads which steps ran.  The cases, in order:
#   job-fe     BOXC_C0=job BOXC_STAGE=fe: exit 0, "boxc: fe: ok", C0 (diff-asm, wrap-run, duplicate),
#              check-asmbridge, c4 and c5 each run once;
#   job-hit    BOXC_C0=job, the row job with BOXC_FE = job-fe's directory and the same inputs: exit 0, "the
#              same inputs", none of the C0, ALL or C4 steps runs, no root J/root, ALL and C4 are job-fe's
#              files byte for byte, check-c4link runs once, no "unbound variable" (an unguarded
#              copy branch would expand the unset BR and stop the job here);
#   job-miss   the same after one file of the compose's certify bridge modules changed (still newer than
#              the compose's start, not newer than its end): exit 0, "other inputs", C0, check-asmbridge,
#              c4 and c5 each run once, ALL is this job's build, not job-fe's;
#   cmp-fe     BOXC_C0=compose BOXC_STAGE=fe: exit 0, ALL copied from the compose's asmbridge-gate/all
#              (its "asmbridge: ok"), C4 built (c4 and c5 once), no C0 step;
#   cmp-hit    BOXC_C0=compose, the row job with BOXC_FE = cmp-fe's directory: exit 0, "the same
#              inputs", no check-asmbridge, c4 or c5, ALL and C4 cmp-fe's files;
#   tree the tree must be the compose's commit (its log's "compose <name> in <dir> at
#              <sha>" line) but for audit/bridge/certify/{params,tests}/ and *.md: a dry run (BOXC_DRY=1)
#              after a commit of a params/ file and a .md file is ready (exit 0, the "this tree is cfix's
#              commit" line), after a commit of a library file it is not (exit 3, the MISSING line names
#              the file), and with no commit line in the log it is not (exit 3).
# Prints one PASS or FAIL line per case and "boxc reuse: N passed, M failed"; exits 1 on any FAIL.
# Work files: $TMPDIR/boxc-reuse (default TMPDIR: build/ of this tree), removed at the start.
set -u
# the caller's BOXC_* settings (BOXC_WT, BOXC_ROW, BOXC_DRY, ...) are not the fixture's
for v in $(compgen -v BOXC_); do unset "$v"; done
root=$(cd "$(dirname "$0")/../../../.." && pwd)
src=${1:-$root/audit/bridge/certify/params/boxc.sh}
[ -s "$src" ] || { echo "check_boxc_reuse: no $src"; exit 2; }
W=${TMPDIR:-$root/build}/boxc-reuse
rm -rf "$W"; mkdir -p "$W" || exit 2
W=$(cd "$W" && pwd -P)
T=$W/tree C=$W/compose SB=$W/saved-bridge BB=$W/box BIN=$W/bin
export STUBLOG=$W/calls.log
: > "$STUBLOG"
passed=0 failed=0
pass() { echo "PASS $1"; passed=$((passed + 1)); }
fail() { echo "FAIL $1: $2"; failed=$((failed + 1)); }

# --- stubs: each appends "<name> <args>" to $STUBLOG
stub() { # stub PATH BODY: an executable script that logs its call, then runs BODY
  mkdir -p "$(dirname "$1")"
  { echo '#!/usr/bin/env bash'; echo 'echo "$(basename "$0") $*" >> "$STUBLOG"'; printf '%s\n' "$2"; } > "$1"; chmod +x "$1"; }
pystub() { # pystub PATH BODY: the same for a python3 script (boxc.sh runs params/*.py with python3)
  mkdir -p "$(dirname "$1")"
  { echo '#!/usr/bin/env python3'; echo 'import os, sys'
    echo 'open(os.environ["STUBLOG"], "a").write(os.path.basename(sys.argv[0]) + " " + " ".join(sys.argv[1:]) + "\n")'
    printf '%s\n' "$2"; } > "$1"; chmod +x "$1"; }
P=$T/audit/bridge/certify/params F=$T/audit/bridge/frontend
mkdir -p "$P/release" "$F/tests" "$T/build" || exit 2
cp "$src" "$P/boxc.sh" && chmod +x "$P/boxc.sh"
pystub "$P/rowgen.py" 'a = sys.argv[1:2]
if a == ["box-rows"]: print("Certify1_tone LeanCodegen_2e_EndToEnd_2e_ToneOf_2e_tone fragment")
elif a == ["release-check"]: print("release-check: ok (stub)")
elif a == ["regen-check"]: print("regen-check: ok, 0 diff lines (stub)")
else: sys.exit(2)'
pystub "$P/chain_names.py" 'for n in sys.argv[4:]: print("ok", n, "<- stub")'
stub "$P/check-asmbridge.sh" 'mkdir -p "$2/all" && echo "ALL built $(date +%s%N) $$" > "$2/all/AsmBridge.vo" && echo "asmbridge: ok (stub)"'
stub "$P/check-c4link.sh" 'mkdir -p "$4" && echo "c4link: ok row Certify1_tone: tone_release_checked (stub)" && echo "c4link: ok, 1 rows (stub)"'
stub "$F/diff-asm.sh" 'mkdir -p build/frontend/asm/pinned build/frontend/include && echo "s $$" > build/frontend/asm/pinned/tone.s && echo h > build/frontend/include/lean.h && echo "diff-asm: ok (stub)"'
stub "$F/wrap-run.sh" 'mkdir -p build/frontend/c build/frontend/wrap && echo "row 1" > build/frontend/c/certify-runs.txt && echo w > build/frontend/wrap/w.c && echo "# wrap-run: 1 rows (stub)"'
stub "$F/tests/wrap-run-duplicate.sh" 'echo "wrap-run duplicate: ok (stub)"'
stub "$F/c4.sh" 'mkdir -p build/frontend/c4 && echo "C4 built $(date +%s%N) $$" > build/frontend/c4/FrontendEntry.vo && echo "# c4: ok (stub)"'
stub "$F/c5.sh" 'echo "c5 table: ok (stub)"'
stub "$BIN/lake" 'echo "Build completed successfully (stub, up-to-date)"'
stub "$BIN/lean" 'echo "Lean (version 4.35.0, stub)"'
stub "$BIN/rocq" 'case $1 in --version) echo "The Rocq Prover, version 9.2.0 (stub)";;
  compile) f=${!#}; echo "vo $f" > "${f%.v}.vo";; *) exit 2;; esac'
stub "$BIN/ccomp" 'exit 0'; cp "$BIN/ccomp" "$BIN/ccomp-cert"
cat > "$P/release/ReleaseBox_Certify1_tone.v" <<'V'
(* fixture: the lines boxc.sh reads *)
Theorem tone_release (W : Archi.win64 = false) :
  True.
Proof.
  exact (ReleaseRow_Certify1_tone.tone_release_checked _ CertBox.BoxImport.Entry_check CertBox.BoxImport.Entry_check_sound W).
Qed.
V
echo '/build' > "$T/.gitignore"
(cd "$T" && git init -q && git add -A && git -c user.name=fixture -c user.email=fixture@localhost commit -qm fixture) || { echo "check_boxc_reuse: git fixture failed"; exit 2; }

# --- the compose: its start an hour ago, its outputs now, its EXIT line ten minutes ahead
cs=$(( $(date +%s) - 3600 )); CSTART=$(date -u -d "@$cs" +%FT%TZ)
CL=$W/test-compose-cfix.log
mkdir -p "$C/build/bridge/certify/compose" "$C/build/bridge/certify/lean/BridgeCertify" "$C/build/helper-exports" \
  "$C/build/bridge/certify/asmbridge-gate/all" "$C/build/frontend/asm/pinned" "$C/build/frontend/c" "$C/build/frontend/include" \
  "$C/build/frontend/wrap" "$C/build/frontend/c4"
echo "compose step" > "$C/build/bridge/certify/compose/ImportStep.vo"
echo "Definition x := 0." > "$C/build/bridge/certify/compose/Tone.v"; echo "compose vo" > "$C/build/bridge/certify/compose/Tone.vo"
echo "def tone := 0" > "$C/build/bridge/certify/lean/BridgeCertify/Tone.lean"
echo "Definition e := 0." > "$C/build/helper-exports/ExportTone.v"; echo "int f;" > "$C/build/helper-exports/tone.c"
echo "compose ALL" > "$C/build/bridge/certify/asmbridge-gate/all/AsmBridge.vo"
echo s > "$C/build/frontend/asm/pinned/tone.s"; echo "row 1" > "$C/build/frontend/c/certify-runs.txt"
echo h > "$C/build/frontend/include/lean.h"; echo w > "$C/build/frontend/wrap/w.c"; echo "compose C4" > "$C/build/frontend/c4/FrontendEntry.vo"
{ echo "compose cfix in $C at $(git -C "$T" rev-parse --short=9 HEAD)"; echo "certify bridge: ok"; echo "helper export equality: ok"; echo "C0 wrappers: ok"; echo "asmbridge: ok"
  echo "front end at every row: ok"; echo "$(date -u -d "@$(( $(date +%s) + 600 ))" +%T)Z EXIT 0"; } > "$CL"
# the saved bridge: the compose's sources, compiled over the Box run's step
mkdir -p "$SB"; cp "$C/build/bridge/certify/compose/Tone.v" "$SB/"; echo "box step" > "$SB/ImportStep.vo"; echo "saved vo" > "$SB/Tone.vo"
# the Box run's chain S000..S001 over that step
mkdir -p "$BB/c4" "$BB/seg" "$BB/rocq"; cp "$SB/ImportStep.vo" "$BB/c4/ImportStep.vo"; echo "(* step *)" > "$BB/c4/ImportStep.v"
echo '{"files": ["S001.v"], "k0": 1}' > "$BB/seg/plan.json"
for k in 0 1; do echo "(* S00$k *)" > "$BB/rocq/S00$k.v"; echo "vo" > "$BB/rocq/S00$k.vo"; done
BL=$W/test-box-bx.log
{ echo "run end 12:00:00Z: 1 files, 0 files not reached, last passed CertBox.S001; admitted: none; (fixture)"; echo "bx: end 12:00:01Z, EXIT 0"; } > "$BL"

# boxc NAME J [VAR=VALUE ...]: boxc.sh of the fixture tree, its output in $W/NAME.out, its calls in $W/NAME.calls
boxc() { local n=$1 j=$2; shift 2; : > "$STUBLOG"
  (cd "$T" && env PATH="$BIN:$PATH" LEAN_IMPORT=$W/rli OCAMLPATH=$W/ocaml COMPCERT_TREE=$W/compcert CCOMP=$BIN/ccomp CCOMP_CERT=$BIN/ccomp-cert \
    BOXC_CL="$CL" BOXC_CSTART="$CSTART" BOXC_CDIR="$C" BOXC_BRIDGE="$SB" BOXC_BB="$BB" BOXC_BL="$BL" BOXC_SEGEND='^bx: end .*, EXIT 0$' \
    BOXC_J="$j" "$@" bash audit/bridge/certify/params/boxc.sh) > "$W/$n.out" 2>&1
  echo $? > "$W/$n.rc"; cp "$STUBLOG" "$W/$n.calls"; }
calls() { grep -c "^$2 " "$W/$1.calls"; }  # calls CASE STUB: how many times STUB ran in CASE
has() { grep -q -- "$2" "$W/$1.out"; }
# check CASE COND MESSAGE...: collect the failed conditions of a case
bad=''
chk() { if ! eval "$1"; then bad="$bad; $2"; fi; }
verdict() { if [ -z "$bad" ]; then pass "$1"; else fail "$1" "${bad#; } (output $W/$1.out)"; tail -5 "$W/$1.out" | sed 's/^/  | /'; fi; bad=''; }

# job-fe
boxc job-fe "$W/fe-job" BOXC_C0=job BOXC_STAGE=fe
chk '[ "$(cat $W/job-fe.rc)" = 0 ]' "exit $(cat "$W/job-fe.rc")"
chk 'has job-fe "^boxc: fe: ok"' 'no "boxc: fe: ok"'
for s in diff-asm.sh wrap-run.sh wrap-run-duplicate.sh check-asmbridge.sh c4.sh c5.sh; do chk "[ \$(calls job-fe $s) = 1 ]" "$s ran $(calls job-fe $s) times, not once"; done
chk '[ -s $W/fe-job/fe.txt ] && [ -s $W/fe-job/ab/AsmBridge.vo ] && [ -s $W/fe-job/c4/FrontendEntry.vo ]' "no fe.txt, ALL or C4 in the fe directory"
verdict job-fe

# job-hit
boxc job-hit "$W/row-job" BOXC_C0=job BOXC_FE="$W/fe-job"
chk '[ "$(cat $W/job-hit.rc)" = 0 ]' "exit $(cat "$W/job-hit.rc")"
chk 'has job-hit "the same inputs (manifest md5"' 'no "the same inputs" line'
chk '! has job-hit "unbound variable"' 'an unbound variable'
for s in diff-asm.sh wrap-run.sh wrap-run-duplicate.sh check-asmbridge.sh c4.sh c5.sh; do chk "[ \$(calls job-hit $s) = 0 ]" "$s ran $(calls job-hit $s) times on a hit"; done
chk '[ $(calls job-hit check-c4link.sh) = 1 ]' "check-c4link.sh ran $(calls job-hit check-c4link.sh) times, not once"
chk '[ ! -e $W/row-job/root ]' "a root J/root on a hit"
chk 'cmp -s $W/row-job/ab/AsmBridge.vo $W/fe-job/ab/AsmBridge.vo && cmp -s $W/row-job/c4/FrontendEntry.vo $W/fe-job/c4/FrontendEntry.vo' "ALL or C4 not the fe stage's files"
chk 'has job-hit "^boxc: end .*check-c4link exit 0$"' 'no "boxc: end ..., check-c4link exit 0" line'
verdict job-hit

# job-miss: one certify bridge module changed after the fe stage
echo "def tone := 1" > "$C/build/bridge/certify/lean/BridgeCertify/Tone.lean"
boxc job-miss "$W/row-job" BOXC_C0=job BOXC_FE="$W/fe-job"
chk '[ "$(cat $W/job-miss.rc)" = 0 ]' "exit $(cat "$W/job-miss.rc")"
chk 'has job-miss "other inputs (1 manifest lines differ\|other inputs (2 manifest lines differ"' 'no "other inputs" line naming the changed manifest line'
for s in diff-asm.sh wrap-run.sh wrap-run-duplicate.sh check-asmbridge.sh c4.sh c5.sh check-c4link.sh; do chk "[ \$(calls job-miss $s) = 1 ]" "$s ran $(calls job-miss $s) times on a miss, not once"; done
chk '! cmp -s $W/row-job/ab/AsmBridge.vo $W/fe-job/ab/AsmBridge.vo && ! cmp -s $W/row-job/c4/FrontendEntry.vo $W/fe-job/c4/FrontendEntry.vo' "ALL or C4 is the fe stage's file on a miss"
chk 'has job-miss "^boxc: end .*check-c4link exit 0$"' 'no "boxc: end ..., check-c4link exit 0" line'
verdict job-miss
echo "def tone := 0" > "$C/build/bridge/certify/lean/BridgeCertify/Tone.lean"

# cmp-fe and cmp-hit: C0 from the compose (BOXC_C0 unset)
boxc cmp-fe "$W/fe-cmp" BOXC_STAGE=fe
chk '[ "$(cat $W/cmp-fe.rc)" = 0 ]' "exit $(cat "$W/cmp-fe.rc")"
chk 'has cmp-fe "^boxc: fe: ok"' 'no "boxc: fe: ok"'
for s in diff-asm.sh wrap-run.sh check-asmbridge.sh; do chk "[ \$(calls cmp-fe $s) = 0 ]" "$s ran $(calls cmp-fe $s) times (C0 and ALL are the compose's)"; done
for s in c4.sh c5.sh; do chk "[ \$(calls cmp-fe $s) = 1 ]" "$s ran $(calls cmp-fe $s) times, not once"; done
chk 'cmp -s $W/fe-cmp/ab/AsmBridge.vo $C/build/bridge/certify/asmbridge-gate/all/AsmBridge.vo' "ALL is not the compose's"
verdict cmp-fe
boxc cmp-hit "$W/row-cmp" BOXC_FE="$W/fe-cmp"
chk '[ "$(cat $W/cmp-hit.rc)" = 0 ]' "exit $(cat "$W/cmp-hit.rc")"
chk 'has cmp-hit "the same inputs (manifest md5"' 'no "the same inputs" line'
for s in diff-asm.sh wrap-run.sh check-asmbridge.sh c4.sh c5.sh; do chk "[ \$(calls cmp-hit $s) = 0 ]" "$s ran $(calls cmp-hit $s) times on a hit"; done
chk 'cmp -s $W/row-cmp/ab/AsmBridge.vo $W/fe-cmp/ab/AsmBridge.vo && cmp -s $W/row-cmp/c4/FrontendEntry.vo $W/fe-cmp/c4/FrontendEntry.vo' "ALL or C4 not the fe stage's files"
chk 'has cmp-hit "^boxc: end .*check-c4link exit 0$"' 'no "boxc: end ..., check-c4link exit 0" line'
verdict cmp-hit

# tree: the compose's commit but for the job's own files
gc() { (cd "$T" && git add -A && git -c user.name=fixture -c user.email=fixture@localhost commit -qm "$1"); }
echo "# job notes" > "$P/notes.txt"; echo "# notes" > "$T/NOTES.md"; gc "job files"
boxc tree-job "$W/row-tree" BOXC_C0=job BOXC_DRY=1
chk '[ "$(cat $W/tree-job.rc)" = 0 ]' "exit $(cat "$W/tree-job.rc") after a params/ and a .md commit"
chk 'has tree-job "dry: ok this tree is cfix.s commit"' 'no "this tree is cfix'"'"'s commit" line'
echo "def lib := 0" > "$T/Lib.lean"; gc "a library file"
boxc tree-lib "$W/row-tree" BOXC_C0=job BOXC_DRY=1
chk '[ "$(cat $W/tree-lib.rc)" = 3 ]' "exit $(cat "$W/tree-lib.rc") after a library commit, not 3"
chk 'has tree-lib "dry: MISSING this tree at cfix.s commit .*Lib.lean"' 'no MISSING line naming Lib.lean'
sed -i '/^compose cfix in /d' "$CL"
boxc tree-none "$W/row-tree" BOXC_C0=job BOXC_DRY=1
chk '[ "$(cat $W/tree-none.rc)" = 3 ]' "exit $(cat "$W/tree-none.rc") with no commit line, not 3"
chk 'has tree-none "dry: MISSING cfix.s commit (a .compose <name> in"' 'no MISSING line for the commit line'
cat "$W/tree-job.out" "$W/tree-lib.out" "$W/tree-none.out" > "$W/tree.out"
verdict tree

echo "boxc reuse: $passed passed, $failed failed (boxc.sh $src, md5 $(md5sum < "$src" | cut -c1-12))"
[ "$failed" -eq 0 ]
