#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
# audit/bridge/certify/params/check-t4.sh TREE WORK SNAP [ab|link|all]:
# the release rows of one of rowgen.py's t4 row sets S
# (ROWGEN_SET=S, default t4; set t4 = the quarter t4q2, set t4q1 = its quarter t4q1: the rows of
# audit/bridge/certify/measure/t4.txt that its compose composed with an entry certificate; the tables
# rowgen/S/entries.txt and rowgen/S/rows.txt, the files params/S/rows/ and params/S/release/, all
# rowgen.py's), each row's <tag>_release_checked an instance of ONE theorem over every program,
# ReleaseMake.ReleaseAt(P, AB).release_checked (params/release/ReleaseMake.v), checked by the certify
# set's own scripts.  In WORK/tree: an overlay of this tree's audit/ (its tracked files and its
# untracked, not ignored ones, as on disk) whose params/rows/ and params/release/ are set S's
# (params/S/rows/, params/S/release/ and the hand-written ReleaseMake.v; S/release/ has
# the set's ReleaseBox_<M>.v and its own BoxProbe.lean too, rowgen.py's usage) and whose certify table entries.txt and rowgen/rows.txt are set S's tables (a
# script that reads one directly reads the set's), every step with ROWGEN_SET=S:
#   ab   1. rowgen.py regen-check (set S at params/S/: 0 lines) and the overlay's params/rows/ and
#           params/release/ (but ReleaseMake.v) = params/S/rows/, params/S/release/ (diff -r: 0 lines);
#        2. params/check-asmbridge.sh TREE WORK/ab SNAP/pinned SNAP/include: each row's run-row.sh record
#           at its pinned compilation and its line of rowgen/S/rows.txt (check-rec), every rows/*.v
#           compiled, Print Assumptions in fail mode;
#   link 3. params/check-c4link.sh TREE WORK/ab/all SNAP/c4 WORK/c4link with C4_BRIDGE=SNAP/compose (and
#           LEAN_IMPORT): release-check, regen-check, ReleaseMake.v, each row's export_eq, compare_eq,
#           <tag>_release_row and <tag>_release_checked, Witness.v, each in fail mode;
#        4. audit/bridge/certify/artifact.sh WORK/artifact WORK/ab/all SNAP/pinned SNAP/include at the
#           rows of `rowgen.py rows --artifact`: each row's asm13 extracted, its print = the pinned .s;
#   all  both (the default).  `link` needs WORK of an earlier `ab` of the same files and set (it checks
#        WORK/tree's params/S/, rowgen/S/, rowgen.py, ReleaseMake.v, measure/t4.txt and
#        measure/t4-entry.txt against this tree's: 0 diff lines).  With CHECK_T4_STOP=1, `ab` stops after
#        step 1 (no Rocq).
# SNAP is the set's quarter's clone's compilation: build/frontend/asm/pinned as SNAP/pinned,
# build/frontend/include as SNAP/include, build/frontend/c4 as SNAP/c4, build/bridge/certify/compose as
# SNAP/compose (a cp -a of the build of the tree that generated the set: 5c583dcbd for t4,
# 99e7f464c for t4q1).  The rows' programs,
# exports and compose step are the quarter's tree's: this checks the generator's set S at that
# compilation, not this tree's LeanCodegen front end.  Env as check-c4link.sh's (LEAN_IMPORT, rocq on
# PATH) and artifact.sh's (COMPCERT_TREE, CCOMP_CERT, CERT_TREE).
# The last line is "check-t4: ok, ..." (exit 0) or "check-t4: FAILED ..." (exit 1).
set -u
[ $# -ge 3 ] && [ $# -le 4 ] || { echo "usage: check-t4.sh TREE WORK SNAP [ab|link|all]"; exit 2; }
tree=$1 work=$2 snap=$3 stage=${4:-all}
case $stage in ab|link|all) ;; *) echo "check-t4: no stage $stage (ab, link, all)"; exit 2 ;; esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
say() { echo "check-t4: $*"; }
fails=0
fail() { say "FAIL $*"; fails=$((fails + 1)); }
snap=$(cd "$snap" && pwd) || exit 2
for d in pinned include c4 compose; do [ -d "$snap/$d" ] || { say "FAILED: no $snap/$d"; exit 1; }; done
rs=${ROWGEN_SET:-t4}
case $rs in certify|""|*/*|.*) say "FAILED: ROWGEN_SET=$rs is no t4 set of rowgen.py"; exit 2 ;; esac
[ -d "$here/$rs" ] && [ -d "$here/rowgen/$rs" ] || { say "FAILED: ROWGEN_SET=$rs: no params/$rs or params/rowgen/$rs"; exit 2; }
export ROWGEN_SET=$rs
unset ROWGEN_TABLE ROWGEN_ENTRIES ROWGEN_SOURCE ROWGEN_SOURCE_ENTRY
s0=$(date +%s)
p=$work/tree/audit/bridge/certify/params
if [ "$stage" != link ]; then
  rm -rf "$work"; mkdir -p "$work/tree" || exit 2
  work=$(cd "$work" && pwd); p=$work/tree/audit/bridge/certify/params
  if [ "$(git -C "$root" rev-parse --show-toplevel 2>/dev/null)" = "$(cd "$root" && pwd -P)" ]; then
    (cd "$root" && git ls-files -z --cached --others --exclude-standard audit | tar --null -T - -cf -) | tar -xf - -C "$work/tree" ||
      { say "FAILED: the copy of audit/"; exit 1; }
    say "tree $root: HEAD $(git -C "$root" rev-parse --short=9 HEAD), $(git -C "$root" status --porcelain --untracked-files=no audit | wc -l) changed tracked and $(git -C "$root" ls-files --others --exclude-standard audit | wc -l) untracked files of audit/ (copied as on disk)"
  else
    cp -a "$root/audit" "$work/tree/" || { say "FAILED: the copy of audit/"; exit 1; }
    say "tree $root: not a git tree (audit/ copied)"
  fi
  # the overlay: set $rs's rows/, release/ and tables in the certify set's places
  find "$p/rows" -maxdepth 1 -name '*.v' -delete
  find "$p/release" -maxdepth 1 -type f ! -name ReleaseMake.v -delete
  cp "$p/$rs"/rows/*.v "$p/rows/" && cp "$p/$rs"/release/* "$p/release/" &&
    cp "$p/rowgen/$rs/rows.txt" "$p/rowgen/rows.txt" && cp "$p/rowgen/$rs/entries.txt" "$p/../entries.txt" ||
    { say "FAILED: the overlay"; exit 1; }
  say "overlay $work/tree: params/rows/ = params/$rs/rows/ ($(ls "$p/rows" | wc -l) files), params/release/ = ReleaseMake.v and params/$rs/release/ ($(ls "$p/$rs/release" | wc -l) files), entries.txt = rowgen/$rs/entries.txt, rowgen/rows.txt = rowgen/$rs/rows.txt; rows: $(python3 "$p/rowgen.py" rows 2>&1)"
  say "==== 1. regen-check, the overlay"
  if python3 "$p/rowgen.py" regen-check --work "$work/regen" > "$work/regen-check.txt" 2>&1; then say "$(tail -1 "$work/regen-check.txt" | cut -c1-600)"
  else cat "$work/regen-check.txt"; fail "rowgen.py regen-check (set $rs)"; fi
  n=$( { diff -r "$p/$rs/rows" "$p/rows"; diff -r -x ReleaseMake.v "$p/$rs/release" "$p/release"; } | wc -l)
  [ "$n" -eq 0 ] && say "overlay: params/rows/ and params/release/ (but ReleaseMake.v) = params/$rs/rows/, params/$rs/release/ (diff -r: 0 lines)" ||
    fail "overlay: params/rows/, params/release/ differ from params/$rs/ ($n diff lines)"
  [ "$fails" -eq 0 ] || { say "FAILED, $fails failures (before check-asmbridge.sh)"; exit 1; }
  # CHECK_T4_STOP=1 (tests/check_asmbridge.py): the overlay and step 1 alone, no Rocq
  [ -z "${CHECK_T4_STOP:-}" ] || { say "ok, step 1 only (CHECK_T4_STOP), $(( $(date +%s) - s0 )) s"; exit 0; }
  say "==== 2. check-asmbridge.sh"
  s=$(date +%s)
  bash "$p/check-asmbridge.sh" "$tree" "$work/ab" "$snap/pinned" "$snap/include" > "$work/asmbridge.log" 2>&1; rc=$?
  grep '^asmbridge: \(row [^:]*: [0-9]* s$\|row [^:]*: its line\|rowgen: \|FAIL\|==== step\|negative\|ok, \|FAILED\)' "$work/asmbridge.log" | cut -c1-400
  say "check-asmbridge.sh exit $rc, $(( $(date +%s) - s )) s; $(cat "$work/ab/checks/make.log" 2>/dev/null | grep -c '^asmbridge: OK ') files OK (make.log; asmbridge.log keeps 20000 bytes of it), $(grep -c '^asmbridge: PA ok' "$work/asmbridge.log") PA ok"
  [ "$rc" -eq 0 ] || fail "check-asmbridge.sh (log $work/asmbridge.log)"
else
  work=$(cd "$work" && pwd) || exit 2; p=$work/tree/audit/bridge/certify/params
  [ -s "$work/ab/all/AsmBridge.vo" ] || { say "FAILED: link: no $work/ab/all/AsmBridge.vo (run the ab stage first)"; exit 1; }
  n=$( { diff -r "$here/$rs" "$p/$rs"; diff -r "$here/rowgen/$rs" "$p/rowgen/$rs"; for f in rowgen.py release/ReleaseMake.v ../measure/t4.txt ../measure/t4-entry.txt; do
    [ -e "$here/$f" ] || [ -e "$p/$f" ] && cmp "$here/$f" "$p/$f"; done; } 2>&1 | wc -l)
  [ "$n" -eq 0 ] && say "link: $work/tree's params/$rs/, rowgen/$rs/, rowgen.py, ReleaseMake.v, measure/t4.txt and measure/t4-entry.txt = this tree's (0 diff lines)" ||
    { say "FAILED: link: $work/tree's params/$rs/ or rowgen differ from this tree's ($n lines): run the ab stage again"; exit 1; }
fi
if [ "$stage" != ab ] && [ "$fails" -eq 0 ]; then
  say "==== 3. check-c4link.sh"
  s=$(date +%s)
  rm -rf "$work/c4link"
  C4_BRIDGE=$snap/compose bash "$p/check-c4link.sh" "$tree" "$work/ab/all" "$snap/c4" "$work/c4link" > "$work/c4link.log" 2>&1; rc=$?
  grep '^c4link: \(ok row \|rowgen: \|rows of \|ok ReleaseMake\|ok Witness\|Box \|FAIL\|ok, \)' "$work/c4link.log" | cut -c1-400
  say "check-c4link.sh exit $rc, $(( $(date +%s) - s )) s"
  [ "$rc" -eq 0 ] || fail "check-c4link.sh (log $work/c4link.log)"
  say "==== 4. artifact.sh"
  s=$(date +%s)
  if arows=$(python3 "$p/rowgen.py" rows --artifact); then
    rm -rf "$work/artifact"
    # shellcheck disable=SC2086
    COMPCERT_TREE=$tree sh "$p/../artifact.sh" "$work/artifact" "$work/ab/all" "$snap/pinned" "$snap/include" $arows > "$work/artifact.log" 2>&1; rc=$?
    grep '^artifact: \(pinned ccomp\|Asm13.v\|Extr.v\|ok row \|FAIL\|ok, \)' "$work/artifact.log" | cut -c1-400
    say "artifact.sh exit $rc, $(( $(date +%s) - s )) s, rows: $arows"
    [ "$rc" -eq 0 ] || fail "artifact.sh (log $work/artifact.log)"
  else fail "rowgen.py rows --artifact"; fi
fi
[ "$fails" -eq 0 ] || { say "FAILED, $fails failures ($(( $(date +%s) - s0 )) s)"; exit 1; }
say "ok, stage $stage, $(( $(date +%s) - s0 )) s, set $rs: $(python3 "$p/rowgen.py" rows | wc -w) rows of rowgen/$rs/entries.txt ($(python3 "$p/rowgen.py" rows))$([ "$stage" != ab ] && echo "; check-c4link: $(tail -1 "$work/c4link.log" | cut -c1-120); artifact: $(tail -1 "$work/artifact.log" | cut -c1-120)")"
