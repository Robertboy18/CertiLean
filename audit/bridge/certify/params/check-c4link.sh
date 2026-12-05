#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# audit/bridge/certify/params/check-c4link.sh TREE ALL C4 WORK:
# the link from the program of the compilation equation to the release route's E, at
# each row of params/rows/ (M, its program <M>Wrap.prog).  The release route's E for the row is
# c4.sh's Compare<M>Wrap.E, defined as Export<M>Wrap.prog (audit/bridge/frontend/c4.sh, the line
# `Definition E : Clight.program := Export$x.prog.`), where Export<M>Wrap.v is c4.sh's copy of
# ccomp-cert's export of the row; RowCClight_<M>.clight_asm_eq is about <M>Wrap.prog, the stage's
# copy of the same export (check-asmbridge.sh step 2).  For each row this script writes
# WORK/ExportEq_<M>.v, `Theorem export_eq_<M> : <M>Wrap.prog = Frontend.Export<M>Wrap.prog` by
# reflexivity, compiles it in fail mode against the stage's compiled files (ALL: check-asmbridge.sh's
# WORK/all, logical name LeanCodegenParams) and c4.sh's (C4: build/frontend/c4, logical name
# Frontend), and checks its Print Assumptions with check_assumptions.py in fail mode against
# trusted-compiled.txt.  With C4_BRIDGE (c4.sh's BRIDGE_BUILD, logical name Bridge) and LEAN_IMPORT
# (c4.sh's plugin) set and C4/Compare<M>Wrap.vo present, it also writes WORK/CompareEq_<M>.v,
# `Theorem compare_eq_<M> : <M>Wrap.prog = Frontend.Compare<M>Wrap.E` by reflexivity (the release
# route's E itself, release.py's `Compiler.transf_clight_program Compare<X>.E = OK tp`), checked the
# same way.  TREE: the stock CompCert tree of both builds.  The last line is
# "c4link: ok, ..." (exit 0) or "c4link: FAILED ..." (exit 1).  A row whose name is not a certify
# row's (Certify<N>_<name>, the rows c4.sh compares) is listed and skipped.  compare_eq loads the
# plugin (through Compare<M>Wrap's Requires), so rocq needs its findlib packages: OCAMLPATH as for
# c4.sh (without it rocq stops at the first Require with "Findlib error: yojson not found").
# THE RELEASE APPLICATION AT MAKE(ROW).  First
# `rowgen.py release-check`: params/release/ReleaseRow_<M>.v is, byte for byte, rowgen.py's text
# for each row of rowgen/rows.txt that is a certify row (a difference, a missing or an extra file
# fails).  Then at each row with params/release/ReleaseRow_<M>.v, after compare_eq_<M>: the file
# copied into WORK and compiled there (logical name CertLink, as ExportEq and CompareEq),
# its theorem <tag>_release_row (release.py's <tag>_release at tp := RowVal_<M>.asm13 with the
# compilation equation RowCClight_<M>.clight_asm_eq proved) checked by check_assumptions.py in fail
# mode against trusted-compiled.txt, the import flags under a module alias Located as run.sh
# release does (LOC_ReleaseRow_<M>.v).  With C4_BRIDGE and LEAN_IMPORT set (compose), a certify
# row whose C4/Compare<M>Wrap.vo or C4/Entry<rowid>.vo is missing fails; without them only
# export_eq_<M> is tried.  compose/run.sh sources params/c4link-block.sh after the front-end
# block, whose c5.sh --table writes C4/Entry<rowid>.vo.
# First, with C4_BRIDGE and LEAN_IMPORT set, params/release/ReleaseMake.v
# (the release theorem at a compiler with a simulation proof, entry_compiled_by, and over Make(P),
# ReleaseMake(P).entry_compiled_make, at P = Stock entry_compiled_make_at_stock) copied into WORK and
# compiled there (logical name CertLink), each of its two theorems' Print Assumptions in its own file
# (PA_ReleaseMake_<name>.v) checked by check_assumptions.py in fail mode as a release row's; each
# ReleaseRow_<M>.v applies entry_compiled_by, so a failure here fails every row's release.
# ReleaseMake.v's functor ReleaseAt(P, AB) (link2_at and
# release_at, at every (E, asm13) that Make(P)'s compiler accepts and every recorded P with win64 =
# false) at Stock, ReleaseAtStock.link2_at and ReleaseAtStock.release_at, checked the same way (the
# PA file names with _ for .); each ReleaseRow_<M>.v is the instance ReleaseAt Endpoint_<M>.Row
# Endpoint_<M>.RowAB, and Witness.v's second Check at each row is that instance's link2_at.
# Link 2: THE RELEASE THEOREM OF EACH ROW AT ITS CERTIFIED
# ASSEMBLY.  With C4_BRIDGE and LEAN_IMPORT set, after every row: params/release/Witness.v (rowgen.py
# witness, ONE file over every certify row of rowgen/rows.txt; release-check above compares it with the
# generator's text) copied into WORK and compiled there (logical name CertLink, after each row's
# ReleaseRow_<M>.v): at each row three Checks at their types written out, the row's <tag>_release_row
# (asm13's behaviour from Box Runs and Archi.win64 = false), link 2 at the row
# (ReleaseRow_<M>.RA.link2_at, before Endpoint_<M>.RowAB.stock_correct) and RowC's equation at c4.sh's E,
# RowC.Compiler.transf_clight_program Compare<M>Wrap.E = OK asm13 (RowCClight_<M>.clight_asm_eq, by
# compare_eq_<M>).  Then at each row of Witness.v: its <tag>_release_row must be the theorem whose
# ReleaseRow_<M>.v passed above (its Print Assumptions, which covers the other two Checks, in fail mode),
# and the rows of Witness.v must be those rows.  CompCert's own equation
# Compiler.transf_clight_program E = OK asm13 is OPEN (not pursued) and Witness.v does not use it.
# THE COMPOSED RELEASE THEOREM AND THE ROWS FROM
# CERTIFY'S TABLE.  The rows are those of certify's own table, audit/bridge/certify/entries.txt
# (`rowgen.py rows`, in its order), never a hand list: a row of it without params/rows/RowCClight_<M>.v
# or without its recorded line of rowgen/rows.txt fails.  ReleaseMake.v's ReleaseAt(P, AB).release_checked
# (release_at with its Box built from link 3's premises Certificate, check, check_sound, c and h, the form
# the import of Lean's Entry.check_sound gives) is checked at Stock as ReleaseAtStock.release_checked, and
# at each row, after <tag>_release_row, the row's <tag>_release_checked (ReleaseRow_<M>.v, the instance
# with every premise but link 3 and W discharged: a conditional instance) in its own file
# PA_ReleaseRow_<M>_checked.v, in fail mode the same way; Witness.v's fourth Check at each row must be
# that theorem.
# After release-check, `rowgen.py regen-check --work
# WORK/regen`: EVERY generated file of params/ (rows/<T>_<M>.v at each line of rowgen/rows.txt,
# release/ReleaseRow_<M>.v at each row of certify's table and release/Witness.v, and at/'s WrapOf
# instance) regenerated into WORK/regen and `diff -r` with params/rows, params/release and params/at
# but their hand-written files (release/ReleaseMake.v, at/WrapOfRow.v, at/WrapOfRowC.v): 0 diff lines
# or the check fails (a changed, a missing or an extra file is a diff line).
# After Witness.v, link 3
# at the imported check (the block before the summary line): each row's release/ReleaseBox_<M>.v when
# $C4_BOX/BoxImport.vo exists (default build/bridge/certify/box/rocq, params/box-export.sh), else
# "Box 0 of N ... not tried"; C4_BOX_JOBS (default 1) of those files compile at a time, each under
# timeout CTIME (default 600 s), and a timeout is its row's failure line "timeout CTIME s".
# C4_BOX_ROWS="M ..." compiles those ReleaseBox rows only (default every
# row); the summary line lists the others as not tried.
# The gate skips these files when that artifact is
# absent: every ReleaseBox_<M>.v of params/release/ has a report line of its own, compiled or not:
# "c4link: Box row M (FORM form): skipped: BoxImport absent (no $C4_BOX/BoxImport.vo); ReleaseBox_M.v
# not compiled" without the import ("skipped: not in compose's mode ..." when the import exists but
# C4_BRIDGE or LEAN_IMPORT is unset; "skipped: not in C4_BOX_ROWS ..." for a row C4_BOX_ROWS leaves
# out), FORM rowgen.py box-rows' (fragment or calls), and the Box 0 line counts the skipped files.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
[ $# -eq 4 ] || { echo "usage: check-c4link.sh TREE ALL C4 WORK" >&2; exit 2; }
tree=$(cd "$1" && pwd -P) || exit 2
all=$(cd "$2" && pwd -P) || exit 2
c4=$(cd "$3" && pwd -P) || exit 2
case $4 in /*) work=$4 ;; *) work=$PWD/$4 ;; esac
# the compile runs in WORK: C4_BRIDGE and LEAN_IMPORT as absolute paths
if [ -n "${C4_BRIDGE:-}" ]; then C4_BRIDGE=$(cd "$C4_BRIDGE" && pwd -P) || exit 2; fi
if [ -n "${LEAN_IMPORT:-}" ]; then LEAN_IMPORT=$(cd "$LEAN_IMPORT" && pwd -P) || exit 2; fi
case $work in /|"$root"|"$root/") echo "check-c4link.sh: refusing WORK=$work" >&2; exit 2 ;; esac
rm -rf "$work"; mkdir -p "$work" || exit 2
cat "$root/audit/bridge/compose/trusted-assumptions.txt" "$root/audit/bridge/frontend/compiler-statement.txt" > "$work/trusted-compiled.txt"
INC="-R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do INC="$INC -R $tree/$d compcert.$d"; done
fails=0 n=0 rel_ok='' nrel=0
ca=$root/audit/bridge/scripts/check_assumptions.py
full=0; [ -n "${C4_BRIDGE:-}" ] && [ -n "${LEAN_IMPORT:-}" ] && full=1
inc_full="-Q ${LEAN_IMPORT:-}/src LeanImport -I ${LEAN_IMPORT:-}/src $INC -R ${C4_BRIDGE:-} Bridge -R $all LeanCodegenParams -R $c4 Frontend -R $work CertLink"
if python3 "$here/rowgen.py" release-check > "$work/release-check.txt" 2>&1; then
  echo "c4link: $(tail -1 "$work/release-check.txt")"
else
  cat "$work/release-check.txt"; echo "c4link: FAIL rowgen.py release-check"; fails=$((fails + 1))
fi
if python3 "$here/rowgen.py" regen-check --work "$work/regen" > "$work/regen-check.txt" 2>&1; then
  echo "c4link: $(tail -1 "$work/regen-check.txt")"
else
  cat "$work/regen-check.txt"; echo "c4link: FAIL rowgen.py regen-check: a generated file of params/ is not the generator's output"; fails=$((fails + 1))
fi
mk_ok=0
if [ "$full" -eq 1 ]; then
  cp "$here/release/ReleaseMake.v" "$work/ReleaseMake.v"
  # shellcheck disable=SC2086
  if (cd "$work" && /usr/bin/time -o ReleaseMake.time -f "%e s, MAXRSS %M KB" timeout "${CTIME:-600}" rocq compile -q $inc_full ReleaseMake.v > ReleaseMake.log 2>&1); then
    mk_ok=1
    for tq in entry_compiled_by entry_compiled_make_at_stock ReleaseAtStock.link2_at ReleaseAtStock.release_at ReleaseAtStock.release_checked; do
      t=${tq//./_}
      printf 'Require CertLink.ReleaseMake.\nPrint Assumptions CertLink.ReleaseMake.%s.\n' "$tq" > "$work/PA_ReleaseMake_$t.v"
      # shellcheck disable=SC2086
      (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full "PA_ReleaseMake_$t.v" > "PA_ReleaseMake_$t.log" 2>&1) ||
        { tail -20 "$work/PA_ReleaseMake_$t.log"; echo "c4link: FAIL ReleaseMake.$tq: PA_ReleaseMake_$t.v does not compile"; fails=$((fails + 1)); mk_ok=0; continue; }
      python3 "$ca" --locate-queries "$work/trusted-compiled.txt" "$work/PA_ReleaseMake_$t.log" ImportStep |
        sed "1s/.*/Require CertLink.ReleaseMake./" > "$work/LOC_ReleaseMake_$t.v"
      : > "$work/LOC_ReleaseMake_$t.log"
      if grep -q '^Locate ' "$work/LOC_ReleaseMake_$t.v"; then
        # shellcheck disable=SC2086
        (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full "LOC_ReleaseMake_$t.v" > "LOC_ReleaseMake_$t.log" 2>&1) ||
          { tail -20 "$work/LOC_ReleaseMake_$t.log"; echo "c4link: FAIL ReleaseMake.$tq: LOC_ReleaseMake_$t.v does not compile"; fails=$((fails + 1)); mk_ok=0; continue; }
      fi
      if python3 "$ca" "$work/trusted-compiled.txt" "$work/PA_ReleaseMake_$t.log" fail "$work/LOC_ReleaseMake_$t.log" > "$work/assumptions-mk-$t.txt" 2>&1; then
        echo "c4link: ok ReleaseMake.$tq, Qed ($(tail -1 "$work/ReleaseMake.time")), Print Assumptions in fail mode: $(head -1 "$work/assumptions-mk-$t.txt" | cut -c1-300)"
        n=$((n + 1))
      else cat "$work/assumptions-mk-$t.txt"; echo "c4link: FAIL ReleaseMake.$tq: assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); mk_ok=0; fi
    done
  else
    grep -B2 -A20 '^Error' "$work/ReleaseMake.log" | head -c 6000; echo "c4link: FAIL ReleaseMake.v ($(tail -1 "$work/ReleaseMake.time" 2>/dev/null))"; fails=$((fails + 1))
  fi
else
  echo "c4link: ReleaseMake.v not tried (C4_BRIDGE or LEAN_IMPORT not set)"
fi
# the rows: certify's table (entries.txt), each with its recorded line of rowgen/rows.txt
chk_ok='' nchk=0
if crows=$(python3 "$here/rowgen.py" rows 2> "$work/rows.err"); then
  echo "c4link: rows of certify's table (rowgen.py rows, audit/bridge/certify/entries.txt): $(echo $crows | wc -w): $crows"
else
  cat "$work/rows.err"; echo "c4link: FAIL rowgen.py rows: a row of audit/bridge/certify/entries.txt has no recorded line"; fails=$((fails + 1)); crows=''
fi
for M in $crows; do
  X=${M}Wrap
  [ -s "$here/rows/RowCClight_$M.v" ] || { echo "c4link: FAIL row $M: no params/rows/RowCClight_$M.v (rowgen.py gen $M writes it from its line of rowgen/rows.txt)"; fails=$((fails + 1)); continue; }
  for f in "$all/$X.vo" "$c4/Export$X.vo"; do [ -s "$f" ] || { echo "c4link: FAIL row $M: no $f"; fails=$((fails + 1)); continue 2; }; done
  echo "c4link: row $M: $all/$X.v sha256 $(sha256sum < "$all/$X.v" | cut -c1-16), $c4/Export$X.v sha256 $(sha256sum < "$c4/Export$X.v" | cut -c1-16)"
  cat > "$work/ExportEq_$M.v" <<EOV
(* Generated by audit/bridge/certify/params/check-c4link.sh. *)
From compcert Require Clight.
From LeanCodegenParams Require $X.
From Frontend Require Export$X.
(** The program of RowCClight_$M.clight_asm_eq is the release route's E at the row: c4.sh's
    [Compare$X.E] is [Export$X.prog] by its definition. *)
Theorem export_eq_$M : $X.prog = Frontend.Export$X.prog.
Proof. reflexivity. Qed.
Print Assumptions export_eq_$M.
EOV
  # shellcheck disable=SC2086
  if (cd "$work" && /usr/bin/time -o "ExportEq_$M.time" -f "%e s, MAXRSS %M KB" timeout "${CTIME:-600}" rocq compile -q $INC -R "$all" LeanCodegenParams -R "$c4" Frontend -R "$work" CertLink "ExportEq_$M.v" > "ExportEq_$M.log" 2>&1); then
    if python3 "$root/audit/bridge/scripts/check_assumptions.py" "$work/trusted-compiled.txt" "$work/ExportEq_$M.log" fail > "$work/assumptions-$M.txt" 2>&1; then
      echo "c4link: ok row $M: export_eq_$M, Qed ($(tail -1 "$work/ExportEq_$M.time")), Print Assumptions in fail mode: $(grep -cE '^[A-Za-z_][A-Za-z0-9_.]* :' "$work/ExportEq_$M.log") names: $(grep -E '^[A-Za-z_][A-Za-z0-9_.]* :|^Closed' "$work/ExportEq_$M.log" | sed 's/ :.*//' | tr '\n' ' ')"
      n=$((n + 1))
    else cat "$work/assumptions-$M.txt"; echo "c4link: FAIL row $M: assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); fi
  else
    grep -B2 -A20 '^Error' "$work/ExportEq_$M.log" | head -c 6000; echo "c4link: FAIL row $M: ExportEq_$M.v ($(tail -1 "$work/ExportEq_$M.time" 2>/dev/null))"; fails=$((fails + 1))
  fi
  # the release route's E itself: Compare<X>.E, which needs c4.sh's bridge and plugin to load
  cmp_ok=0
  if [ "$full" -eq 1 ] && [ -s "$c4/Compare$X.vo" ]; then
    cat > "$work/CompareEq_$M.v" <<EOV
(* Generated by audit/bridge/certify/params/check-c4link.sh. *)
From compcert Require Clight.
From LeanCodegenParams Require $X.
From Frontend Require Compare$X.
(** The program of RowCClight_$M.clight_asm_eq is the release route's E at the row, c4.sh's
    [Compare$X.E] (release.py: [Compiler.transf_clight_program Compare$X.E = OK tp]). *)
Theorem compare_eq_$M : $X.prog = Frontend.Compare$X.E.
Proof. reflexivity. Qed.
Print Assumptions compare_eq_$M.
EOV
    # shellcheck disable=SC2086
    if (cd "$work" && /usr/bin/time -o "CompareEq_$M.time" -f "%e s, MAXRSS %M KB" timeout "${CTIME:-600}" rocq compile -q $inc_full "CompareEq_$M.v" > "CompareEq_$M.log" 2>&1); then
      if python3 "$ca" "$work/trusted-compiled.txt" "$work/CompareEq_$M.log" fail > "$work/assumptions-cmp-$M.txt" 2>&1; then
        echo "c4link: ok row $M: compare_eq_$M, Qed ($(tail -1 "$work/CompareEq_$M.time")), Print Assumptions in fail mode: $(grep -cE '^[A-Za-z_][A-Za-z0-9_.]* :' "$work/CompareEq_$M.log") names: $(grep -E '^[A-Za-z_][A-Za-z0-9_.]* :|^Closed' "$work/CompareEq_$M.log" | sed 's/ :.*//' | tr '\n' ' ')"
        n=$((n + 1)) cmp_ok=1
      else cat "$work/assumptions-cmp-$M.txt"; echo "c4link: FAIL row $M: compare_eq assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); fi
    else
      grep -B2 -A20 '^Error' "$work/CompareEq_$M.log" | head -c 6000; echo "c4link: FAIL row $M: CompareEq_$M.v ($(tail -1 "$work/CompareEq_$M.time" 2>/dev/null))"; fails=$((fails + 1))
    fi
  elif [ "$full" -eq 1 ]; then
    echo "c4link: FAIL row $M: no $c4/Compare$X.vo (c4.sh writes it)"; fails=$((fails + 1))
  else
    echo "c4link: row $M: compare_eq not tried (C4_BRIDGE or LEAN_IMPORT not set)"
  fi
  # the release application at Make(Row): params/release/ReleaseRow_<M>.v, at the row's
  # Entry<rowid>.vo of c5.sh --table and compare_eq_<M>
  rel=$here/release/ReleaseRow_$M.v
  [ -f "$rel" ] || { echo "c4link: row $M: no release/ReleaseRow_$M.v (rowgen.py release-check above fails a certify row of rowgen/rows.txt without it)"; continue; }
  [ "$full" -eq 1 ] || { echo "c4link: row $M: release_row not tried (C4_BRIDGE or LEAN_IMPORT not set)"; continue; }
  ent=$(sed -n "s/^From Frontend Require FrontendEntry Compare$X \(Entry[A-Za-z0-9_]*\)\.\$/\1/p" "$rel")
  thm=$(sed -n 's/^Theorem \([A-Za-z0-9_]*_release_row\)$/\1/p' "$rel")
  { [ -n "$ent" ] && [ -n "$thm" ]; } || { echo "c4link: FAIL row $M: $rel names no Entry module or no <tag>_release_row"; fails=$((fails + 1)); continue; }
  [ -s "$c4/$ent.vo" ] || { echo "c4link: FAIL row $M: no $c4/$ent.vo (c5.sh --table writes it)"; fails=$((fails + 1)); continue; }
  [ "$cmp_ok" -eq 1 ] || { echo "c4link: FAIL row $M: $thm not compiled (compare_eq_$M failed)"; fails=$((fails + 1)); continue; }
  [ "$mk_ok" -eq 1 ] || { echo "c4link: FAIL row $M: $thm not compiled (ReleaseMake.v failed)"; fails=$((fails + 1)); continue; }
  cp "$rel" "$work/ReleaseRow_$M.v"
  # shellcheck disable=SC2086
  if (cd "$work" && /usr/bin/time -o "ReleaseRow_$M.time" -f "%e s, MAXRSS %M KB" timeout "${CTIME:-600}" rocq compile -q $inc_full "ReleaseRow_$M.v" > "ReleaseRow_$M.log" 2>&1); then
    python3 "$ca" --locate-queries "$work/trusted-compiled.txt" "$work/ReleaseRow_$M.log" ImportStep |
      sed "1s/.*/Require CertLink.ReleaseRow_$M./" > "$work/LOC_ReleaseRow_$M.v"
    : > "$work/LOC_ReleaseRow_$M.log"
    if grep -q '^Locate ' "$work/LOC_ReleaseRow_$M.v"; then
      # shellcheck disable=SC2086
      (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full "LOC_ReleaseRow_$M.v" > "LOC_ReleaseRow_$M.log" 2>&1) ||
        { tail -20 "$work/LOC_ReleaseRow_$M.log"; echo "c4link: FAIL row $M: LOC_ReleaseRow_$M.v does not compile"; fails=$((fails + 1)); continue; }
    fi
    if python3 "$ca" "$work/trusted-compiled.txt" "$work/ReleaseRow_$M.log" fail "$work/LOC_ReleaseRow_$M.log" > "$work/assumptions-rel-$M.txt" 2>&1; then
      echo "c4link: ok row $M: $thm, Qed ($(tail -1 "$work/ReleaseRow_$M.time")), Print Assumptions in fail mode: $(head -1 "$work/assumptions-rel-$M.txt" | cut -c1-300)"
      n=$((n + 1))
      rel_ok="$rel_ok $M:$thm" nrel=$((nrel + 1))
    else cat "$work/assumptions-rel-$M.txt"; echo "c4link: FAIL row $M: $thm assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); fi
    # The row's composed theorem <tag>_release_checked, its Print Assumptions in its own file
    thc=$(sed -n 's/^Theorem \([A-Za-z0-9_]*_release_checked\)$/\1/p' "$rel")
    [ -n "$thc" ] || { echo "c4link: FAIL row $M: $rel names no <tag>_release_checked"; fails=$((fails + 1)); continue; }
    q=PA_ReleaseRow_${M}_checked
    printf 'Require CertLink.ReleaseRow_%s.\nPrint Assumptions CertLink.ReleaseRow_%s.%s.\n' "$M" "$M" "$thc" > "$work/$q.v"
    # shellcheck disable=SC2086
    (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full "$q.v" > "$q.log" 2>&1) ||
      { tail -20 "$work/$q.log"; echo "c4link: FAIL row $M: $q.v does not compile"; fails=$((fails + 1)); continue; }
    python3 "$ca" --locate-queries "$work/trusted-compiled.txt" "$work/$q.log" ImportStep |
      sed "1s/.*/Require CertLink.ReleaseRow_$M./" > "$work/LOC_$q.v"
    : > "$work/LOC_$q.log"
    if grep -q '^Locate ' "$work/LOC_$q.v"; then
      # shellcheck disable=SC2086
      (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full "LOC_$q.v" > "LOC_$q.log" 2>&1) ||
        { tail -20 "$work/LOC_$q.log"; echo "c4link: FAIL row $M: LOC_$q.v does not compile"; fails=$((fails + 1)); continue; }
    fi
    if python3 "$ca" "$work/trusted-compiled.txt" "$work/$q.log" fail "$work/LOC_$q.log" > "$work/assumptions-chk-$M.txt" 2>&1; then
      echo "c4link: ok row $M: $thc (link 3 and W its only open premises), Print Assumptions in fail mode: $(head -1 "$work/assumptions-chk-$M.txt" | cut -c1-300)"
      n=$((n + 1))
      chk_ok="$chk_ok $M:$thc" nchk=$((nchk + 1))
    else cat "$work/assumptions-chk-$M.txt"; echo "c4link: FAIL row $M: $thc assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); fi
  else
    grep -B2 -A20 '^Error' "$work/ReleaseRow_$M.log" | head -c 6000; echo "c4link: FAIL row $M: ReleaseRow_$M.v ($(tail -1 "$work/ReleaseRow_$M.time" 2>/dev/null))"; fails=$((fails + 1))
  fi
done
wit=$here/release/Witness.v
if [ "$full" -eq 1 ] && [ -f "$wit" ]; then
  cp "$wit" "$work/Witness.v"
  # shellcheck disable=SC2086
  if (cd "$work" && /usr/bin/time -o Witness.time -f "%e s, MAXRSS %M KB" timeout "${CTIME:-600}" rocq compile -q $inc_full Witness.v > Witness.log 2>&1); then
    nw=0 wfail=0
    for t in $(sed -n 's/^Check (ReleaseRow_\([A-Za-z0-9_]*\)\.\([A-Za-z0-9_]*_release_row\) :$/\1:\2/p' "$wit"); do
      M=${t%%:*} thm=${t#*:}
      case " $rel_ok " in
        *" $M:$thm "*) ;;
        *) echo "c4link: FAIL row $M: Witness.v checks ReleaseRow_$M.$thm, which is not a release row that passed above"; wfail=$((wfail + 1)); continue ;;
      esac
      grep -q "^Check (ReleaseRow_$M\.RA\.link2_at :\$" "$wit" &&
        grep -q "^  Endpoint_$M\.RowC\.Compiler\.transf_clight_program Frontend\.Compare${M}Wrap\.E = OK RowVal_$M\.asm13)\.\$" "$wit" ||
        { echo "c4link: FAIL row $M: Witness.v lacks the row's RA.link2_at or RowC equation Check"; wfail=$((wfail + 1)); continue; }
      thc=$(sed -n "s/^Check (ReleaseRow_$M\.\([A-Za-z0-9_]*_release_checked\) :\$/\1/p" "$wit")
      case " $chk_ok " in
        *" $M:$thc "*) ;;
        *) echo "c4link: FAIL row $M: Witness.v's release_checked Check (${thc:-none}) is not a theorem whose Print Assumptions passed above"; wfail=$((wfail + 1)); continue ;;
      esac
      echo "c4link: ok row $M: Witness.v, $thm at RowVal_$M.asm13 (its Print Assumptions above), with link 2 ReleaseRow_$M.RA.link2_at, RowC.Compiler.transf_clight_program Compare${M}Wrap.E = OK asm13 and $thc at their types"
      nw=$((nw + 1))
    done
    nh=$(grep -c '^(\*\* row ' "$wit")
    if [ "$wfail" -eq 0 ] && [ "$nw" -eq "$nrel" ] && [ "$nw" -eq "$nchk" ] && [ "$nw" -eq "$nh" ] && [ "$nw" -eq "$(echo $crows | wc -w)" ]; then
      echo "c4link: ok Witness.v: $nw row(s), $(grep -c '^Check (' "$wit") Checks ($(tail -1 "$work/Witness.time")), each row's <tag>_release_row and <tag>_release_checked the theorems of its ReleaseRow_<M>.v above; CompCert's own equation OPEN, not used"
    else
      echo "c4link: FAIL Witness.v: $nw row(s) checked of $nh, $(echo $crows | wc -w) row(s) of certify's table, $nrel release row(s) and $nchk release_checked passed, $wfail failure(s)"; fails=$((fails + 1))
    fi
  else
    grep -B2 -A20 '^Error' "$work/Witness.log" | head -c 6000; echo "c4link: FAIL Witness.v ($(tail -1 "$work/Witness.time" 2>/dev/null))"; fails=$((fails + 1))
  fi
elif [ "$full" -eq 1 ]; then
  echo "c4link: FAIL no params/release/Witness.v"; fails=$((fails + 1))
fi
# LINK 3 AT
# THE IMPORTED CHECK.  With the import of release/BoxProbe.lean's closure over this bridge
# ($C4_BOX/BoxImport.vo, default build/bridge/certify/box/rocq, params/box-export.sh: Lean's
# BridgeGeneralEntry.Entry.check_sound and Entry.check, every entry and certificate of the fragment
# form, EntryCheck.Calls.check_sound and Calls.check, every entry and certificate of the calls form
#, and the rows' entry certificates, ONE import), each row's params/release/ReleaseBox_<M>.v
# whose release_checked passed above (rowgen.py's render_box: the row's <tag>_release, its
# <tag>_release_checked at the imported check of the form of its certificate, that form's imported
# soundness theorem, the row's imported certificate and h by rowgen.py's BOX_REDUCTION, with no Box
# premise), in fail mode, with the Print Assumptions of each <tag>_release against
# trusted-compiled.txt: Box N of the table.
nbox=0 ncrows=$(echo $crows | wc -w)
box_dir=${C4_BOX:-$root/build/bridge/certify/box/rocq}
boxrows=$(python3 "$here/rowgen.py" box-rows)
nobox=$(echo "$boxrows" | awk '$2 == "none" {print $1}' | tr '\n' ' ')
# One report line for EVERY ReleaseBox_<M>.v, compiled or not;
# the form is box-rows' (fragment or calls)
boxform() { echo "$boxrows" | awk -v m="$1" '$1 == m {print $3}'; }
if [ "$full" -eq 1 ] && [ -s "$box_dir/BoxImport.vo" ]; then
  box_dir=$(cd "$box_dir" && pwd -P)
  # the compile phase: every row whose release_checked passed above, C4_BOX_JOBS files at a time
  # (default 1; the rows are independent), each under timeout CTIME; then the check phase row by row
  boxq='' boxskip=''
  for f in "$here"/release/ReleaseBox_*.v; do
    [ -e "$f" ] || continue
    M=$(basename "$f" .v); M=${M#ReleaseBox_}
    # C4_BOX_ROWS (one concrete row first): only these rows
    # are compiled; every other ReleaseBox row is listed as not tried (no FAIL, no count)
    if [ -n "${C4_BOX_ROWS:-}" ]; then
      case " $C4_BOX_ROWS " in *" $M "*) ;; *) boxskip="$boxskip $M"
        echo "c4link: Box row $M ($(boxform "$M") form): skipped: not in C4_BOX_ROWS ($C4_BOX_ROWS); ReleaseBox_$M.v not compiled"; continue ;; esac
    fi
    case " $chk_ok " in
      *" $M:"*) ;;
      *) echo "c4link: FAIL row $M: ReleaseBox_$M.v not compiled (the row's release_checked did not pass above)"; fails=$((fails + 1)); continue ;;
    esac
    sed -n 's/^Theorem \([A-Za-z0-9_]*_release\) (W : Archi.win64 = false) :$/\1/p' "$f" | grep -q . ||
      { echo "c4link: FAIL row $M: ReleaseBox_$M.v states no <tag>_release (W : Archi.win64 = false)"; fails=$((fails + 1)); continue; }
    cp "$f" "$work/ReleaseBox_$M.v"; rm -f "$work/ReleaseBox_$M.rc"; boxq="$boxq $M"
  done
  # shellcheck disable=SC2086
  [ -z "$boxq" ] || printf '%s\n' $boxq | (cd "$work" && xargs -P "${C4_BOX_JOBS:-1}" -I{} sh -c \
    '/usr/bin/time -o "ReleaseBox_$1.time" -f "%e s, MAXRSS %M KB" timeout "$2" rocq compile -q $3 -R "$4" CertBox "ReleaseBox_$1.v" > "ReleaseBox_$1.log" 2>&1; echo $? > "ReleaseBox_$1.rc"' \
    sh {} "${CTIME:-600}" "$inc_full" "$box_dir")
  for M in $boxq; do
    f=$here/release/ReleaseBox_$M.v
    thm=$(sed -n 's/^Theorem \([A-Za-z0-9_]*_release\) (W : Archi.win64 = false) :$/\1/p' "$f")
    rc=$(cat "$work/ReleaseBox_$M.rc" 2>/dev/null || echo none)
    if [ "$rc" != 0 ]; then
      why="exit $rc"; [ "$rc" = 124 ] && why="timeout ${CTIME:-600} s"
      grep -B2 -A20 '^Error' "$work/ReleaseBox_$M.log" | head -c 6000
      echo "c4link: FAIL row $M: ReleaseBox_$M.v ($why; $(tail -1 "$work/ReleaseBox_$M.time" 2>/dev/null))"; fails=$((fails + 1)); continue
    fi
    python3 "$ca" --locate-queries "$work/trusted-compiled.txt" "$work/ReleaseBox_$M.log" ImportStep |
      sed "1s/.*/Require CertLink.ReleaseBox_$M./" > "$work/LOC_ReleaseBox_$M.v"
    : > "$work/LOC_ReleaseBox_$M.log"
    if grep -q '^Locate ' "$work/LOC_ReleaseBox_$M.v"; then
      # shellcheck disable=SC2086
      (cd "$work" && timeout "${CTIME:-600}" rocq compile -q $inc_full -R "$box_dir" CertBox "LOC_ReleaseBox_$M.v" > "LOC_ReleaseBox_$M.log" 2>&1) ||
        { tail -20 "$work/LOC_ReleaseBox_$M.log"; echo "c4link: FAIL row $M: LOC_ReleaseBox_$M.v does not compile"; fails=$((fails + 1)); continue; }
    fi
    if python3 "$ca" "$work/trusted-compiled.txt" "$work/ReleaseBox_$M.log" fail "$work/LOC_ReleaseBox_$M.log" > "$work/assumptions-box-$M.txt" 2>&1; then
      echo "c4link: ok row $M: $thm, no Box premise, Qed ($(tail -1 "$work/ReleaseBox_$M.time")), Print Assumptions in fail mode: $(head -1 "$work/assumptions-box-$M.txt" | cut -c1-300)"
      n=$((n + 1)) nbox=$((nbox + 1))
    else cat "$work/assumptions-box-$M.txt"; echo "c4link: FAIL row $M: $thm: assumptions not in trusted-compiled.txt"; fails=$((fails + 1)); fi
  done
  echo "c4link: Box $nbox of $ncrows (rows whose release theorem has no Box premise, from the imported Entry.check_sound or EntryCheck.Calls.check_sound; without an entry certificate: ${nobox:-none}; not tried (C4_BOX_ROWS):${boxskip:- none})"
else
  # Without the import (or outside compose's mode) no ReleaseBox
  # file is compiled, and each one is named with the reason
  if [ -s "$box_dir/BoxImport.vo" ]; then why="not in compose's mode (C4_BRIDGE and LEAN_IMPORT unset)"
  else why="BoxImport absent (no $box_dir/BoxImport.vo)"; fi
  nbs=0
  for f in "$here"/release/ReleaseBox_*.v; do
    [ -e "$f" ] || continue
    M=$(basename "$f" .v); M=${M#ReleaseBox_}
    echo "c4link: Box row $M ($(boxform "$M") form): skipped: $why; ReleaseBox_$M.v not compiled"
    nbs=$((nbs + 1))
  done
  echo "c4link: Box 0 of $ncrows: $nbs ReleaseBox_<M>.v skipped: $why (params/box-export.sh's import of the closure of both soundness theorems and the rows' certificates over this bridge; without an entry certificate: ${nobox:-none})"
fi
[ "$n" -gt 0 ] || [ "$fails" -gt 0 ] || { echo "c4link: FAIL no row with RowCClight_<M>.v"; fails=1; }
if [ "$fails" -eq 0 ]; then echo "c4link: ok, $n theorem(s) (ReleaseMake: entry_compiled_by, entry_compiled_make_at_stock, ReleaseAtStock.link2_at, ReleaseAtStock.release_at, ReleaseAtStock.release_checked; at the $(echo $crows | wc -w) row(s) of certify's table: export_eq_<M>, compare_eq_<M>, <tag>_release_row and <tag>_release_checked, each ReleaseAt's instance at the row; Witness.v: <tag>_release_row at asm13 with RA.link2_at, RowC's equation and <tag>_release_checked, Checks; ReleaseBox: $nbox row(s)' <tag>_release with no Box premise), each Qed in fail mode"; exit 0; fi
echo "c4link: FAILED, $fails failures"; exit 1
