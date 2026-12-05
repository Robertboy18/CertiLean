#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# audit/bridge/certify/params/check-asmbridge.sh TREE WORK PINNED INCLUDE
# (IterUnfold.v, measure/*.v and Row3_M.v): the
# gate stage of the ABI bridge, the row endpoint files, the row's compilation equations and the
# measurement drivers, in fail mode.
#   TREE     the stock CompCert 3.18 tree with its built .vo files (compose's COMPCERT_TREE)
#   WORK     a new work dir (removed first)
#   PINNED   the pinned export dirs, PINNED/<X>/export (compose: build/frontend/asm/pinned, which
#            audit/bridge/frontend/diff-asm.sh writes in the C0 wrappers block)
#   INCLUDE  the toolchain's lean include tree of the pinned compilations (compose:
#            build/frontend/include); audit/fixtures/compcert-include is added before it
# Environment: CERT_TREE (required, the source of chunks 2-7
# and of the row's recording ccomp), CCOMP_CERT (run-row.sh's), LEAN_IMPORT (recorded in the
# header only: no file of this stage loads the plugin), JOBS (default 4), CTIME (per file, 1800 s),
# HELPER_EXPORTS (compose: build/helper-exports): the export dir of a row <M> whose <M>Wrap is not in
# PINNED but is one of helper_exports.sh's (the row WrapOf: WrapOfWrap.c, WrapOfWrap.s and
# ExportWrapOfWrap.v, helper_exports.sh's pinned flags).
# Steps, the log's lines prefixed "asmbridge:":
#   0. the revisions: the repository's HEAD, TREE and CERT_TREE with the sha256 of driver/Compiler.v
#      (both must equal clightat.py's PIN, the 3.18 file), the plugin path of LEAN_IMPORT and its git
#      HEAD, rocq --version, ccomp-cert's sha256.
#   1. the generated files: CompCertP1.v from TREE and CompCertP2-7.v from CERT_TREE by functorize.py
#      gen, TKildall.v and TUnionFind.v by functorize.py transparent, ClightAt.v by clightat.py gen
#      (COMPCERT_TREE=TREE) and its clightat.py check against TREE and CERT_TREE; rowgen.py check:
#      every generated file of rows/ is, byte for byte, rowgen.py's output from rowgen/*.v.in at
#      its row's line of rowgen/rows.txt.
#   2. each row M of rows/*.v (the part of the file name after its first "_"; X = <M>Wrap): a cp -a
#      of CERT_TREE edited by record-params.py, run-row.sh (the recording ccomp, the byte-for-byte
#      cmp with ccomp-cert and with PINNED/<X>/export, the 22 values closed), then the record's
#      Rocq modules (Recorded_M.v, the same file as run-row.sh's; Oracles_M.v; OraclesLTL_M.v), and
#      Row1_M.v, Row2_M.v and Row3_M.v by functorize.py row; X.v is PINNED's; at a row of
#      rowgen/rows.txt, rowgen.py check-rec: the table's line is the one the record gives.
#   3. rocq compile in dependency order (the "From LeanCodegenParams Require" lines), make -k -j JOBS,
#      of ClightAt.v, AsmBridge.v, IterUnfold.v, every rows/*.v, every measure/*.v (the measurement
#      drivers, each with the log it ran green in) and every file they need, chunks 1-7
#      included; each file's time and MAXRSS; any error fails the stage.
#   4. Print Assumptions, one file each, of every Theorem/Lemma/Corollary of AsmBridge.v (a functor
#      theorem at the instance StockBridge; a Print Assumptions of a functor field fails), of every
#      IterUnfold.v, rows/*.v and measure/*.v file and of each AsmBridge instance in them (RowAB),
#      checked by
#      audit/bridge/scripts/check_assumptions.py in fail mode against trusted-compiled.txt (the cat
#      of compose/trusted-assumptions.txt and frontend/compiler-statement.txt);
#      row_endpoint_holds and RowAgree_self_consistent also may not use a CompCert computational
#      Parameter of compiler-statement.txt or Compopts.debug.  The list must contain
#      AsmBridge.StockBridge.asm_step_eq, AsmBridge.StockBridge.stock_correct,
#      AsmBridge.asm_step_eq_at_stock, AsmBridge.stock_correct_at_stock and, at each row,
#      EndpointProof_M.stock_endpoint_at_row_holds, Endpoint_M.RowAB.asm_step_eq and
#      Endpoint_M.RowAB.stock_correct; at a row with rows/RowCClight_M.v also RowCRtl_M.prefixC13_eq,
#      RowCRtl_M.transf_rtl_program_C_eq, RowCClight_M.clight_asm_eq, RowCClight_M.row_release_C and
#      RowCClight_M.row_release_C_at_false (one set of row files at one
#      instance, Endpoint_M.RowC; RowRtl_M.prefix13_eq and rtl_asm_eq, at RowAll_M's RP, deleted;
#      RowCClight_M.link_simpl and RowCClight_M.link_select, the deleted
#      RowCLink_Certify2_classify's links to Row1's RowP1 and Row2's RowP2, word for word at RowC;
#      its other five, RowCClight_M.link_rtlgen, link_tailcall, link_inlining,
#      link_linearize and link_stacking, word for word at RowC and RP, restored in RowCClight_M.v).
#   5. the negative controls: a file with an unlisted Axiom, and a copy of step 4's log of
#      AsmBridge.stock_correct_at_stock with one extra axiom line, must both be rejected.
# The last line is "asmbridge: ok, ..." (exit 0) or "asmbridge: FAILED ..." (exit 1).
#
# check-asmbridge.sh logs WORK: step 4's check alone, of WORK/pa-list.txt (one "NAME NOPARAM" line
# each, NAME qualified below LeanCodegenParams, NOPARAM 1 or 0), WORK/must.txt (the names that must
# be listed), WORK/trusted-compiled.txt and WORK/log/PA_<NAME with "." as "_">.log; exit 1 on any
# unlisted assumption, a Parameter in a NOPARAM log, a missing log or a missing must name
# (certify/tests/check_asmbridge.py).
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
self=$here/check-asmbridge.sh
ca=$root/audit/bridge/scripts/check_assumptions.py
say() { echo "asmbridge: $*"; }

params_re() {
  echo "^($(awk '/computational Parameter/ && !/^#/ {gsub(/\./, "\\."); printf "%s|", $1}' "$root/audit/bridge/frontend/compiler-statement.txt")Compopts\\.debug) :"
}

check_pas() {  # check_pas WORK: prints one line per name; returns the number of failures
  local w=$1 re n np key log bad=0 count=0 names
  re=$(params_re)
  [ -s "$w/pa-list.txt" ] || { say "FAIL no names in $w/pa-list.txt"; return 1; }
  while read -r n; do
    [ -z "$n" ] && continue
    grep -q "^$n " "$w/pa-list.txt" || { say "FAIL $n: not in the Print Assumptions list"; bad=$((bad + 1)); }
  done < "$w/must.txt"
  while read -r n np; do
    [ -z "$n" ] && continue
    count=$((count + 1))
    key=$(echo "$n" | tr . _)
    log=$w/log/PA_$key.log
    if [ ! -s "$log" ]; then say "FAIL PA $n: no log $log"; bad=$((bad + 1)); continue; fi
    if [ "$(grep -c '^Closed under the global context\|^Axioms:' "$log")" -ne 1 ]; then
      cat "$log"; say "FAIL PA $n: not one Print Assumptions block"; bad=$((bad + 1)); continue
    fi
    if [ "$np" = 1 ] && grep -Eq "$re" "$log"; then
      grep -E "$re" "$log"; say "FAIL PA $n: a CompCert computational Parameter"; bad=$((bad + 1)); continue
    fi
    if python3 "$ca" "$w/trusted-compiled.txt" "$log" fail > "$w/log/assumptions-$key.txt" 2>&1; then
      names=$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* :|^Closed' "$log" | sed 's/ :.*//' | tr '\n' ' ')
      say "PA ok $n [trusted-compiled.txt$( [ "$np" = 1 ] && echo ', no Parameter')]: $(grep -cE '^[A-Za-z_][A-Za-z0-9_.]* :' "$log") names: $names"
    else
      cat "$w/log/assumptions-$key.txt"; say "FAIL PA $n: assumptions not in trusted-compiled.txt"; bad=$((bad + 1))
    fi
  done < "$w/pa-list.txt"
  say "Print Assumptions: $count names, $bad failures"
  return "$bad"
}

case ${1:-} in
logs)
  [ $# -eq 2 ] || { echo "usage: check-asmbridge.sh logs WORK" >&2; exit 2; }
  check_pas "$2" && exit 0
  exit 1 ;;
comp)  # comp FILE, in the current directory (make's recipe)
  f=$2; b=${f%.v}
  # shellcheck disable=SC2086
  if /usr/bin/time -o "log/$b.time" -f "%e s, MAXRSS %M KB" timeout "${CTIME:-1800}" rocq compile -q $INC -R . LeanCodegenParams "$f" > "log/$b.log" 2>&1; then
    say "OK $f ($(tail -1 "log/$b.time"))"; exit 0
  fi
  grep -v '^\[deprecated\|^Warning\|^Use \|^auto using' "log/$b.log" | grep -B2 -A12 '^Error' | head -c 6000
  tail -3 "log/$b.log"
  say "FAIL $f ($(tail -1 "log/$b.time" 2>/dev/null))"; exit 1 ;;
pa)  # pa NAME, in the current directory
  n=$2; key=$(echo "$n" | tr . _); mod=${n%%.*}
  printf 'From LeanCodegenParams Require %s.\nPrint Assumptions LeanCodegenParams.%s.\n' "$mod" "$n" > "PA_$key.v"
  # shellcheck disable=SC2086
  timeout 900 rocq compile -q $INC -R . LeanCodegenParams "PA_$key.v" > "log/PA_$key.log" 2>&1 ||
    { cat "log/PA_$key.log"; say "FAIL PA compile $n"; exit 1; }
  exit 0 ;;
esac

[ $# -eq 4 ] || { echo "usage: check-asmbridge.sh TREE WORK PINNED INCLUDE | logs WORK" >&2; exit 2; }
T0=$(date +%s)
tree=$(cd "$1" && pwd -P) || exit 2
case $2 in /*) work=$2 ;; *) work=$PWD/$2 ;; esac
pinned=$(cd "$3" && pwd -P) || exit 2
include=$(cd "$4" && pwd -P) || exit 2
cert=$(cd "${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}" && pwd -P) || exit 2
ccomp=${CCOMP_CERT:-$cert/bin/ccomp-cert}
jobs=${JOBS:-4}
case $work in /|"$root"|"$root/") echo "check-asmbridge.sh: refusing WORK=$work" >&2; exit 2 ;; esac
rm -rf "$work"; mkdir -p "$work/all/log" "$work/checks" || exit 2
fails=0
fail() { say "FAIL $*"; fails=$((fails + 1)); }
step() { say "==== step $1, $(( $(date +%s) - T0 )) s"; }

# ---- step 0: the revisions ----
step 0
say "repository: $root, HEAD $(git -C "$root" rev-parse HEAD 2>/dev/null || echo '(not a git tree)'), $(git -C "$root" status --porcelain --untracked-files=no 2>/dev/null | wc -l) changed tracked files"
pin=$(python3 -c 'import sys; sys.path.insert(0, sys.argv[1]); import clightat; print(clightat.PIN)' "$here") || { fail "clightat.PIN"; pin=none; }
for t in "TREE $tree" "CERT_TREE $cert"; do
  set -- $t
  d=$(sha256sum < "$2/driver/Compiler.v" | cut -d' ' -f1)
  say "$1: $2 ($(git -C "$2" rev-parse HEAD 2>/dev/null | sed 's/^/git HEAD /' || true)$(git -C "$2" rev-parse HEAD > /dev/null 2>&1 || echo 'not a git tree')), driver/Compiler.v sha256 $d, clightat.py PIN $pin"
  [ "$d" = "$pin" ] || fail "$1's driver/Compiler.v is not the pinned 3.18 file"
done
if [ -n "${LEAN_IMPORT:-}" ]; then
  for pl in $(echo "$LEAN_IMPORT" | tr ':' ' '); do
    say "plugin (LEAN_IMPORT): $pl, $(git -C "$pl" rev-parse HEAD 2>/dev/null | sed 's/^/git HEAD /' || true)$(git -C "$pl" rev-parse --show-toplevel 2>/dev/null | sed 's/^/ of the git tree /' || true)$(git -C "$pl" rev-parse HEAD > /dev/null 2>&1 || echo 'not a git tree') (recorded only: no file of this stage loads it)"
  done
else
  say "plugin (LEAN_IMPORT): unset (recorded only: no file of this stage loads it)"
fi
say "rocq: $(rocq --version 2>&1 | head -1)"
say "ccomp-cert: $ccomp, sha256 $(sha256sum < "$ccomp" | cut -c1-64)"
cat "$root/audit/bridge/compose/trusted-assumptions.txt" "$root/audit/bridge/frontend/compiler-statement.txt" > "$work/trusted-compiled.txt"
INC="-R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do INC="$INC -R $tree/$d compcert.$d"; done
export INC CTIME="${CTIME:-1800}"

# ---- step 1: the generated files (in the background) and step 2: the rows ----
step 1
cd "$work/all" || exit 2
cp "$here"/*.v "$here"/rows/*.v "$here"/measure/*.v . || { fail "copies"; exit 1; }
rows=$(cd "$here/rows" && ls *.v | sed 's/^[^_]*_//; s/\.v$//' | sort -u)
[ -n "$rows" ] || fail "no rows/*.v"
for c in 1 2 3 4 5 6 7; do
  src=$cert; [ $c = 1 ] && src=$tree
  ( s=$(date +%s)
    if python3 "$here/functorize.py" gen "$src" $c CompCertP$c.v > "$work/checks/gen$c.log" 2>&1 && [ -s CompCertP$c.v ]; then
      say "gen $c from $src ($(( $(date +%s) - s )) s): $(tail -1 "$work/checks/gen$c.log" | cut -c1-200)"
    else tail -20 "$work/checks/gen$c.log"; say "FAIL gen $c"; : > "$work/checks/gen$c.fail"; fi ) > "$work/checks/gen$c.out" 2>&1 &
done
python3 "$here/functorize.py" transparent "$cert" . > "$work/checks/transparent.log" 2>&1 && say "transparent: $(tr '\n' ' ' < "$work/checks/transparent.log" | cut -c1-300)" ||
  { cat "$work/checks/transparent.log"; fail "functorize.py transparent"; }
if COMPCERT_TREE=$tree python3 "$here/clightat.py" gen ClightAt.v > "$work/checks/clightat-gen.log" 2>&1; then
  say "clightat gen (COMPCERT_TREE=$tree): $(tr '\n' ' ' < "$work/checks/clightat-gen.log" | cut -c1-300)"
else cat "$work/checks/clightat-gen.log"; fail "clightat.py gen"; fi
for t in "TREE $tree" "CERT_TREE $cert"; do
  set -- $t
  python3 "$here/clightat.py" check "$2" ClightAt.v > "$work/checks/clightat-check-$1.log" 2>&1 && say "clightat check ($1): $(tail -1 "$work/checks/clightat-check-$1.log" | cut -c1-200)" ||
    { cat "$work/checks/clightat-check-$1.log"; fail "clightat.py check $1"; }
done
python3 "$here/rowgen.py" check > "$work/checks/rowgen.log" 2>&1 && say "$(tail -1 "$work/checks/rowgen.log")" ||
  { cat "$work/checks/rowgen.log"; fail "rowgen.py check: a generated file of rows/ is not the generator's output"; }
step 2
for M in $rows; do
  X=${M}Wrap
  s=$(date +%s)
  pdir=$pinned/$X/export
  if [ ! -s "$pdir/$X.v" ] && [ -n "${HELPER_EXPORTS:-}" ] && [ -s "$HELPER_EXPORTS/Export$X.v" ]; then
    # a row that is not a pinned compilation: helper_exports.sh's (compose: build/helper-exports, its
    # <X>.c, the .c files <X>.c includes, <X>.s and Export<X>.v), the export named <X>.v and line 2's
    # -export-clight name the same (run-row.sh step 3 compares the .s but line 2, and the export
    # names its source file only)
    pdir=$work/pin/$X/export
    mkdir -p "$pdir" && cp "$HELPER_EXPORTS"/*.c "$pdir/" && cp "$HELPER_EXPORTS/Export$X.v" "$pdir/$X.v" &&
      sed "2s/ -export-clight Export$X\.v / -export-clight $X.v /" "$HELPER_EXPORTS/$X.s" > "$pdir/$X.s" ||
      { fail "row $M: the export dir from $HELPER_EXPORTS"; continue; }
    say "row $M: not a pinned compilation; helper_exports.sh's ($HELPER_EXPORTS), line 2: $(sed -n 2p "$pdir/$X.s" | sed 's/ -I [^ ]*//g' | cut -c1-200)"
  fi
  [ -s "$pdir/$X.v" ] || { fail "row $M: no pinned export $pdir/$X.v"; continue; }
  say "row $M: pinned export $pdir: $(cd "$pdir" && for g in $X.c $X.s $X.v; do printf '%s %s ' "$g" "$(sha256sum < "$g" | cut -c1-16)"; done)"
  cp -a "$cert" "$work/tree-$M" && python3 "$here/record-params.py" "$work/tree-$M" > "$work/checks/record-params-edit-$M.log" 2>&1 ||
    { cat "$work/checks/record-params-edit-$M.log"; fail "row $M: record-params.py edit"; continue; }
  if COMPCERT_TREE=$tree CCOMP_CERT=$ccomp MAKE_JOBS=$jobs sh "$here/run-row.sh" "$work/tree-$M" "$pdir" "$work/row-$M" "$M" \
      -I "$root/audit/fixtures/compcert-include" -I "$include" > "$work/checks/run-row-$M.log" 2>&1; then
    grep '^run-row:' "$work/checks/run-row-$M.log" | cut -c1-240 | sed 's/^/asmbridge: /'
  else tail -30 "$work/checks/run-row-$M.log"; fail "row $M: run-row.sh"; fi
  rm -rf "$work/tree-$M"
  rec=$work/row-$M/rec.txt  # its base name rec.txt is in the header of each generated file, as in run-row.sh's
  if [ -s "$rec" ]; then
    cp "$pdir/$X.v" . || fail "row $M: copy of $X.v"
    python3 "$here/record-params.py" rocq "$rec" "$M" > "Recorded_$M.v" || fail "row $M: record-params.py rocq"
    cmp -s "Recorded_$M.v" "$work/row-$M/rocq/Recorded_$M.v" && say "row $M: Recorded_$M.v = run-row.sh's (its 22 values closed there)" || fail "row $M: Recorded_$M.v differs from run-row.sh's"
    python3 "$here/record-params.py" oracles "$rec" "$M" rtlgen > "Oracles_$M.v" || fail "row $M: oracles rtlgen"
    python3 "$here/record-params.py" oracles "$rec" "$M" ltl > "OraclesLTL_$M.v" || fail "row $M: oracles ltl"
    python3 "$here/functorize.py" row 1 "$M" "$X" > "Row1_$M.v" || fail "row $M: functorize.py row 1"
    python3 "$here/functorize.py" row 2 "$M" "$X" "$rec" > "Row2_$M.v" || fail "row $M: functorize.py row 2"
    python3 "$here/functorize.py" row 3 "$M" "$X" > "Row3_$M.v" || fail "row $M: functorize.py row 3"
    if grep -q "^$M " "$here/rowgen/rows.txt"; then
      if python3 "$here/rowgen.py" check-rec "$M" "$rec" > "$work/checks/rowgen-rec-$M.log" 2>&1; then say "$(cat "$work/checks/rowgen-rec-$M.log")"
      else cat "$work/checks/rowgen-rec-$M.log"; fail "row $M: its line of rowgen/rows.txt is not the record's"; fi
    fi
  else fail "row $M: no record"; fi
  say "row $M: $(( $(date +%s) - s )) s"
done
wait
cat "$work"/checks/gen?.out
ls "$work"/checks/gen?.fail > /dev/null 2>&1 && fail "a chunk's gen"

# ---- step 3: rocq compile in dependency order ----
step 3
targets="ClightAt.vo AsmBridge.vo CompCertP1.vo CompCertP2.vo CompCertP3.vo CompCertP4.vo CompCertP5.vo CompCertP6.vo CompCertP7.vo IterUnfold.vo $(cd "$here/rows" && ls *.v | sed 's/\.v$/.vo/' | tr '\n' ' ')$(cd "$here/measure" && ls *.v | sed 's/\.v$/.vo/' | tr '\n' ' ')"
python3 - "$self" $targets > Makefile.asmbridge <<'PY' || fail "the dependency Makefile"
import os, re, sys
self, targets = sys.argv[1], sys.argv[2:]
req = re.compile(r"From\s+LeanCodegenParams\s+Require\s+(?:(?:Import|Export)\s+)?(.*?)\.(?=\s|$)", re.S)
deps, todo, missing = {}, [t[:-3] for t in targets], []
while todo:
    m = todo.pop()
    if m in deps:
        continue
    if not os.path.exists(m + ".v"):
        missing.append(m); deps[m] = []; continue
    text = re.sub(r"\(\*.*?\*\)", " ", open(m + ".v").read(), flags=re.S)
    deps[m] = sorted({n for g in req.findall(text) for n in g.split()})
    todo.extend(deps[m])
if missing:
    sys.exit("missing: " + " ".join(missing))
print("all: " + " ".join(targets))
for m in sorted(deps):
    print(f"{m}.vo: {m}.v " + " ".join(d + ".vo" for d in deps[m]))
    print(f"\t@bash {self} comp {m}.v")
PY
say "compile set ($(grep -c '^[A-Za-z0-9_]*\.vo:' Makefile.asmbridge) files): $(grep -o '^[A-Za-z0-9_]*\.vo:' Makefile.asmbridge | tr -d ':' | sed 's/\.vo$//' | tr '\n' ' ')"
s=$(date +%s)
make -k -j"$jobs" -f Makefile.asmbridge all > "$work/checks/make.log" 2>&1; rc=$?
grep -v '^make' "$work/checks/make.log" | head -c 20000
say "make: exit $rc, $(( $(date +%s) - s )) s"
[ $rc -eq 0 ] || fail "rocq compile (make exit $rc)"
for t in $targets; do [ -s "$t" ] || fail "not compiled: ${t%.vo}.v"; done
grep -nE '(^|[^A-Za-z_])(Admitted|admit)([^A-Za-z_]|$)' "$here"/AsmBridge.v "$here"/IterUnfold.v "$here"/rows/*.v "$here"/measure/*.v && fail "Admitted or admit in a committed file"

# ---- step 4: Print Assumptions ----
step 4
python3 - AsmBridge.v IterUnfold.v $(cd "$here/rows" && ls *.v) $(cd "$here/measure" && ls *.v) > "$work/pa-list.txt" <<'PY' || fail "the Print Assumptions list"
import re, sys
thm = re.compile(r"^(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s+([A-Za-z0-9_']+)")
functor_thms = {}
out = []
for f in sys.argv[1:]:
    mod, stack, insts = f[:-2], [], []
    text = re.sub(r"\(\*.*?\*\)", lambda m: "\n" * m.group(0).count("\n"), open(f).read(), flags=re.S)
    for line in text.splitlines():
        m = re.match(r"^\s*Module\s+(?!Type\b)(\w+)\s*(\(|\.|:=)\s*(.*)", line)
        if m:
            if m.group(2) == "(":
                stack.append(("F", m.group(1)))
            elif m.group(2) == ".":
                stack.append(("M", m.group(1)))
            else:
                g = re.match(r"(?:AsmBridge\.)?AsmBridge\s+\w+\s*\.", m.group(3))
                if g:
                    insts.append(m.group(1))
            continue
        m = re.match(r"^\s*Section\s+(\w+)", line)
        if m:
            stack.append(("S", m.group(1))); continue
        m = re.match(r"^\s*End\s+(\w+)\s*\.", line)
        if m and stack and stack[-1][1] == m.group(1):
            stack.pop(); continue
        m = thm.match(line.strip())
        if m:
            kinds = [k for k, _ in stack]
            if "F" in kinds:
                functor_thms.setdefault(mod, []).append(m.group(1))
            else:
                out.append(".".join([mod] + [n for k, n in stack if k == "M"] + [m.group(1)]))
    for i in insts:
        out.extend(f"{mod}.{i}.{n}" for n in functor_thms.get("AsmBridge", []))
noparam = {"row_endpoint_holds", "RowAgree_self_consistent"}
for n in out:
    print(n, 1 if n.rsplit(".", 1)[1] in noparam else 0)
PY
{ echo AsmBridge.StockBridge.asm_step_eq; echo AsmBridge.StockBridge.stock_correct
  echo AsmBridge.asm_step_eq_at_stock; echo AsmBridge.stock_correct_at_stock
  for M in $rows; do echo "EndpointProof_$M.stock_endpoint_at_row_holds"; echo "Endpoint_$M.RowAB.asm_step_eq"; echo "Endpoint_$M.RowAB.stock_correct"; done
  # A row with the compilation equation must carry it (prefix 13 of Make(Row) at the
  # row's RTL program, RowC's transf_rtl_program there, the whole transf_clight_program equation and its
  # simulations; at Endpoint_M.RowC only, the release application's instance:
  # the two pass-function links of the deleted RowCLink_Certify2_classify.v that typecheck at RowC;
  # its other five, at RowC and the restored RP)
  for M in $rows; do
    if [ -e "$here/rows/RowCClight_$M.v" ]; then
      for n in RowCRtl_$M.prefixC13_eq RowCRtl_$M.transf_rtl_program_C_eq RowCClight_$M.clight_asm_eq \
               RowCClight_$M.row_release_C RowCClight_$M.row_release_C_at_false \
               RowCClight_$M.link_simpl RowCClight_$M.link_select RowCClight_$M.link_rtlgen \
               RowCClight_$M.link_tailcall RowCClight_$M.link_inlining RowCClight_$M.link_linearize \
               RowCClight_$M.link_stacking; do echo "$n"; done
    fi
  done
} > "$work/must.txt"
s=$(date +%s)
cut -d' ' -f1 "$work/pa-list.txt" | xargs -P "$jobs" -I{} bash "$self" pa {} > "$work/checks/pa.log" 2>&1 || { cat "$work/checks/pa.log"; fail "a Print Assumptions compile"; }
mkdir -p "$work/log" && cp log/PA_*.log "$work/log/" 2>/dev/null
check_pas "$work" || fail "Print Assumptions"
say "Print Assumptions compiles: $(( $(date +%s) - s )) s"

# ---- step 5: the negative controls ----
step 5
neg=0
printf 'Axiom test_unlisted : True.\nLemma neg_uses : True.\nProof. exact test_unlisted. Qed.\n' > Neg.v
if bash "$self" comp Neg.v > /dev/null && bash "$self" pa Neg.neg_uses > /dev/null; then
  if python3 "$ca" "$work/trusted-compiled.txt" log/PA_Neg_neg_uses.log fail > log/assumptions-Neg.txt 2>&1; then
    fail "negative control 1: the unlisted Axiom passed"
  else neg=$((neg + 1)); say "negative 1 ok: check_assumptions.py fail mode rejects an unlisted Axiom: $(tr '\n' ' ' < log/assumptions-Neg.txt | cut -c1-200)"; fi
else fail "negative control 1: Neg.v did not compile"; fi
nw=$work/neg2
mkdir -p "$nw/log" && cp "$work/trusted-compiled.txt" "$nw/" && echo AsmBridge.stock_correct_at_stock > "$nw/must.txt" && echo "AsmBridge.stock_correct_at_stock 0" > "$nw/pa-list.txt"
if [ -s "$work/log/PA_AsmBridge_stock_correct_at_stock.log" ]; then
  awk 'BEGIN {d = 0} /^Closed under the global context/ {print "Axioms:"; print "test_extra : True"; d = 1; next} {print} /^Axioms:/ && !d {print "test_extra : True"; d = 1}' \
    "$work/log/PA_AsmBridge_stock_correct_at_stock.log" > "$nw/log/PA_AsmBridge_stock_correct_at_stock.log"
  if check_pas "$nw" > "$nw/out.txt" 2>&1; then fail "negative control 2: the log with one extra name passed"
  else neg=$((neg + 1)); say "negative 2 ok: the stage's check rejects the copied log of AsmBridge.stock_correct_at_stock with one extra name: $(grep -o 'test_extra' "$nw/out.txt" | head -1)"; fi
else fail "negative control 2: no log to copy"; fi

for f in AsmBridge.v IterUnfold.v $(cd "$here/rows" && ls *.v) $(cd "$here/measure" && ls *.v); do
  g=$here/$f; [ -e "$g" ] || g=$here/rows/$f; [ -e "$g" ] || g=$here/measure/$f
  cmp -s "$f" "$g" || fail "$f changed during the stage"
done
say "sha256 of the compiled files: $(for f in ClightAt.v AsmBridge.v IterUnfold.v CompCertP?.v Row3_*.v $(cd "$here/rows" && ls *.v) $(cd "$here/measure" && ls *.v); do printf '%s %s, ' "$f" "$(sha256sum < "$f" | cut -c1-16)"; done)"
if [ "$fails" -eq 0 ]; then
  say "ok, $(grep -c '^[A-Za-z0-9_]*\.vo:' Makefile.asmbridge) files compiled (ClightAt.v, AsmBridge.v, IterUnfold.v, $(echo $rows | wc -w) row(s) of rows/*.v: $(echo $rows), $(ls "$here"/measure/*.v | wc -l) measure/*.v drivers), $(wc -l < "$work/pa-list.txt") Print Assumptions in fail mode against trusted-compiled.txt ($(grep -c ' 1$' "$work/pa-list.txt") also without a CompCert Parameter), negative controls $neg of 2, $(( $(date +%s) - T0 )) s"
  exit 0
fi
say "FAILED, $fails failures, $(( $(date +%s) - T0 )) s"
exit 1
