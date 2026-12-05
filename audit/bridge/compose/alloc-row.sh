#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# alloc-row.sh ROOT TREE (K61 (1) at the model's assembly tm): the recorded-oracle
# row AllocModel of the runtime model, run by alloc-link.sh (bash, not sourced) before it compiles
# audit/compcert/AllocRowC.v.  Writes ROOT/build/bridge/alloc-row; its all/ holds a link to every
# file of ROOT/build/bridge/certify/asmbridge-gate/all (check-asmbridge.sh's LeanCodegenParams,
# built before alloc-link.sh) and the row's own files, compiled there.
# Why a recording ccomp of our own: clightgen numbers identifiers canonically
# (export/ExportDriver.ml:207 sets Camlcoq.use_canonical_atoms), ccomp from 1 up
# (lib/Camlcoq.ml:288), and ccomp has no option for it, so no export of ccomp-cert's has
# AllocModelC.prog's identifiers ($"malloc" there, 43%positive in ccomp-cert's export).
#   1. the tree: a copy of CERT_TREE (required) edited by
#      params/record-params.py, plus two edits of ours: driver/Driver.ml sets use_canonical_atoms
#      when CCOMP_CANONICAL_ATOMS=1 (one line after `Printexc.record_backtrace true;`), and the
#      three ident-keyed record hooks print the ident exactly (Camlcoq.Z.to_string (Zpos id);
#      Camlcoq.P.to_int wraps around at 63 bits, and canonical idents are longer); make ccomp.
#      It runs with the tree's own compcert.ini (stdlib_path=../lib/compcert, no such dir: gcc's
#      float.h and stddef.h, as the stock tree's clightgen; run-row.sh:15-23).
#   2. the compilation of audit/runtime/alloc-model/alloc_model.c, CCOMP_CANONICAL_ATOMS=1, at
#      alloc-model.sh's -D and -I flags plus the rows' -fno-cse -fno-redundancy, -export-clight
#      AllocModelWrap.v, with and without CCOMP_RECORD_PARAMS: .s and .v equal (the record changes
#      nothing), and the .s equals ccomp-cert's at the same flags but for line 2 (the command line).
#   3. the row's Rocq files: record-params.py rocq and oracles (rtlgen, ltl), functorize.py row 1, 2
#      and 3, rowgen.py gen AllocModel --rec (Endpoint_AllocModel's RowC = CompCertP7.Make at the
#      recorded answers, ..., RowCClight_AllocModel's clight_asm_eq); rocq compile in the order of
#      their "From LeanCodegenParams Require" lines.
# Nothing here is a claim: AllocRowC.v's theorems are, and they need none of these steps to be
# sound (the row's values are closed terms; every value of them is a CompCert instance).
# Environment: CERT_TREE; lean on PATH (alloc-model.sh's lean.h); AR_KEEP_TREE=1 keeps the tree (step 1) for
# compose/link-row.sh.  Ends "alloc row: ok, ...".
set -u
root=$1 tree=$2
ar_t0=$(date +%s)
out=$root/build/bridge/alloc-row
P=$root/audit/bridge/certify/params
gate=$root/build/bridge/certify/asmbridge-gate/all
cert=$(cd "${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}" && pwd -P) || { echo "alloc row: no CERT_TREE"; exit 1; }
M=AllocModel X=AllocModelWrap
die() { echo "alloc row: FAILED: $* ($(( $(date +%s) - ar_t0 )) s)"; exit 1; }
[ -d "$gate" ] || die "$gate is missing (check-asmbridge.sh)"
rm -rf "$out" && mkdir -p "$out/log" "$out/plain" "$out/rec" "$out/ref" "$out/all" || die mkdir
inc="-R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $tree/$d compcert.$d"; done
am_lean=$(cd "$root" && lean --print-prefix)/include
[ -f "$am_lean/lean/lean.h" ] || die "no lean.h under $am_lean"
flags="-S -fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $am_lean"
echo "alloc row: flags $flags"

# 1. the tree
cp -a "$cert" "$out/tree" || die "cp $cert"
python3 "$P/record-params.py" "$out/tree" > "$out/log/record-params-edit.log" 2>&1 || { cat "$out/log/record-params-edit.log"; die "record-params.py"; }
python3 - "$out/tree" <<'PY' || die "the tree's two edits"
import pathlib, sys
t = pathlib.Path(sys.argv[1])
def edit(path, old, new):
    p = t / path; s = p.read_text()
    if s.count(old) != 1:
        sys.exit(f"{path}: {s.count(old)} copies of {old!r}, want 1")
    p.write_text(s.replace(old, new))
edit("driver/Driver.ml", "    Printexc.record_backtrace true;\n",
     "    Printexc.record_backtrace true;\n"
     '    if Sys.getenv_opt "CCOMP_CANONICAL_ATOMS" = Some "1" then Camlcoq.use_canonical_atoms := true; (* alloc-row.sh *)\n')
arg = "(Camlcoq.P.to_int id) (Camlcoq.extern_atom id)"
exact = "(Camlcoq.Z.to_string (BinNums.Zpos id)) (Camlcoq.extern_atom id)"
for path, fmt, fmt2 in [
        ("extraction/SelectOp.ml", '"SelectOp.symbol_is_relocatable %d %s %b"', '"SelectOp.symbol_is_relocatable %s %s %b"'),
        ("backend/Selectionaux.ml", '"Selection.if_conversion_heuristic #%d %d %s %b"', '"Selection.if_conversion_heuristic #%d %s %s %b"'),
        ("backend/Inliningaux.ml", '"Inlining.should_inline %d %s %b"', '"Inlining.should_inline %s %s %b"')]:
    edit(path, fmt, fmt2); edit(path, arg, exact)
PY
(cd "$out/tree" && make -f Makefile.extr depend > "$out/log/make.log" 2>&1 && make -j1 -f Makefile.extr ccomp >> "$out/log/make.log" 2>&1) ||
  { tail -30 "$out/log/make.log"; die "make ccomp"; }
# the tree's compcert.ini resolves stdlib_path=../lib/compcert from its own directory (driver/Configuration.ml:59, :138-141)
[ ! -e "$out/lib/compcert" ] || die "$out/lib/compcert exists (the tree's compcert.ini would use CompCert's headers)"

# 2. the compilation
for d in plain rec ref; do cp "$root/audit/runtime/alloc-model/alloc_model.c" "$out/$d/$X.c" || die "cp alloc_model.c"; done
# shellcheck disable=SC2086
(cd "$out/plain" && env -u CCOMP_RECORD_PARAMS CCOMP_CANONICAL_ATOMS=1 "$out/tree/ccomp" $flags -export-clight $X.v $X.c -o $X.s) || die "compile"
# shellcheck disable=SC2086
(cd "$out/rec" && CCOMP_RECORD_PARAMS="$out/rec.txt" CCOMP_CANONICAL_ATOMS=1 "$out/tree/ccomp" $flags -export-clight $X.v $X.c -o $X.s) || die "recording compile"
[ -s "$out/rec.txt" ] || die "no record"
cmp "$out/plain/$X.s" "$out/rec/$X.s" && cmp "$out/plain/$X.v" "$out/rec/$X.v" || die "the record changed the compilation"
# shellcheck disable=SC2086
(cd "$out/ref" && "$cert/bin/ccomp-cert" $flags $X.c -o $X.s) || die "ccomp-cert compile"
cmp <(sed 2d "$out/ref/$X.s") <(sed 2d "$out/rec/$X.s") || die "the row's .s differs from ccomp-cert's (but line 2)"
# AR_KEEP_TREE=1 (alloc-link.sh): the tree stays for compose/link-row.sh, which removes it
[ "${AR_KEEP_TREE:-0}" = 1 ] || rm -rf "$out/tree"

# 3. the row's Rocq files
cd "$out/all" || die "cd all"
[ -z "$(ls "$gate" | grep -E "_${M}\.|^${X}\.")" ] || die "the gate set has files of the row $M (a write here would go through a link)"
for f in "$gate"/*; do ln -s "$f" . || die "ln $f"; done
cp "$out/rec/$X.v" . || die "cp $X.v"
rec=$out/rec.txt
python3 "$P/record-params.py" rocq "$rec" "$M" > "Recorded_$M.v" || die "record-params.py rocq"
python3 "$P/record-params.py" oracles "$rec" "$M" rtlgen > "Oracles_$M.v" || die "record-params.py oracles rtlgen"
python3 "$P/record-params.py" oracles "$rec" "$M" ltl > "OraclesLTL_$M.v" || die "record-params.py oracles ltl"
python3 "$P/functorize.py" row 1 "$M" "$X" > "Row1_$M.v" || die "functorize.py row 1"
python3 "$P/functorize.py" row 2 "$M" "$X" "$rec" > "Row2_$M.v" || die "functorize.py row 2"
python3 "$P/functorize.py" row 3 "$M" "$X" > "Row3_$M.v" || die "functorize.py row 3"
ar_before=$(ls | sort)
python3 "$P/rowgen.py" gen "$M" . --rec "$rec" > "$out/log/rowgen.log" 2>&1 || { cat "$out/log/rowgen.log"; die "rowgen.py gen"; }
ar_new="$X.v Recorded_$M.v Oracles_$M.v OraclesLTL_$M.v Row1_$M.v Row2_$M.v Row3_$M.v $(comm -13 <(echo "$ar_before") <(ls | sort) | tr '\n' ' ')"
for f in $ar_new; do [ -L "$f" ] && die "$f: a file of the gate set"; done
ar_order=$(python3 - . $ar_new <<'PY'
import os, re, sys
d, files = sys.argv[1], [f[:-2] for f in sys.argv[2:]]
req = re.compile(r"From\s+LeanCodegenParams\s+Require\s+(?:(?:Import|Export)\s+)?(.*?)\.(?=\s|$)", re.S)
deps = {m: sorted({n for g in req.findall(re.sub(r"\(\*.*?\*\)", " ", open(os.path.join(d, m + ".v")).read(), flags=re.S))
                   for n in g.split()} & set(files)) for m in files}
done, out = set(), []
def visit(m, path):
    if m in done: return
    if m in path: sys.exit("cycle: " + " ".join(path + [m]))
    for n in deps[m]: visit(n, path + [m])
    done.add(m); out.append(m)
for m in files: visit(m, [])
print(" ".join(f + ".v" for f in out))
PY
) || die "the compile order"
for f in $ar_order; do
  # shellcheck disable=SC2086
  /usr/bin/time -o "$out/log/${f%.v}.time" -f "%e s, MAXRSS %M KB" rocq compile -q $inc -R . LeanCodegenParams "$f" \
    > "$out/log/${f%.v}.log" 2>&1 || { tail -30 "$out/log/${f%.v}.log"; die "rocq compile $f"; }
done
echo "alloc row: ok, $(echo $ar_order | wc -w) files compiled in $out/all ($(echo $ar_order)); record $(grep -c . "$rec") lines, .s = ccomp-cert's but line 2; $(( $(date +%s) - ar_t0 )) s, max $(cat "$out"/log/*.time | sed -n 's/.*MAXRSS \([0-9]*\) KB/\1/p' | sort -n | tail -1) KB"
