#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# run-row.sh TREE PIN WORK MODULE -I DIR...: the values of the 24 Parameters at one row (CERT;
# design note ../README.md, "The compilation equation at a row", option 2).
#   TREE    a copy of the certified CompCert 3.18 tree (CERT_TREE) that record-params.py has edited
#   PIN     the row's pinned export dir, build/frontend/asm/pinned/<X>/export (<X>.c, the files it
#           includes, <X>.s and <X>.v of the pinned compilation)
#   WORK    a new work dir
#   MODULE  the Rocq module name of the row's values
#   -I DIR  the include options of the row's command line (they replace those of <X>.s's line 2)
# Steps, each one stops the script at a failure:
#   1. OCaml: make ccomp in TREE (Makefile.extr only), installed as TREE/bin/ccomp-cert beside a copy
#      of ccomp-cert's bin/compcert.ini, as build-ccomp-cert.sh installs ccomp-cert.  ccomp reads
#      the compcert.ini beside its binary (driver/Configuration.ml:33-56) and resolves its
#      stdlib_path from that file's directory (:138-142); the -I of CompCert's own headers comes
#      from it (driver/Frontend.ml:73-75).  The tree's own compcert.ini (stdlib_path=../lib/compcert)
#      names no directory from TREE, so a ccomp run there preprocesses with gcc's float.h,
#      stdbool.h and stddef.h, not CompCert's, and the C front end's fresh-name counter is one
#      lower at the row's anonymous structs (a run of TREE/ccomp
#      exported __883 and __890 for ccomp-cert's __884 and __891, and so did ccomp-cert's own
#      binary run from TREE's directory).
#   2. OCaml: the row's compilation, its own command line (line 2 of <X>.s), by ccomp-cert
#      (CCOMP_CERT, required) in WORK/stock and
#      by the recording ccomp in WORK/row with CCOMP_RECORD_PARAMS=WORK/rec.txt.
#   3. cmp: the recording compilation's .s and .v are byte for byte ccomp-cert's at the same
#      command line (the recording does not change what the compiler does), and they equal the
#      pinned files (the .s but for line 2, the command line, whose -I directories differ).
#   4. Python: record-params.py rocq, the Rocq module of the recorded values.
#   5. Rocq: rocq compile CompilerParams.v and the module, then Print Assumptions on each of the
#      module's 20 names and each lemma; every one must be "Closed under the global context".
# Needs rocq, ocamlfind and menhir on PATH.
set -eu
tree=$1 pin=$2 work=$3 module=$4
shift 4
here=$(cd "$(dirname "$0")" && pwd)
stock=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
cert=${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of the certified CompCert 3.18 tree}
[ -x "$cert" ] && [ -f "$(dirname "$cert")/compcert.ini" ] || { echo "run-row: no $cert with its compcert.ini"; exit 1; }
x=$(basename "$(dirname "$pin")")
mkdir "$work"
work=$(cd "$work" && pwd) tree=$(cd "$tree" && pwd) pin=$(cd "$pin" && pwd)

echo "run-row: 1. make ccomp in $tree"
(cd "$tree" && make -f Makefile.extr depend >"$work/make.log" 2>&1 &&
  make -j"${MAKE_JOBS:-4}" -f Makefile.extr ccomp >>"$work/make.log" 2>&1) ||
  { tail -20 "$work/make.log"; echo "run-row: make failed"; exit 1; }
grep -c 'Recordparams' "$tree/.depend.extr" >/dev/null || { echo "run-row: Recordparams is not in .depend.extr"; exit 1; }
mkdir -p "$tree/bin"
cp "$tree/ccomp" "$tree/bin/ccomp-cert"
cp "$(dirname "$cert")/compcert.ini" "$tree/bin/compcert.ini"
echo "run-row: installed $tree/bin/ccomp-cert with $(dirname "$cert")/compcert.ini ($(grep '^stdlib_path=' "$tree/bin/compcert.ini"))"

echo "run-row: 2. compile $x by ccomp-cert and by the recording ccomp"
mkdir "$work/row" "$work/stock"
cp "$pin"/*.c "$work/row/"
cp "$pin"/*.c "$work/stock/"
line2=$(sed -n 2p "$pin/$x.s")
case $line2 in "# Command line: "*) ;; *) echo "run-row: line 2 of $x.s is not the command line"; exit 1 ;; esac
set -- "$@" $(printf '%s\n' "${line2#\# Command line: }" | awk '{for (i = 1; i <= NF; i++) { if ($i == "-I") { i++; continue } print $i }}')
echo "run-row: ccomp $*"
(cd "$work/stock" && env -u CCOMP_RECORD_PARAMS "$cert" "$@")
(cd "$work/row" && CCOMP_RECORD_PARAMS="$work/rec.txt" "$tree/bin/ccomp-cert" "$@")
test -s "$work/rec.txt" || { echo "run-row: no record"; exit 1; }

echo "run-row: 3. compare with ccomp-cert and with the pinned compilation"
cmp "$work/stock/$x.s" "$work/row/$x.s"
cmp "$work/stock/$x.v" "$work/row/$x.v"
echo "run-row: $x.s and $x.v are byte for byte ccomp-cert's ($(sha256sum <"$work/row/$x.s" | cut -c1-16), $(sha256sum <"$work/row/$x.v" | cut -c1-16))"
sed 2d "$pin/$x.s" >"$work/pinned.s"
sed 2d "$work/row/$x.s" >"$work/recorded.s"
cmp "$work/pinned.s" "$work/recorded.s"
cmp "$pin/$x.v" "$work/row/$x.v"
echo "run-row: $x.s (but line 2) and $x.v equal the pinned files"

echo "run-row: 4. the Rocq module $module"
mkdir "$work/rocq"
cp "$here/CompilerParams.v" "$work/rocq/"
python3 "$here/record-params.py" rocq "$work/rec.txt" "$module" >"$work/rocq/Recorded_$module.v"

echo "run-row: 5. rocq compile"
inc="-R $stock/flocq Flocq -R $stock/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $stock/$d compcert.$d"; done
cd "$work/rocq"
rocq compile -q $inc -R . LeanCodegenParams CompilerParams.v
rocq compile -q $inc -R . LeanCodegenParams "Recorded_$module.v"
{
  echo "From LeanCodegenParams Require Import CompilerParams Recorded_$module."
  for n in optim_for_size propagate_float_constants generate_float_constants va_strict optim_tailcalls \
      optim_constprop optim_CSE optim_redundancy debug win64 print_Clight print_Cminor print_RTL print_LTL \
      print_Mach symbol_is_relocatable inlining_info inlining_analysis should_inline compile_switch; do
    echo "Print Assumptions $module.$n."
  done
  grep -o "^Lemma ${module}_switch_[0-9]*_[a-z]*" "Recorded_$module.v" | sed 's/^Lemma \(.*\)/Print Assumptions \1./'
} >"Check_$module.v"
asked=$(grep -c '^Print Assumptions' "Check_$module.v") || { echo "run-row: no Print Assumptions line in Check_$module.v"; exit 1; }  # grep -c exits 1 at 0
rocq compile -q $inc -R . LeanCodegenParams "Check_$module.v" >assumptions.txt 2>&1
closed=$(grep -c '^Closed under the global context' assumptions.txt || true)
echo "run-row: Print Assumptions: $closed of $asked closed"
test "$closed" -eq "$asked" || { cat assumptions.txt; exit 1; }
echo "run-row: ok $module ($(grep -c '_valid' "Check_$module.v") switch lemmas valid)"
