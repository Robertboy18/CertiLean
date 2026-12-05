#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Check ccomp-cert against the installed ccomp on emitted C files, and check the Clight files
# that ccomp-cert exports (README.md of this directory):
#
#   audit/bridge/frontend/diff-asm.sh             the five files of EmitFiles.lean, two C0 wrappers,
#                                                 and the wrapper of each certify row (below)
#   audit/bridge/frontend/diff-asm.sh A.c B.c     these files
#
# With no argument the script first runs `lake env lean audit/bridge/frontend/EmitFiles.lean`,
# which writes build/frontend/c/{ToneOf,ExitSeven,EmptyByte,CallChain,WrapOf}.c, the C files of
# the transparent emitter on the recordings of these modules (the text each module's
# check_bridge compares with Lean's compiler), and then writes the C0 wrappers
# build/frontend/c/{ToneOf,ExitSeven}Wrap.c beside them in the include form of C0,
# `wrap-main.py --include` under the pinned flags at each run line
# `run X N [ENTRY]` of wrap-run.sh: `#include "X.c"` (main renamed by the preprocessor when X.c
# has one) and int main(void); so the wrapper that c4.sh and c5.sh check is the C file that
# wrap-run.sh compiles and runs (it checks the bytes).  A file that X.c includes with
# #include "F" is copied from X.c's directory with it.  Then, when certify/run.sh has written its
# bridge modules (build/bridge/certify/lean), `lake env lean audit/bridge/frontend/EmitRows.lean`
# writes build/frontend/c/<S>.c for each row of CERT's table audit/bridge/certify/entries.txt
# (<S>: the last component of the row's Lean Entry constant, BridgeCertifyEntry.<S>): the C file
# of the recording that certify recorded for the row's function and from which it computed the
# row's bridge input (EmitRows.lean), and build/frontend/c/certify-runs.txt (`<S> N <module>
# <function> <ENTRY>` per such row) and certify-missing.txt (the rows without, and why); the
# script writes the include form <S>Wrap.c of each line of certify-runs.txt (the row's ENTRY;
# `-`: the emitted main) as for the run lines, and checks it below.  Without
# build/bridge/certify/lean there is no certify row here (c5.sh reports each as not reached).
# For each file X.c and each flag set
#
#   pinned   -fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I <fixtures> -I <include>
#   default  -DNDEBUG -DLEAN_COMPCERT -I <fixtures> -I <include>
#
# (<fixtures> = audit/fixtures/compcert-include, <include> = the toolchain's lean include tree
# with audit/compcert/lean_is_scalar_adapted.patch; both
# absolute) it runs, each in its own directory holding a copy of X.c,
#
#   stock    ccomp      -S <flags> X.c -o X.s
#   cert     ccomp-cert -S <flags> X.c -o X.s
#   export   ccomp-cert -S <flags> -export-clight X.v X.c -o X.s
#
# and checks that
#
#   asm      cert/X.s and stock/X.s are byte-identical (cmp);
#   export   export/X.s equals stock/X.s except for the "# Command line:" comment line, which
#            is the command line of each run (backend/PrintAsmaux.ml), and those two lines are
#            exactly the expected ones;
#   coqc     export/X.v compiles with `rocq compile -q` against the .vo files of the CompCert
#            tree COMPCERT_TREE (required), with -R $tree/<dir> compcert.<dir> for each
#            CompCert directory, Flocq and MenhirLib.
#
# The table goes to build/frontend/diff-asm.txt and to the standard output. The script exits 1
# when any check fails or is skipped, and prints the counts.
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
env_script=${COMPCERT_ENV:-}
# shellcheck disable=SC1090
[ -f "$env_script" ] && . "$env_script"
stock_ccomp=${CCOMP:?set CCOMP to the ccomp binary of an installed CompCert 3.18}
cert_ccomp=${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of the certified CompCert 3.18 tree}
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
coqc=${COQC:-rocq compile}
out=$root/build/frontend
table=$out/diff-asm.txt

for tool in "$stock_ccomp" "$cert_ccomp"; do
  [ -x "$tool" ] || { echo "diff-asm.sh: $tool missing (run audit/bridge/frontend/build-ccomp-cert.sh)" >&2; exit 1; }
done
[ -f "$tree/export/Clightdefs.vo" ] || { echo "diff-asm.sh: $tree/export/Clightdefs.vo missing" >&2; exit 1; }

wrappers=0
if [ "$#" -eq 0 ]; then
  lake env lean audit/bridge/frontend/EmitFiles.lean
  rm -f "$out/c/ToneOfWrap.c" "$out/c/ExitSevenWrap.c" "$out/c/certify-runs.txt" "$out/c/certify-missing.txt"
  set -- "$out/c/ToneOf.c" "$out/c/ExitSeven.c" "$out/c/EmptyByte.c" "$out/c/CallChain.c" \
    "$out/c/WrapOf.c" "$out/c/ToneOfWrap.c" "$out/c/ExitSevenWrap.c"
  wrappers=1
  # the certify rows (EmitRows.lean): the C file of each row's recording, from certify's bridge modules
  if [ -d build/bridge/certify/lean/BridgeCertify ] && [ -f audit/bridge/certify/entries.txt ]; then
    lake env lean audit/bridge/frontend/EmitRows.lean
    [ -f "$out/c/certify-runs.txt" ] || { echo "diff-asm.sh: EmitRows.lean wrote no $out/c/certify-runs.txt" >&2; exit 1; }
    while read -r cr_s cr_rest; do set -- "$@" "$out/c/${cr_s}Wrap.c"; done < "$out/c/certify-runs.txt"
  else
    echo "diff-asm.sh: no build/bridge/certify/lean/BridgeCertify (audit/bridge/certify/run.sh): no certify row"
  fi
fi

prefix=$(lean --print-prefix)
rm -rf "$out/include"
mkdir -p "$out/include"
cp -R "$prefix/include/lean" "$out/include/lean"
patch -s -p3 -d "$out/include" < audit/compcert/lean_is_scalar_adapted.patch
fixtures=$root/audit/fixtures/compcert-include
include=$out/include

# The C0 wrappers (no argument): the include form of each run line of wrap-run.sh, under the
# pinned flags (wrap-main.py --include checks it against the emitted file, preprocessed).
c0_include() {  # c0_include X [ENTRY]
  c0_x=$1; shift
  python3 audit/bridge/frontend/wrap-main.py --include "$stock_ccomp" \
      "-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $fixtures -I $include" "$out/c/$c0_x.c" "$@" \
      > "$out/c/${c0_x}Wrap.c" 2> "$out/c/${c0_x}Wrap.log" ||
    { cat "$out/c/${c0_x}Wrap.log" >&2; echo "diff-asm.sh: wrap-main.py --include fails on $out/c/$c0_x.c" >&2; exit 1; }
}
if [ "$wrappers" = 1 ]; then
  sed -n 's/^run \([A-Za-z0-9_]*\) [0-9][0-9]*\( "\(.*\)"\)\{0,1\}$/\1 \3/p' audit/bridge/frontend/wrap-run.sh \
    > "$out/c/c0-runs.txt"
  while read -r c0_run c0_entry; do
    if [ -n "$c0_entry" ]; then c0_include "$c0_run" "$c0_entry"; else c0_include "$c0_run"; fi
  done < "$out/c/c0-runs.txt"
  for c0_w in ToneOfWrap ExitSevenWrap; do
    [ -s "$out/c/$c0_w.c" ] || { echo "diff-asm.sh: no run line of wrap-run.sh wrote $out/c/$c0_w.c" >&2; exit 1; }
  done
  # the include form of each certify row with a C file, at the row's ENTRY (- : the emitted main)
  if [ -f "$out/c/certify-runs.txt" ]; then
    while read -r cr_s cr_n cr_m cr_f cr_entry; do
      if [ "$cr_entry" = - ]; then c0_include "$cr_s" < /dev/null; else c0_include "$cr_s" "$cr_entry" < /dev/null; fi
    done < "$out/c/certify-runs.txt"
    echo "diff-asm.sh: $(wc -l < "$out/c/certify-runs.txt") certify rows with a C file and its wrapper, $(wc -l < "$out/c/certify-missing.txt") without$(sed 's/^/; /' "$out/c/certify-missing.txt" | tr -d '\n' | cut -c1-600)"
  fi
fi

includes=""
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

checks=0
passed=0
failed=0
skipped=0
pass() { checks=$((checks + 1)); passed=$((passed + 1)); }
fail() { checks=$((checks + 1)); failed=$((failed + 1)); }

mkdir -p "$out"
{
  echo "# diff-asm.sh $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# stock ccomp  $(sha256sum < "$stock_ccomp" | cut -c1-16)  $stock_ccomp"
  echo "# ccomp-cert   $(sha256sum < "$cert_ccomp" | cut -c1-16)  $cert_ccomp"
  echo "# .vo tree     $tree"
  printf '%-8s %-10s %7s %-16s %-9s %-9s %7s %-6s %s\n' \
    flags file c_bytes stock_s_sha256 asm export v_bytes coqc fn_vars_nonempty/functions
} > "$table"

for config in pinned default; do
  case $config in
    pinned) flags="-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $fixtures -I $include" ;;
    default) flags="-DNDEBUG -DLEAN_COMPCERT -I $fixtures -I $include" ;;
  esac
  for src in "$@"; do
    name=$(basename "$src" .c)
    dir=$out/asm/$config/$name
    rm -rf "$dir"
    mkdir -p "$dir/stock" "$dir/cert" "$dir/export"
    for run in stock cert export; do
      cp "$src" "$dir/$run/$name.c"
      # the files that X.c includes with #include "F", from X.c's directory (a C0 wrapper includes its emitted file)
      for inc in $(sed -n 's/^#include "\([^"/]*\)"$/\1/p' "$src"); do cp "$(dirname "$src")/$inc" "$dir/$run/$inc"; done
    done
    asm=SKIPPED
    export_result=SKIPPED
    coq=SKIPPED
    vbytes=-
    vars=-
    stock_sha=-
    # shellcheck disable=SC2086
    if (cd "$dir/stock" && "$stock_ccomp" -S $flags "$name.c" -o "$name.s") > "$dir/stock.log" 2>&1 &&
       (cd "$dir/cert" && "$cert_ccomp" -S $flags "$name.c" -o "$name.s") > "$dir/cert.log" 2>&1; then
      stock_sha=$(sha256sum < "$dir/stock/$name.s" | cut -c1-16)
      if cmp -s "$dir/stock/$name.s" "$dir/cert/$name.s"; then asm=IDENTICAL; pass; else asm=DIFFERENT; fail; fi
    else
      asm=CCOMP_ERROR; fail
    fi
    # shellcheck disable=SC2086
    if [ "$asm" != CCOMP_ERROR ] &&
       (cd "$dir/export" && "$cert_ccomp" -S $flags -export-clight "$name.v" "$name.c" -o "$name.s") > "$dir/export.log" 2>&1 &&
       [ -f "$dir/export/$name.v" ]; then
      want_stock="# Command line: -S $flags $name.c -o $name.s"
      want_export="# Command line: -S $flags -export-clight $name.v $name.c -o $name.s"
      got_stock=$(grep '^# Command line:' "$dir/stock/$name.s" || true)
      got_export=$(grep '^# Command line:' "$dir/export/$name.s" || true)
      if [ "$got_stock" = "$want_stock" ] && [ "$got_export" = "$want_export" ] &&
         grep -v '^# Command line:' "$dir/stock/$name.s" > "$dir/stock.rest" &&
         grep -v '^# Command line:' "$dir/export/$name.s" > "$dir/export.rest" &&
         cmp -s "$dir/stock.rest" "$dir/export.rest"; then
        export_result=IDENTICAL; pass
      else
        export_result=DIFFERENT; fail
      fi
      vbytes=$(wc -c < "$dir/export/$name.v")
      functions=$(grep -c 'fn_vars :=' "$dir/export/$name.v" || true)
      nonempty=$(grep 'fn_vars :=' "$dir/export/$name.v" | grep -vc 'fn_vars := nil' || true)
      vars="$nonempty/$functions"
      # shellcheck disable=SC2086
      if (cd "$dir/export" && $coqc -q $includes "$name.v") > "$dir/coqc.log" 2>&1 &&
         [ -f "$dir/export/$name.vo" ]; then
        coq=OK; pass
      else
        coq=FAILED; fail
      fi
    else
      [ "$asm" = CCOMP_ERROR ] || { export_result=CCOMP_ERROR; fail; }
      skipped=$((skipped + 1))
    fi
    printf '%-8s %-10s %7s %-16s %-9s %-9s %7s %-6s %s\n' \
      "$config" "$name" "$(wc -c < "$src")" "$stock_sha" "$asm" "$export_result" "$vbytes" "$coq" "$vars" >> "$table"
  done
done

echo "# $checks checks: $passed passed, $failed failed, $skipped files with skipped checks" >> "$table"
cat "$table"
[ "$failed" -eq 0 ] && [ "$skipped" -eq 0 ] || { echo "diff-asm.sh: FAILED ($failed failed, $skipped skipped)" >&2; exit 1; }
echo "diff-asm.sh: all $checks checks passed"
