#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# D5 (audit/compcert/README.md, "CompCert's runtime helpers"): which of CompCert's own runtime
# helpers, the symbols __compcert_* (the i64 helpers of backend/SplitLong.vp and the va_arg
# helpers of runtime/x86_64/vararg.S), the x86_64 code of ccomp calls.
#
#   audit/compcert/ccomp_helpers.sh            the five files of audit/bridge/frontend/EmitFiles.lean
#   audit/compcert/ccomp_helpers.sh A.c B.c    these files
#
# With no argument the script first runs `lake env lean audit/bridge/frontend/EmitFiles.lean`,
# which writes build/frontend/c/{ToneOf,ExitSeven,EmptyByte,CallChain,WrapOf}.c, and also writes
# the C0 wrappers build/frontend/c/<X>Wrap.c: the include form of each run line of
# audit/bridge/frontend/wrap-run.sh (wrap-main.py --include at the pinned flags, as diff-asm.sh
# writes them; no wrapper is checked in).  For each file
# and each flag set of audit/bridge/frontend/diff-asm.sh
#
#   pinned   -fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I <fixtures> -I <include>
#   default  -DNDEBUG -DLEAN_COMPCERT -I <fixtures> -I <include>
#
# (<fixtures> = audit/fixtures/compcert-include, <include> = the toolchain's lean include tree
# with audit/compcert/lean_is_scalar_adapted.patch) it runs `ccomp -S` and counts the references
# to __compcert_ symbols outside comments in the .s file.  Any reference fails the check: the
# program then calls a helper that the D5 result does not cover.
#
# Control: the script also compiles, with both flag sets, a unit that takes the address of every
# static inline function of the patched lean.h (so ccomp emits each of them), and checks that
# the (function, helper) pairs of its .s file are exactly the eight lines of $expected below.
# A change of lean.h or of ccomp that adds, removes or moves a helper call fails the check.
#
# The table goes to build/ccomp-helpers/helpers.txt and to the standard output; the script
# exits 1 when a check fails.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
# COMPCERT_ENV (optional): a shell script that puts CompCert 3.18 and its Rocq on PATH.
env_script=${COMPCERT_ENV:-}
# shellcheck disable=SC1090
if [ -n "$env_script" ]; then . "$env_script"; fi
ccomp=${CCOMP:?set CCOMP to the CompCert 3.18 ccomp binary}
out=$root/build/ccomp-helpers
table=$out/helpers.txt
expected='lean_float32_to_uint64 __compcert_i64_dtou
lean_float32_to_usize __compcert_i64_dtou
lean_float_to_uint64 __compcert_i64_dtou
lean_float_to_usize __compcert_i64_dtou
lean_uint64_to_float __compcert_i64_utod
lean_uint64_to_float32 __compcert_i64_utof
lean_usize_to_float __compcert_i64_utod
lean_usize_to_float32 __compcert_i64_utof'

[ -x "$ccomp" ] || { echo "ccomp_helpers.sh: $ccomp missing" >&2; exit 1; }
if [ "$#" -eq 0 ]; then
  lake env lean audit/bridge/frontend/EmitFiles.lean
  c=$root/build/frontend/c
  set -- "$c/ToneOf.c" "$c/ExitSeven.c" "$c/EmptyByte.c" "$c/CallChain.c" "$c/WrapOf.c"
  wrappers=1
fi

rm -rf "$out"
mkdir -p "$out/include" "$out/pinned" "$out/default"
cp -R "$(lean --print-prefix)/include/lean" "$out/include/lean"
patch -s -p3 -d "$out/include" < audit/compcert/lean_is_scalar_adapted.patch
common="-DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $out/include"
if [ "${wrappers:-0}" = 1 ]; then
  sed -n 's/^run \([A-Za-z0-9_]*\) [0-9][0-9]*\( "\(.*\)"\)\{0,1\}$/\1 \3/p' audit/bridge/frontend/wrap-run.sh > "$out/runs.txt"
  while read -r w_run w_entry; do
    if [ -n "$w_entry" ]; then
      python3 audit/bridge/frontend/wrap-main.py --include "$ccomp" "-fno-cse -fno-redundancy $common" "$c/$w_run.c" "$w_entry"
    else
      python3 audit/bridge/frontend/wrap-main.py --include "$ccomp" "-fno-cse -fno-redundancy $common" "$c/$w_run.c"
    fi > "$c/${w_run}Wrap.c" || { echo "ccomp_helpers.sh: wrap-main.py --include fails on $c/$w_run.c" >&2; exit 1; }
    set -- "$@" "$c/${w_run}Wrap.c"
  done < "$out/runs.txt"
fi

# The (function, helper) pairs of a .s file: each reference to a __compcert_ symbol outside a
# comment, with the label of the function it is in.
pairs() {
  awk '/^[A-Za-z_][A-Za-z0-9_]*:/ { fn = substr($1, 1, length($1) - 1) }
       /^[ \t]*[^# \t].*__compcert_/ { match($0, /__compcert_[A-Za-z0-9_]*/)
                                       print fn, substr($0, RSTART, RLENGTH) }' "$1" | sort
}

# The unit of every static inline function of lean.h.
printf '#include <lean/lean.h>\n' > "$out/header.c"
# shellcheck disable=SC2086
"$ccomp" -E $common "$out/header.c" > "$out/header.i"
sed -n 's/^static inline [^(]*[^A-Za-z0-9_(]\([A-Za-z_][A-Za-z0-9_]*\)(.*/\1/p' "$out/header.i" \
  > "$out/inline-names.txt"
ninline=$(wc -l < "$out/inline-names.txt")
[ "$ninline" -gt 0 ] || { echo "ccomp_helpers.sh: no static inline function in lean.h" >&2; exit 1; }
{ printf '#include <lean/lean.h>\ntypedef void (*lean_codegen_fp)(void);\n'
  printf 'lean_codegen_fp lean_codegen_all_inline[] = {\n'
  sed 's/.*/  (lean_codegen_fp) &,/' "$out/inline-names.txt"
  printf '};\n'; } > "$out/all-inline.c"

fail=0
: > "$table"
for set in pinned default; do
  case $set in
    pinned) flags="-fno-cse -fno-redundancy $common" ;;
    default) flags=$common ;;
  esac
  for f in "$@"; do
    s=$out/$set/$(basename "$f" .c).s
    # shellcheck disable=SC2086
    if ! "$ccomp" -S $flags "$f" -o "$s" 2> "$s.err"; then
      echo "FAIL $set $f: ccomp failed ($s.err)" >> "$table"; fail=1; continue
    fi
    p=$(pairs "$s")
    if [ -n "$p" ]; then
      echo "FAIL $set $(basename "$f"): calls $(echo "$p" | awk '{print $2}' | sort | uniq -c | awk '{printf "%s x%s ", $2, $1}')" >> "$table"
      fail=1
    else
      echo "ok   $set $(basename "$f"): no __compcert_ symbol" >> "$table"
    fi
  done
  s=$out/$set/all-inline.s
  # shellcheck disable=SC2086
  if ! "$ccomp" -S $flags "$out/all-inline.c" -o "$s" 2> "$s.err"; then
    echo "FAIL $set lean.h: ccomp failed ($s.err)" >> "$table"; fail=1; continue
  fi
  p=$(pairs "$s")
  counts=$(echo "$p" | awk 'NF {print $2}' | sort | uniq -c | awk '{printf "%s x%s ", $2, $1}')
  if [ "$p" = "$expected" ]; then
    echo "ok   $set lean.h ($ninline static inline functions): ${counts}from the 8 expected functions" >> "$table"
  else
    echo "FAIL $set lean.h ($ninline static inline functions): ${counts}differ from the expected pairs:" >> "$table"
    echo "$p" > "$s.pairs"
    echo "$expected" | diff - "$s.pairs" | sed 's/^/     /' >> "$table" || true
    fail=1
  fi
done
cat "$table"
echo "ccomp_helpers: $(grep -c '^ok' "$table") ok, $(grep -c '^FAIL' "$table" || true) failed ($# files, 2 flag sets, $("$ccomp" -version | head -1))"
exit $fail
