#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
#
# Check the ground-static frontend fixture (audit/fixtures/README.md, "Ground statics").
#
# 1. `lean -c` of the pinned toolchain prints X.c for X = GroundStatics, GroundEmpty; the output
#    must equal the checked-in X.c.
# 2. adapt.py X.c must equal the checked-in X.adapted.c.
# 3. CompCert 3.18's `ccomp -c` and `clightgen` run on X.c and X.adapted.c (with
#    -I audit/fixtures/compcert-include and the toolchain's include directory); their messages
#    and exit codes, and the bytes of the static objects that clightgen gives for X.adapted.c
#    (objects.py), must equal diagnostics.txt.
# 4. LeanBytes.lean (run with `lake env lean` at the repository root) elaborates X.lean, emits
#    its function section with the transparent emitter after the bridge check, and lowers every
#    global definition with ToClight.lowerGlobalDefinition; compare.py checks that the C line of
#    each global is a line of X.c and that the bytes of each global the lowering gives
#    initializers are clightgen's initializers for X.adapted.c followed by tail padding (zero
#    bytes up to a multiple of 8), and its lines, which name the globals the lowering rejects,
#    must equal the end of diagnostics.txt.
#
# Exits 1 when anything differs, and when a check of step 4 fails also with --update. With
# --update, writes the files instead of comparing them. Needs CompCert on PATH, or COMPCERT_ENV
# naming a script that puts it there (sourced when set), and the build of LeanCodegen (`lake build LeanCodegen`) for step 4. Run from anywhere:
#
#   audit/fixtures/ground/check.sh [--update]
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
update=no
[ "${1:-}" = "--update" ] && update=yes
env_script=${COMPCERT_ENV:-}
if [ -n "$env_script" ]; then
  [ -f "$env_script" ] || { echo "COMPCERT_ENV=$env_script: no such file" >&2; exit 2; }
  # shellcheck disable=SC1090
  . "$env_script"
fi
command -v clightgen >/dev/null || { echo "clightgen not on PATH: put CompCert 3.18 on PATH or set COMPCERT_ENV to a script that does" >&2; exit 2; }
prefix=$(cd "$root" && lean --print-prefix)
lean="$prefix/bin/lean"
includes="-I$root/audit/fixtures/compcert-include -I$prefix/include"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
status=0

# Compare (or, with --update, write) the checked-in file $1 with the generated file $2.
compare() {
  if [ "$update" = yes ]; then
    cp "$2" "$here/$1"
  elif ! diff -u "$here/$1" "$2"; then
    echo "check.sh: $1 differs" >&2
    status=1
  fi
}

for module in GroundStatics GroundEmpty; do
  cp "$here/$module.lean" "$work/"
  (cd "$work" && "$lean" -c "$module.c" "$module.lean")
  compare "$module.c" "$work/$module.c"
  python3 "$here/adapt.py" "$work/$module.c" > "$work/$module.adapted.c"
  compare "$module.adapted.c" "$work/$module.adapted.c"
done

transcript="$work/diagnostics.txt"
: > "$transcript"
for file in GroundStatics.c GroundEmpty.c GroundStatics.adapted.c GroundEmpty.adapted.c; do
  for tool in ccomp clightgen; do
    if [ "$tool" = ccomp ]; then
      set -- ccomp $includes -c "$file" -o "${file%.c}.o"
    else
      set -- clightgen $includes "$file"
    fi
    code=0
    (cd "$work" && "$@") > "$work/messages" 2>&1 || code=$?
    echo "== $tool $file: exit $code" >> "$transcript"
    cat "$work/messages" >> "$transcript"
  done
done
for module in GroundStatics GroundEmpty; do
  echo "== bytes of the static objects of $module.adapted.v" >> "$transcript"
  python3 "$here/objects.py" "$work/$module.adapted.v" >> "$transcript"
done
checked=yes
if ! (cd "$root" && lake env lean "$here/LeanBytes.lean") > "$work/lean-bytes.txt" 2>&1; then
  cat "$work/lean-bytes.txt" >&2
  echo "check.sh: LeanBytes.lean fails" >&2
  checked=no
elif ! python3 "$here/compare.py" "$work/lean-bytes.txt" "$work" >> "$transcript"; then
  grep FAIL "$transcript" >&2 || true
  echo "check.sh: the Lean lowering and clightgen's initializers disagree" >&2
  checked=no
fi
compare diagnostics.txt "$transcript"
if [ "$checked" = no ]; then
  status=1
elif [ "$update" = yes ]; then
  echo "check.sh: the ground-static fixture is recorded"
elif [ "$status" -eq 0 ]; then
  echo "check.sh: the ground-static fixture is unchanged"
fi
exit "$status"
