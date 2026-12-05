#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Robert Joseph George
#
# Check the object-structure fixture (audit/fixtures/README.md, "Object structures").
#
# 1. CompCert 3.18's `clightgen` runs on layouts.c (with -I audit/fixtures/compcert-include and
#    the toolchain's include directory); normalize.py prints the composite definitions and the
#    layout values of its output, which must equal clightgen.txt.
# 2. Layouts.lean (run with `lake env lean` at the repository root) prints the same lines for the
#    composites of `ToClight.Objects` and their layouts under CompCert's layout functions in Lean;
#    its output must equal clightgen.txt.
#
# Exits 1 when anything differs. With --update, writes clightgen.txt from step 1 instead of
# comparing it (step 2 is still compared). Needs CompCert on PATH, or COMPCERT_ENV naming a script
# that puts it there (sourced when set), and the build
# of LeanCodegen (`lake build LeanCodegen`) for step 2. Run from anywhere:
#
#   audit/fixtures/objects/check.sh [--update]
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
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
status=0

cp "$here/layouts.c" "$work/"
(cd "$work" && clightgen -I"$root/audit/fixtures/compcert-include" -I"$prefix/include" layouts.c)
python3 "$here/normalize.py" "$work/layouts.v" > "$work/clightgen.txt"
if [ "$update" = yes ]; then
  cp "$work/clightgen.txt" "$here/clightgen.txt"
elif ! diff -u "$here/clightgen.txt" "$work/clightgen.txt"; then
  echo "check.sh: clightgen.txt differs" >&2
  status=1
fi
if ! (cd "$root" && lake env lean "$here/Layouts.lean") > "$work/lean.txt" 2>&1; then
  cat "$work/lean.txt" >&2
  echo "check.sh: Layouts.lean fails" >&2
  status=1
elif ! diff -u "$here/clightgen.txt" "$work/lean.txt"; then
  echo "check.sh: the composites of ToClight.Objects and clightgen's differ" >&2
  status=1
fi
if [ "$status" -eq 0 ]; then
  if [ "$update" = yes ]; then
    echo "check.sh: the object-structure fixture is recorded"
  else
    echo "check.sh: the composites of ToClight.Objects are clightgen's"
  fi
fi
exit "$status"
