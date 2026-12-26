#!/usr/bin/env bash
# Compare contracts of the library with the runtime library of the Lean toolchain. Linux x86-64 only.
# Run it from the root of a built repository: bash audit/runtime/run.sh [SRC_RUNTIME]
# SRC_RUNTIME is the folder src/runtime of a checkout of Lean at the revision of the toolchain. With it the script also
# compares the C types and lists the state that each function can reach. LEAN is the command that runs Lean, by default
# `lake env lean`. The results replace those in audit/runtime/results.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
read -ra lean <<< "${LEAN:-lake env lean}"
prefix=$("${lean[@]}" --print-prefix)
work=$(mktemp -d)
trap 'chmod -R u+rwx "$work"; rm -rf "$work"' EXIT
mkdir -p "$here/results"
"${lean[@]}" "$here/Rows.lean" > "$work/rows.h"
for program in calls references; do
  cc -fPIC -O1 -std=gnu11 -Wno-incompatible-pointer-types -I"$prefix/include" -I"$work" -I"$here" \
    -c "$here/$program.c" -o "$work/$program.o"
  "$prefix/bin/leanc" -o "$work/$program" "$work/$program.o"
done
# Run a program in a directory of its own. Status 1 says that it found a mismatch, any other that it stopped.
run() {
  local status=0
  mkdir "$work/$2"
  "$work/$1" "$work/$2" "$2" > "$work/$2.out" || status=$?
  [ "$status" -le 1 ] || { echo "$1 $2 stopped with status $status" >&2; return "$status"; }
}
# The parts run side by side.
parts=()
for part in f h s u; do run calls "$part" & parts+=($!); done
for manager in managed alone; do run references "$manager" & parts+=($!); done
for part in "${parts[@]}"; do wait "$part"; done
{
  "${lean[@]}" --version
  echo "calls, answers, errors and mismatches of each row of the table of foreign calls:"
  grep -h '^ROW' "$work"/?.out | cut -f2- | sort
  echo "rows without a call:"
  sed -n 's/^{"\([^"]*\)".*/\1/p' "$work/rows.h" | sort | comm -23 - <(grep -h '^ROW' "$work"/?.out | cut -f2 | sort -u)
  echo "mismatches:"
  grep -h '^MISMATCH' "$work"/*.out || echo none
} > "$here/results/calls.txt"
{
  "${lean[@]}" --version
  for manager in managed alone; do echo "$manager:"; cat "$work/$manager.out"; done
} > "$here/results/references.txt"
if [ $# -gt 0 ]; then
  { "${lean[@]}" --version; python3 "$here/sources.py" "$work/rows.h" "$1"; } > "$here/results/sources.txt"
fi
