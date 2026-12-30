#!/usr/bin/env bash
# Compare contracts of the library with the runtime library of the Lean toolchain. Linux x86-64 only.
# Run it from the root of a built repository: bash audit/runtime/run.sh [SRC_RUNTIME]
# SRC_RUNTIME is the folder src/runtime of a checkout of Lean at the revision of the toolchain. With it the script also
# compares the C types and lists the state that each function can reach. LEAN is the command that runs Lean, by default
# `lake env lean`. The results replace those in audit/runtime/results. The script fails when a check does.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
read -ra lean <<< "${LEAN:-lake env lean}"
prefix=$("${lean[@]}" --print-prefix)
work=$(mktemp -d)
trap 'chmod -R u+rwx "$work"; rm -rf "$work"' EXIT
mkdir -p "$here/results"
"${lean[@]}" "$here/HeaderBodies.lean" > "$work/header-generated.c"
cc -O1 -fwrapv -std=gnu11 -I"$prefix/include" -I"$work" "$here/headers.c" -o "$work/headers"
"$work/headers" | tee "$here/results/headers.txt"
if [[ ${1:-} == --headers ]]; then exit 0; fi
# Lean writes its errors to standard output too.
"${lean[@]}" "$here/Rows.lean" > "$work/rows.h" || { cat "$work/rows.h" >&2; exit 1; }
for program in calls references tasks values; do
  cc -fPIC -O1 -std=gnu11 -Wno-incompatible-pointer-types -I"$prefix/include" -I"$work" -I"$here" \
    -c "$here/$program.c" -o "$work/$program.o"
  "$prefix/bin/leanc" -o "$work/$program" "$work/$program.o"
done
{ "${lean[@]}" --version; "$work/values"; } > "$here/results/values.txt"
# Run a program in a directory of its own. Status 1 says that it found a mismatch, any other that it stopped.
run() {
  local status=0
  mkdir "$work/$1.$2"
  "$work/$1" "$work/$1.$2" "$2" > "$work/$1.$2.out" || status=$?
  [ "$status" -le 1 ] || { echo "$1 $2 stopped with status $status" >&2; return "$status"; }
}
# The parts run side by side.
parts=()
for part in f h s u; do run calls "$part" & parts+=($!); done
for manager in managed alone; do run references "$manager" & parts+=($!); done
for part in "${parts[@]}"; do wait "$part"; done
# One worker thread, which the program holds while it reads the counts.
parts=()
for manager in managed alone; do LEAN_NUM_THREADS=1 run tasks "$manager" & parts+=($!); done
for part in "${parts[@]}"; do wait "$part"; done
{
  "${lean[@]}" --version
  echo "calls, answers, errors and mismatches of each row of the table of foreign calls:"
  grep -h '^ROW' "$work"/calls.?.out | cut -f2- | sort
  echo "rows without a call:"
  sed -n 's/^{"\([^"]*\)".*/\1/p' "$work/rows.h" | sort | comm -23 - <(grep -h '^ROW' "$work"/calls.?.out | cut -f2 | sort -u)
  echo "rows on tasks, promises and the event loop (see tasks.txt):"
  # Without the declarations of the C functions: only a use counts as a call.
  awk '/^extern/ {declares = 1} !declares; declares && /;$/ {declares = 0}' "$here/tasks.c" > "$work/uses.c"
  sed -n 's/^\/\/ \([^|]*\)|\([^|]*\)|.*/\1 \2/p' "$work/rows.h" | while read -r symbol name; do
    case "$name" in Lean.*|UInt64.*) grep -qw "$symbol" "$here/values.c"; continue;; esac
    grep -q "(void\*)$symbol," "$work/rows.h" || { grep -qw "$symbol" "$work/uses.c" && echo "$name" || echo "$name, without a call"; }
  done
  echo "mismatches:"
  grep -h '^MISMATCH' "$work"/calls.*.out || echo none
} > "$here/results/calls.txt"
for program in references tasks; do
  { "${lean[@]}" --version; for manager in managed alone; do echo "$manager:"; cat "$work/$program.$manager.out"; done
  } > "$here/results/$program.txt"
done
if [ $# -gt 0 ]; then
  { "${lean[@]}" --version; python3 "$here/sources.py" "$work/rows.h" "$1"; } > "$here/results/sources.txt"
fi
if grep -q '^MISMATCH' "$work"/*.out; then
  echo "the library differs from the contracts, see $here/results" >&2
  exit 1
fi
