#!/usr/bin/env bash
# Run from a trusted checkout. Only the two exports and the config go to Comparator.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ ${1:-} == --list ]]; then
  exec python3 audit/comparator/tasks.py --list
fi
if (( $# )); then
  out=$(python3 audit/comparator/tasks.py "$@")
  lake build CertiLean.Tactic.Decide CertiLean.Tactic.Axioms
  solution=Solution
else
  lake build CertiLeanTest.Decide.Kernel
  solution=CertiLeanTest.Decide.Kernel
  out="$PWD/.lake/comparator"
  mkdir -p "$out"
  cp audit/comparator/{Challenge.lean,comparator.json} "$out/"
fi
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean:."
cd "$out"
rm -f challenge.ndjson solution.ndjson
lean -o Challenge.olean Challenge.lean
if [[ $solution == Solution ]]; then
  lean -o Solution.olean Solution.lean
fi

# Match the extra roots of Lake.Check.compareIt in the pinned Lean 4.37 toolchain.
# Comparator compares kernel primitives even when the statement never mentions them.
targets=$(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
mapfile -t names <<<"$targets"
names+=(propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind)
leanexport Challenge -- "${names[@]}" > challenge.ndjson
leanexport "$solution" -- "${names[@]}" > solution.ndjson
echo "$out"
