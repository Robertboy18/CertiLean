#!/usr/bin/env bash
# Run from a trusted checkout. Only the two exports and the config go to Comparator.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build CertiLeanTest.Decide.Kernel
export PATH="$(lean --print-prefix)/bin:$PATH"
out="$PWD/.lake/comparator"
mkdir -p "$out"
cp audit/comparator/{Challenge.lean,comparator.json} "$out/"
export LEAN_PATH="$PWD/.lake/build/lib/lean:."
cd "$out"
lean -o Challenge.olean Challenge.lean

# Match the extra roots of Lake.Check.compareIt in the pinned Lean 4.37 toolchain.
# Comparator compares kernel primitives even when the statement never mentions them.
names=(CertiLean.Tactic.DecideTests.{pow_lt,uint8_facts,all_fact}
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind)
leanexport Challenge -- "${names[@]}" > challenge.ndjson
leanexport CertiLeanTest.Decide.Kernel -- "${names[@]}" > solution.ndjson
