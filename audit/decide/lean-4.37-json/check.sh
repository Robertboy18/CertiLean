#!/usr/bin/env bash
# Run from any directory with the Lean 4.37.0 release on PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean --version | grep -F 'version 4.37.0,'
# Keep the same Lean after leaving the checkout where elan finds lean-toolchain.
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
src="$prefix/src/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p src/Lean/Data/Json src/Std/Internal/Parsec
cp "$src"/Lean/Data/Json/{Basic,Parser,Printer}.lean src/Lean/Data/Json/
cp "$src"/Std/Internal/Parsec/String.lean src/Std/Internal/Parsec/
patch -p1 < "$here/lean-4.37-json.patch"
# Use isolated module names, keeping declaration names and goal statements intact.
# Avoid loading a stock Lean.Json and a patched Lean.Json in the same environment.
export LEAN_PATH=$PWD
cp src/Std/Internal/Parsec/String.lean W.lean
cp src/Lean/Data/Json/Basic.lean B.lean
sed 's/^public import Lean.Data.Json.Basic$/public import B/;s/^public import Std.Internal.Parsec$/public import W/' src/Lean/Data/Json/Parser.lean >P.lean
sed 's/^public import Lean.Data.Json.Basic$/public import B/' src/Lean/Data/Json/Printer.lean >Q.lean
for mod in W B P Q; do lean -o "$mod.olean" "$mod.lean"; done
cp "$here/Goals.lean" .
lean Goals.lean | tee proofs.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' proofs.log)" = 8
# Optionally load CertiLean and the stock JSON implementation alongside the patch.
# Rename only the patched symbols to avoid loading duplicate declarations.
if [[ -n ${CERTILEAN:-} ]]; then
  python3 "$here/shadow.py"
  mkdir compare
  for m in B P Q; do cp "$m.lean.test" "compare/$m.lean";done
  cp "$here/Diff.lean" ShadowFast.lean Shadow.lean compare/
  cd compare
  export LEAN_PATH="$PWD:$CERTILEAN/.lake/build/lib/lean"
  for m in B P Q; do lean -o "$m.olean" "$m.lean";done
  lean --run Diff.lean
  lean ShadowFast.lean | tee fast.log
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' fast.log)" = 8
  if [[ ${CHECK_CLIGHT:-0} == 1 ]]; then lean Shadow.lean; fi
fi
