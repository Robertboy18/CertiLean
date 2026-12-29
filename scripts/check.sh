#!/usr/bin/env bash
# Run the core checks, optionally comparing a built checkout supplied as the first argument.
set -euo pipefail
if (( $# > 1 )); then
  echo 'Usage: bash scripts/check.sh [built-checkout]' >&2
  exit 2
fi
root=$(git rev-parse --show-toplevel)
if (( $# )); then
  base=$(cd "$1" && pwd -P)
  test -d "$base/.lake/build/lib/lean/CertiLeanTest" || {
    echo 'Build the comparison checkout with CertiLeanTest first.' >&2
    exit 2
  }
fi
cd "$root"
python3 -IB scripts/layers.py
python3 -B -m unittest discover -s audit/corpus
python3 -B -m unittest discover -s scripts/site
python3 -B -m unittest discover -s audit/decide/native -p test_report.py
lake build CertiLean CertiLeanExamples CertiLeanCertify certify CertiLeanTest
for file in Axioms Tactic Toolchain Compiler Compiler/DeadLets Lake/{Replay,Module,Compute,Dependencies} Export NewEntries; do
  lake env lean "audit/$file.lean"
done
python3 -IB scripts/dups.py
if (( $# )); then
  out=$(mktemp -d)
  trap 'rm -f -- "$out/base.tsv" "$out/head.tsv" "$out/changes" "$out/statements-approved.txt"
        rmdir -- "$out"' EXIT
  # Use the same statement exporter for both environments.
  (cd "$base" && STATEMENTS_OUT="$out/base.tsv" lake env lean "$root/scripts/Statements.lean")
  STATEMENTS_OUT="$out/head.tsv" lake env lean scripts/Statements.lean
  # Require an explicit reason in this change. Historical exceptions can
  # neither authorize a fresh change nor fail the check for a kept theorem.
  python3 -IB - "$base" > "$out/changes" <<'PY'
from pathlib import Path
import sys

path = Path("scripts/statements-exceptions.txt")
prior = Path(sys.argv[1]) / path
known = set(prior.read_text().splitlines()) if prior.exists() else set()
for line in path.read_text().splitlines():
    if line not in known:
        print(line)
PY
  cp scripts/statements-approved.txt "$out/"
  python3 -IB scripts/statements.py "$out/base.tsv" "$out/head.tsv" \
    --exceptions "$out/changes" --base-commit "$(git -C "$base" rev-parse HEAD)"
  lake env lean --run scripts/Lost.lean "$base/.lake/build/lib/lean" "$root/.lake/build/lib/lean"
fi
