#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The generality measure of `certify --bridge` (README.md of audit/bridge/certify, section "The
# generality measure"): a Python driver over the certify executable, not a theorem. For each
# module named (by default every module of the corpus reports audit/corpus/out with a certified
# row in the release scope of scope.py, `requests.py modules`), one certify run with one
# `--bridge <f> <point>` request per certified function of the module's corpus report
# (`requests.py rows`; the point `<row>:0` per parameter, `Points.lean`), as audit/corpus/run.sh
# runs the module: from the repository root with `--package leanCodegen` for a module of
# audit/corpus/repository.txt, from the toolchain's source directory otherwise. Each run has the
# time cap `--cap SECONDS` (default 3600); `--jobs N` workers (default 1) take the next module of
# the list ordered by the seconds of their corpus run, longest first (`requests.py order`, `xargs
# -P`). The logs go
# to <work>/log (default work directory build/bridge/measure; `--work DIR`), with the exit code
# and the seconds of each run in <work>/log/<M>.exit; the modules a run writes go to
# <work>/lean/<M>. The fingerprint of the inputs (the tree's commit, the last commit that changed
# its Lean sources, each with `+uncommitted` when the sources differ from it, the SHA-256 of the
# certify executable, the corpus revision and the module list) is written to
# <work>/fingerprint/<list hash> and printed; its `requests` is the number of
# rows requested (the rows file <work>/rows-<list hash>.json, the inventory), and `points` the
# number of POINT lines. The exit code of Points.lean goes to <work>/points-<list hash>.exit:
# when it fails, the rows it printed are still run, and summary.py counts every row without a
# POINT line as failed. A second call with other modules and the same work directory adds to the
# measure (the logs of other modules stay); a module of both calls is run again, and summary.py
# counts its requests once, from the later run, when the two calls agree on the sources, the
# certify executable, the corpus and the cap and request the same rows, and fails them otherwise.
# summary.py then counts the requests, bridged (in a run that published its bridge module:
# also next to a refused request, Bridge.run publishing per request), lean only, checked
# (in a run that refused another request and wrote no module), refused by class and
# failed, over the whole work directory, and the script exits with its code: non-zero when a
# request failed (its run did not complete: no exit record, the cap, an exit code other than 0
# with no refusal or 1 with one, no bridge summary, exit 0 without the published module; no POINT
# line; the row names no constant; no line in the log), a refusal is in no class, or the
# fingerprints disagree. Needs `lake build certify` first. Run
# from anywhere in the repository:
#
#   audit/bridge/certify/measure/measure.sh [--jobs N] [--cap SECONDS] [--work DIR] [MODULE ...]
set -eu
# Names like `utf8DecodeChar?.assemble₁` are passed unquoted below: no globbing.
set -f

root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
here="$root/audit/bridge/certify/measure"
jobs=1
cap=3600
work="$root/build/bridge/measure"
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) jobs=$2; shift 2 ;;
    --cap) cap=$2; shift 2 ;;
    --work) work=$2; shift 2 ;;
    *) break ;;
  esac
done
if [ $# -gt 0 ]; then
  modules=$(python3 "$here/requests.py" order "$@")
else
  modules=$(python3 "$here/requests.py" order $(python3 "$here/requests.py" modules))
fi

certify="$root/.lake/build/bin/certify"
if [ ! -x "$certify" ]; then
  echo "measure: $certify is missing (lake build certify)" >&2
  exit 2
fi
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
sources="$(lake env lean --print-prefix)/src/lean"
inputs="LeanCodegen LeanCodegen.lean LeanCodegenCertify tests lakefile.lean lean-toolchain lake-manifest.json"
commit=$(git rev-parse --short=12 HEAD)
# shellcheck disable=SC2086
lean=$(git log -1 --format=%H -- $inputs | cut -c1-12)
# shellcheck disable=SC2086
if [ -n "$(git status --porcelain -- $inputs)" ]; then
  commit="$commit+uncommitted"
  lean="$lean+uncommitted"
fi
binary=$(sha256sum "$certify" | cut -c1-16)
list=$(printf '%s\n' $modules | sha256sum | cut -c1-12)
mkdir -p "$work/log" "$work/lean" "$work/fingerprint"
# The work directory as an absolute path: certify runs a module of the toolchain from its sources
# ($sources), so a relative `--work` put that module's bridge files under the sources.
work=$(cd "$work" && pwd)
rows="$work/rows-$list.json"
points="$work/points-$list.tsv"
python3 "$here/requests.py" rows "$rows" $modules
points_code=0
lake env lean --run "$here/Points.lean" "$rows" > "$points" || points_code=$?
echo "$points_code" > "$work/points-$list.exit"
if [ "$points_code" -ne 0 ]; then
  echo "measure: Points.lean exit $points_code: the rows with the point ? and the rows after its" \
    "last POINT line are not requested, and summary.py counts them failed"
fi
revision=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$rows")
{
  echo "tree $commit"
  echo "sources $lean"
  echo "certify $binary"
  echo "corpus $revision"
  echo "modules $list $(printf '%s\n' $modules | wc -l): $(echo $modules)"
  echo "requests $(python3 -c 'import json, sys; print(len(json.load(open(sys.argv[1]))["rows"]))' "$rows")"
  echo "points $(grep -c '^POINT' "$points" || true)"
  echo "cap $cap"
} > "$work/fingerprint/$list"
sed 's/^/measure: /' "$work/fingerprint/$list"
for module in $modules; do
  rm -rf "$work/log/$module.log" "$work/log/$module.exit" "$work/lean/$module"
done

# Run module $1 with its requests and record the exit code and the seconds.
measure_module() {
  set -f
  module=$1
  flags=$(awk -F'\t' -v m="$module" '$1 == "POINT" && $2 == m && $4 != "?" { printf " --bridge %s %s", $3, $4 }' \
    "$points")
  if grep -qx "$module" "$root/audit/corpus/repository.txt"; then
    directory=$root
    package="--package leanCodegen"
  else
    directory=$sources
    package=
  fi
  start=$(date -u +%s)
  code=0
  # shellcheck disable=SC2086
  (cd "$directory" && timeout -k 30 "$cap" "$certify" $flags --bridge-dir "$work/lean/$module" \
    $package "$module") > "$work/log/$module.log" 2>&1 || code=$?
  seconds=$(( $(date -u +%s) - start ))
  echo "$code $seconds $list" > "$work/log/$module.exit"
  echo "measure: $module exit $code ${seconds}s"
}

# The workers: each takes the next module of the list.
export -f measure_module
export root sources certify cap work list points
printf '%s\n' $modules | xargs -d '\n' -P "$jobs" -I '{}' bash -c 'measure_module "$1"' _ '{}' ||
  echo "measure: xargs exit $?"
python3 "$here/summary.py" "$work"
