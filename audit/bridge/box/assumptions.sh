#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The assumption gate of the Box import (Rocq, then Python):
#   BOX_INCLUDES="<rocq -R/-Q/-I options>" audit/bridge/box/assumptions.sh DIR KEY MODULE THEOREM LIST...
# In DIR: writes PA_KEY.v (`Require MODULE.` and `Print Assumptions THEOREM.`), compiles it to
# PA_KEY.log, writes KEY.trusted (the LISTs, one after the other), LOC_KEY.v (one Rocq Locate per
# import flag of the log that KEY.trusted does not name, after `Require MODULE.`) and compiles it
# to LOC_KEY.log, and runs ../scripts/check_assumptions.py in fail mode to assumptions-KEY.txt, so
# an import flag under a module alias is accepted only as the script accepts it (Locate resolves it
# to a listed kernel name) and every other assumption outside the lists, a section variable
# included, fails.  Prints one line, `assumptions KEY: ok, THEOREM, <n> assumptions, ...` or
# `assumptions KEY: FAILED, THEOREM, ...` naming every assumption outside the lists; exits 1 when it
# fails.  box/run.sh calls it on each imported run theorem (LIST compose/trusted-assumptions.txt) and
# on each boxed application (and frontend/compiler-statement.txt).
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
usage="usage: assumptions.sh DIR KEY MODULE THEOREM LIST..."
dir=${1:?$usage} key=${2:?$usage} module=${3:?$usage} theorem=${4:?$usage}
shift 4
[ $# -gt 0 ] || { echo "$usage"; exit 2; }
includes=${BOX_INCLUDES:--R . Bridge}
lists=
for l in "$@"; do
  [ -s "$l" ] || { echo "assumptions $key: FAILED, the list $l is missing"; exit 1; }
  lists="$lists $(cd "$(dirname "$l")" && pwd)/$(basename "$l")"
done
check=$root/audit/bridge/scripts/check_assumptions.py
cd "$dir"
# shellcheck disable=SC2086
cat $lists > "$key.trusted"
printf 'Require %s.\nPrint Assumptions %s.\n' "$module" "$theorem" > "PA_$key.v"
# shellcheck disable=SC2086
command rocq compile -test-mode -w -all $includes "PA_$key.v" > "PA_$key.log" 2>&1 ||
  { echo "assumptions $key: FAILED, $dir/PA_$key.v does not compile: $(grep -m1 -A3 '^Error' "PA_$key.log" | tr '\n' ' ' | cut -c1-300)"; exit 1; }
python3 "$check" --locate-queries "$key.trusted" "PA_$key.log" "$module" > "LOC_$key.v" ||
  { echo "assumptions $key: FAILED, $(tr '\n' ' ' < "LOC_$key.v" | cut -c1-300)"; exit 1; }
sed -i "1s/.*/Require $module./" "LOC_$key.v"
: > "LOC_$key.log"
if grep -q '^Locate ' "LOC_$key.v"; then
  # shellcheck disable=SC2086
  command rocq compile -test-mode -w -all $includes "LOC_$key.v" > "LOC_$key.log" 2>&1 ||
    { echo "assumptions $key: FAILED, $dir/LOC_$key.v does not compile"; exit 1; }
fi
if python3 "$check" "$key.trusted" "PA_$key.log" fail "LOC_$key.log" > "assumptions-$key.txt"; then
  echo "assumptions $key: ok, $theorem, $(head -1 "assumptions-$key.txt" | sed 's/^[^:]*: //; s/ not in [^ ]* / not in the lists /'):$(echo "$@" | sed 's|[^ ]*/audit/bridge/||g; s|^| |')"
else
  echo "assumptions $key: FAILED, $theorem, not in the lists ($*): $(sed 1d "assumptions-$key.txt" | grep -v '^  alias ' | sed 's/^ *//' | tr '\n' ' ' | cut -c1-600)"
  exit 1
fi
