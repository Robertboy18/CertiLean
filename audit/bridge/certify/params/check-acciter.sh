#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# audit/bridge/certify/params/check-acciter.sh TREE WORK: compiles
# params/AccIter.v against the CompCert 3.18 library of TREE (built .vo files) in the directory
# WORK, and checks the Print Assumptions of each of its 16 lemmas and examples (the 6 of
# CountedLoop.up) with audit/bridge/scripts/check_assumptions.py in fail mode against
# compose/trusted-assumptions.txt.
# It also writes WORK/ClightAt.v with params/clightat.py from TREE's
# driver/Compiler.v and checks its provenance (the anchors, the pinned sha256 of the source), the
# file that the endpoint files compile (params/rows/, at a row, with chunks 1-7; not compiled here).
# Run by the certify gate block of audit/bridge/compose/run.sh. Exit 0 and one "ok" line, or 1.
set -u
tree=${1:?usage: check-acciter.sh TREE WORK}
work=${2:?usage: check-acciter.sh TREE WORK}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
list=$root/audit/bridge/compose/trusted-assumptions.txt
names="primiter_iter_irrel primiter_iterate_c_eq primiter_iterate_eq postorder_c_eq postorder_eq fix_generator_eq countedloop_up_rec_irrel countedloop_up_c_eq countedloop_up_eq primiter_iterate_c_computes primiter_iterate_at_10 postorder_c_computes postorder_at_graph3 countedloop_up_c_computes countedloop_up_at_3 inval_after_at_8"
inc="-R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $tree/$d compcert.$d"; done
rm -rf "$work" && mkdir -p "$work" && cp "$here/AccIter.v" "$work/" || { echo "params AccIter: FAILED (copy to $work)"; exit 1; }
cd "$work" || exit 1
# shellcheck disable=SC2086
rocq compile -q $inc -R . LeanCodegenParams AccIter.v > AccIter.log 2>&1 ||
  { cat AccIter.log; echo "params AccIter: FAILED (rocq compile AccIter.v, log $work/AccIter.log)"; exit 1; }
# one file per name: check_assumptions.py reads a log with exactly one Print Assumptions
for n in $names; do
  printf 'From LeanCodegenParams Require AccIter.\nPrint Assumptions LeanCodegenParams.AccIter.%s.\n' "$n" > "PA_$n.v"
  # shellcheck disable=SC2086
  rocq compile -q $inc -R . LeanCodegenParams "PA_$n.v" > "PA_$n.log" 2>&1 ||
    { cat "PA_$n.log"; echo "params AccIter: FAILED (Print Assumptions of $n)"; exit 1; }
  python3 "$root/audit/bridge/scripts/check_assumptions.py" "$list" "PA_$n.log" fail > "assumptions-$n.txt" 2>&1 ||
    { cat "assumptions-$n.txt"; echo "params AccIter: FAILED (Print Assumptions of $n in fail mode)"; exit 1; }
done
python3 "$here/clightat.py" gen "$tree" ClightAt.v > clightat.log 2>&1 &&
  python3 "$here/clightat.py" check "$tree" ClightAt.v >> clightat.log 2>&1 ||
  { cat clightat.log; echo "params AccIter: FAILED (params/clightat.py gen and check of $work/ClightAt.v from $tree)"; exit 1; }
echo "params AccIter: ok, AccIter.v compiled against $tree and its $(echo $names | wc -w) lemmas and examples in fail mode with 0 assumptions not in compose/trusted-assumptions.txt; $work/ClightAt.v generated from $tree/driver/Compiler.v and checked (sha256 $(sed -n 's/^.*sha256 \([0-9a-f]\{64\}\).*$/\1/p' ClightAt.v | head -1 | cut -c1-16))"
