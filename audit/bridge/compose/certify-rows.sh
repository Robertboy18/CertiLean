# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# compose/run.sh's last two blocks, sourced by run.sh at the repository root right after
# compose/back-asm.sh, with run.sh's root, work and tree: the certify release record and
# helper_exports.sh --rows at every certify row.  The second runs, and ends, in run.sh's work
# directory ($root/$work).

# The certify release record,
# audit/bridge/certify/run.sh release (audit/bridge/certify/release.py).  For every row of the certify
# table one column per item of FrontendEntry.entry_compiled at the row: runs (the Lean run
# theorem BridgeCertifyEntry.<S>_runs that the certify block's lean step checked; the Rocq run
# premise Box Runs unimported), the five Rocq checks (entry_check_b, entry_chain_b, check_tags,
# check_rn, side_b && noext_b: the kernel-checked lemmas of the row's
# build/frontend/c4/Entry<rowid>.v that the C block above compiled, the .vo not older than any
# input its .glob and Load/Lean Import commands name), the conditional theorem
# <tag>_entry_compiled (compiled, its raw PA_ log rechecked now against
# compose/trusted-assumptions.txt and frontend/compiler-statement.txt), the compilation equation
# (open unless a named Qed theorem proves it), the release application and the assembly theorem
# (every premise discharged, or conditional); or what fails first.  The release application
# : per row with its five checks kernel-checked, the generated
# build/bridge/certify/release/Release<rowid>.v, FrontendEntry.entry_compiled applied at
# exactly those five lemmas with Box Runs and the compilation equation as its only hypotheses,
# compiled by run.sh release (Rocq, with c5.sh's options) and its Print Assumptions in fail mode
# against log/trusted-compiled.txt (RELEASE_TRUSTED).  Report mode: a row without its
# conditional theorem or its five checks is printed (the c5 table's must-pass list above decides
# which rows must pass); a generated application that fails (exit 3) and inconsistent inputs
# (exit 2: a lemma stated otherwise than for the row, an entry of another constant, an Admitted,
# a Lean axiom outside the three) fail the block.
rel_rc=0
RELEASE_TRUSTED=$work/log/trusted-compiled.txt sh audit/bridge/certify/run.sh release > build/bridge/certify/release-gate.log 2>&1 || rel_rc=$?
grep '^release row' build/bridge/certify/release-gate.log | grep -v ': conditional theorem checked; ' | cut -c1-600 || true
[ "$rel_rc" -le 1 ] && [ -f build/bridge/certify/release.txt ] ||
  { tail -5 build/bridge/certify/release-gate.log; echo "release record: FAILED, exit $rel_rc (3: a release application fails; 2: inconsistent inputs; log: build/bridge/certify/release-gate.log)"; exit 1; }
cp build/bridge/certify/release.txt "$work/log/release.txt"
echo "release record: $([ "$rel_rc" -eq 0 ] && echo 'ok, every row with its conditional theorem and its release application checked' || echo 'report mode, a row without its conditional theorem or its five checks'), $(tail -1 build/bridge/certify/release.txt | sed 's/^# release ([^)]*): //' | cut -c1-1200)"

# Last: helper_exports.sh --rows, the steps of
# helper_exports.sh, --ctor and --adm (export, helper bodies, alloc_ctor_export, export_check,
# export_internalize_on, export_route) at each row of audit/bridge/certify/entries.txt,
# at the include form at the row's ENTRY of the row's C file build/frontend/c/<S>.c
# (audit/bridge/frontend/EmitRows.lean).  One line per row: passed (its five theorems in fail
# mode against compose/trusted-assumptions.txt), failed with its first failing step, or not
# reached (no C file).  A missing input fails the block (it needs helper_exports.sh --adm
# above), and so does a row that fails or is not reached.
cd "$root/$work"
COMPCERT_TREE=$tree sh ../../audit/compcert/helper_exports.sh --rows . > log/helper-exports-rows.txt 2>&1 ||
  { tail -20 log/helper-exports-rows.txt; echo "admitted calls at the certify rows: FAILED (log: $work/log/helper-exports-rows.txt)"; exit 1; }
grep '^row ' log/helper-exports-rows.txt | cut -c1-600
rows_sum=$(tail -1 log/helper-exports-rows.txt | sed 's/^helper_exports.sh --rows: //')
case "$rows_sum" in
  *"; failed 0: none; not reached 0: none") ;;
  *) echo "admitted calls at the certify rows: FAILED, a row failed or was not reached: $rows_sum"; exit 1 ;;
esac
echo "admitted calls at the certify rows: ok, $rows_sum"
