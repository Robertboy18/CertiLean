# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# CallChainWrap's table of contracts: audit/compcert/SemKCallChain.v.  Sourced by run.sh at $root right after the
# SemKWrapOf block (SemKWrapOf.vo, SemKSimpl.vo, SemK.vo, HelperCtor.vo and HelperBodies.vo in
# $work; HelperExports.ExportCallChainWrap and ExportWrapOfWrap in $root/build/helper-exports),
# before SemKFront.v, which requires it (callchain_field_contracts, field_h_field_contracts).
# field_h bu ac cs cg ub se: the family of five-helper tables (lean_box_uint32, lean_alloc_ctor,
# lean_ctor_set, lean_ctor_get, lean_unbox with the contracts their bodies meet), at all
# identifiers and every symbol environment; field_h_inject_entries and field_h_inject: every contract
# of every member injects (SemKSimpl.k_inject; field_alloc_inject at every symbol environment);
# wrapof_h_field: SemKWrapOf.wrapof_h is the member at WrapOfWrap's identifiers.  callchain_h:
# the member at the identifiers of ccomp's export of CallChainWrap.c, the lean_box_uint32 entry
# at fresh_ident (an identifier the export does not define, fresh_ident_none at every program),
# so SemK.ext_table replaces exactly the export's four helpers (callchain_table, computed);
# callchain_inject_entries and callchain_inject its corollaries.  Every Theorem, Lemma and
# Corollary of the file is checked in fail mode against compose/trusted-assumptions.txt.
# Uses run.sh's root, work, includes, time_cmd and pa_check; restores includes and leaves the cwd
# at $root/$work.
# field_internalized_on, the family internalized at every program whose
# definitions at the five identifiers meet the five contracts (SemK.table_internalized_K), and
# callchain_internalized_on, its instance at SimplLocals' output of ccomp's export of
# CallChainWrap.c under K48 (HelperExports.CtorCallChainWrap.alloc_ctor_export_on), as
# SemKWrapOf.wrapof_internalized_on at WrapOfWrap's.
cd "$root/$work" || exit 1
cp ../../audit/compcert/SemKCallChain.v . || exit 1
skcc_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKCallChain.v > log/SemKCallChain.log 2>&1 ||
  { echo "rocq SemKCallChain: FAILED (log: $work/log/SemKCallChain.log)"; tail -30 log/SemKCallChain.log; exit 1; }
echo "rocq SemKCallChain: ok, $(tail -1 log/SemKCallChain.log)"
skcc_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/SemKCallChain.v)
for name in fold_max_ge fresh_ident_none field_alloc_inject field_h_inject_entries field_h_inject wrapof_h_field callchain_table callchain_inject_entries callchain_inject option_rel_none_l simpl_defmap_none field_internalized_on callchain_internalized_on; do
  case " $(echo $skcc_names) " in *" $name "*) ;; *) echo "callchain table of contracts: no theorem $name in SemKCallChain.v (found: $(echo $skcc_names))"; exit 1 ;; esac
done
skcc_counts=""
for name in $skcc_names; do
  pa_check fail SemKCallChain "$name" "SemKCallChain_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skcc_names; do
  skcc_counts="$skcc_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKCallChain_$name.txt" | tail -1)"
done
includes=$skcc_includes0
echo "callchain table of contracts: ok, field_h (all five identifiers and every symbol environment: field_h_inject_entries, field_h_inject; wrapof_h_field), callchain_h (callchain_table: the export's four helpers; callchain_inject_entries, callchain_inject), field_internalized_on and callchain_internalized_on (the family internalized at every program meeting the five contracts, its instance at SimplLocals' output of ccomp's export of CallChainWrap.c under K48; simpl_defmap_none, option_rel_none_l); $(echo $skcc_names | wc -w) theorems of SemKCallChain.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skcc_counts)"
