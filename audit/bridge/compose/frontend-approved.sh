# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The approved-externals block of compose/run.sh.  Sourced by run.sh at $root, after the Satisfiable
# block (FrontendApproved.v loads Bridge.Satisfiable, the one copy of the external-semantics rows) and
# before FrontendTable.v, with run.sh's variables ($root, $work, $includes, $fe_includes_here,
# $time_cmd) and its pa_check; it runs in $root/$work and returns to $root.
#
# compose/CtorStore.v first, compiled here as Bridge.CtorStore: ctor_store_ok (Transport.ctor_store_sem
# meets CompCert's extcall_properties at lean_ctor_set's signature) with se0_vol and ctor_store_set,
# the one copy that FrontendApproved.v and FrontendTable.v load; its 3 lemmas in fail mode.
#
# compose/FrontendApproved.v, compiled here as Bridge.FrontendApproved beside FrontendEntry.v:
# the one table [approved] of approved externals (Transport.helper_rows: lean_alloc_ctor,
# lean_box_uint32, lean_ctor_set), the table of a row generated from it at the row's admitted
# externals (table_for, covers, table_for_fst, table_for_in, table_ok_sub, table_for_ok), the
# row form entry_approved_compiled (FrontendEntry.entry_table_compiled at table_for A; its one
# premise over external_functions_sem is FrontendEntry.table_ok approved), the regressions at
# the real tables (table_for_nil: a row without externals; covers_wrapof: WrapOf's three
# externals; covers_big: the pick row's lean_big_usize_to_nat is refused) and the non-vacuity
# approved_satisfiable (one semantics with extcall_properties, es_approved, meets table_ok
# approved stated over it, Satisfiable.table_ok_at; not at external_functions_sem), and why that premise stays a premise
# at external_functions_sem: approved_refused_empty (the semantics with no outcome,
# empty_sem at every name, has extcall_properties and does not meet it) and approved_independent
# (so CompCert's axiom external_functions_properties neither gives nor refutes it).  Every theorem in fail mode against
# compose/trusted-assumptions.txt, entry_approved_compiled against log/trusted-compiled.txt
# (with frontend/compiler-statement.txt).  The file has no copies of the rows; a module of it
# keeps the base-commit text of its former copies (ext_at, row_sem, rename_sem, table_ok_sem and
# their _use lemmas), each equal to its twin in Satisfiable.v, with the five
# theorems' base-commit statements as corollaries: its 13 lemmas and theorems in fail mode too.
cd "$root/$work" || exit 1
cp ../../audit/bridge/compose/CtorStore.v ../../audit/bridge/compose/FrontendApproved.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here CtorStore.v > log/CtorStore.log 2>&1 ||
  { echo "rocq CtorStore: FAILED (log: $work/log/CtorStore.log)"; tail -20 log/CtorStore.log; exit 1; }
echo "rocq CtorStore: ok, $(tail -1 log/CtorStore.log)"
cs_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\|Example\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/CtorStore.v)
[ "$(echo $cs_names)" = "se0_vol ctor_store_set ctor_store_ok" ] ||
  { echo "approved externals: expected se0_vol ctor_store_set ctor_store_ok in CtorStore.v, found: $(echo $cs_names)"; exit 1; }
ap_includes0=$includes
includes=$fe_includes_here
for name in $cs_names; do
  pa_check fail CtorStore "$name" "CtorStore_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ap_includes0
echo "the row of lean_ctor_set: ok, 3 lemmas of CtorStore.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $cs_names))"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here FrontendApproved.v > log/FrontendApproved.log 2>&1 ||
  { echo "rocq FrontendApproved: FAILED (log: $work/log/FrontendApproved.log)"; tail -20 log/FrontendApproved.log; exit 1; }
echo "rocq FrontendApproved: ok, $(tail -1 log/FrontendApproved.log)"
ap_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\|Example\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/FrontendApproved.v)
[ "$(echo $ap_names | wc -w)" -eq 17 ] ||
  { echo "approved externals: expected 17 theorems in FrontendApproved.v, found: $(echo $ap_names)"; exit 1; }
ap_before="ext_at_use row_sem_use rename_sem_use table_ok_sem_use ext_at_twin row_sem_twin rename_sem_twin
  table_ok_sem_twin es_approved_rows es_approved_rename approved_satisfiable approved_refused_empty approved_independent"
[ "$(sed -n 's/^  \(Theorem\|Lemma\|Corollary\|Example\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/FrontendApproved.v | tr '\n' ' ')" = "$(echo $ap_before) " ] ||
  { echo "approved externals: expected the 13 lemmas and theorems $(echo $ap_before) of FrontendApproved.Twin"; exit 1; }
for name in entry_approved_compiled approved_satisfiable approved_independent; do
  case " $(echo $ap_names) " in *" $name "*) ;; *) echo "approved externals: no theorem $name in FrontendApproved.v (found: $(echo $ap_names))"; exit 1 ;; esac
done
ap_includes0=$includes
includes=$fe_includes_here
ap_counts=""
for name in $ap_names; do
  ap_list=../../audit/bridge/compose/trusted-assumptions.txt
  [ "$name" = entry_approved_compiled ] && ap_list=log/trusted-compiled.txt
  pa_check fail FrontendApproved "$name" "FrontendApproved_$name" 1 "$ap_list" || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $ap_names; do
  ap_counts="$ap_counts $name $(sed -n '1s/^[^:]*: \([0-9]*\) assumptions.*/\1/p' "log/assumptions-FrontendApproved_$name.txt")"
done
# the statement gate's record of the base-commit statements
for name in $ap_before; do
  pa_check fail FrontendApproved "Twin.$name" "FrontendApproved_Twin_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $ap_before; do
  ap_counts="$ap_counts Twin.$name $(sed -n '1s/^[^:]*: \([0-9]*\) assumptions.*/\1/p' "log/assumptions-FrontendApproved_Twin_$name.txt")"
done
includes=$ap_includes0
echo "approved externals: ok, the one table approved and the rows' tables generated from it; $(echo $ap_names | wc -w) theorems of FrontendApproved.v and $(echo $ap_before | wc -w) of FrontendApproved.Twin in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (entry_approved_compiled: and frontend/compiler-statement.txt) (assumptions:$ap_counts)"
cd "$root" || exit 1
