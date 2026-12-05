# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# ExportStage's table theorem at every export of the helper generator, sourced by run.sh at $root right after compose/wrapof-bridge.sh, with ExportStage.vo (Bridge, in
# $work) and the helper exports' Check<X>.vo and Ctor<X>.vo ($root/build/helper-exports):
#   1. compose/export_tables.py test (the generator's unit test: a mixed table of exports);
#   2. export_tables.py gen writes $work/ExportTables.v from $root/build/helper-exports (the exports
#      of audit/compcert/helper_exports.sh's `mods=` line), and export_tables.py check compares the
#      tracked compose/ExportTables.v with it (a stale tracked file fails here);
#   3. rocq compile in fail mode of ExportTables.v (one theorem <x>_table per export but WrapOfWrap.c's,
#      whose theorem is ExportStage.wrapof_t3_table: ExportStage.export_table_bodies at the export's
#      table h3k by the tactic export_table3 where the export has the three bodies, and
#      ExportStage.export_table2_bodies at its table h2k by export_table2 where it has no
#      lean_box_uint32; after each <x>_table its route, the Corollary <x>_table_route: ExportStage.table_route
#      at <x>_table and SemK.ext_table_only);
#   4. Print Assumptions in fail mode against compose/trusted-assumptions.txt of every Theorem of
#      ExportTables.v (its Corollaries <x>_table_route against log/trusted-compiled.txt, which adds
#      frontend/compiler-statement.txt, as FrontendTable.wrapof_linked_route in run.sh) and of ExportStage.v's earlier statement texts (export_raw3,
#      wrapof_t3_find and wrapof_t3_twin, and the old table wrapof_t3, equal to the new);
#      ExportStage.v's general table lemmas
#      (export_table2_bodies, table_bodies_entries and the three entries box_uint32_entry,
#      alloc_ctor_entry and ctor_set_entry) are checked in fail mode by run.sh's ExportStage block,
#      which requires their names; here their reports must exist (not checked twice).
# Uses run.sh's root, work, ft_includes0, fe_dir, time_cmd and pa_check; restores includes to
# ft_includes0 and the cwd to $root.
cd "$root/$work" || exit 1
[ -f ExportStage.vo ] || { echo "export tables: $work/ExportStage.vo is missing"; exit 1; }
python3 ../../audit/bridge/compose/export_tables.py test > log/export-tables.log 2>&1 &&
  python3 ../../audit/bridge/compose/export_tables.py gen "$root/build/helper-exports" > ExportTables.v 2>> log/export-tables.log &&
  python3 ../../audit/bridge/compose/export_tables.py check "$root/build/helper-exports" ../../audit/bridge/compose/ExportTables.v >> log/export-tables.log 2>&1 ||
  { cat log/export-tables.log; echo "export tables: export_tables.py FAILED"; exit 1; }
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes ExportTables.v > log/ExportTables.log 2>&1 ||
  { echo "rocq ExportTables: FAILED (log: $work/log/ExportTables.log)"; tail -30 log/ExportTables.log; exit 1; }
echo "rocq ExportTables: ok, $(tail -1 log/ExportTables.log)"
et_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' ExportTables.v)
[ -n "$et_names" ] || { echo "export tables: ExportTables.v has no theorem"; exit 1; }
et_tables=$(sed -n 's/^Theorem \([a-z0-9]*_table\) .*/\1/p' ExportTables.v)
et_routes=$(sed -n 's/^Corollary \([a-z0-9]*_table_route\) .*/\1/p' ExportTables.v)
[ "$(echo $et_routes)" = "$(for et_n in $et_tables; do printf '%s_route ' "$et_n"; done | sed 's/ $//')" ] ||
  { echo "export tables: the routes ($(echo $et_routes)) are not one per table theorem ($(echo $et_tables))"; exit 1; }
[ -s log/trusted-compiled.txt ] ||
  { echo "export tables: no log/trusted-compiled.txt (written before compiled_checks)"; exit 1; }
for et_n in $et_names; do
  case $et_n in
    *_table_route) pa_check fail ExportTables "$et_n" "ExportTables_$et_n" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail ExportTables "$et_n" "ExportTables_$et_n" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
et_stage="export_table2_bodies table_bodies_entries box_uint32_entry alloc_ctor_entry ctor_set_entry"
for et_n in $et_stage; do
  [ -s "log/assumptions-ExportStage_$et_n.txt" ] ||
    { echo "export tables: no fail-mode check of ExportStage.$et_n (run.sh's ExportStage block)"; exit 1; }
done
et_before="export_raw3 wrapof_t3_find wrapof_t3_twin"
for et_n in $et_before; do
  pa_check fail ExportStage "Twin.$et_n" "ExportStage_Twin_$et_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "export tables: ok, $(grep -c '^export_tables: ok' log/export-tables.log) check, $(echo $et_names | wc -w) theorems of ExportTables.v ($(echo $et_routes | wc -w) routes <x>_table_route against log/trusted-compiled.txt too), $(echo $et_stage | wc -w) of ExportStage (run.sh's ExportStage block) and $(echo $et_before | wc -w) of ExportStage.Twin in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$(for et_n in $et_names; do printf ' %s %s' "$et_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-ExportTables_$et_n.txt" | tail -1)"; done; for et_n in $et_stage; do printf ' %s %s' "$et_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-ExportStage_$et_n.txt" | tail -1)"; done; for et_n in $et_before; do printf ' Twin.%s %s' "$et_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-ExportStage_Twin_$et_n.txt" | tail -1)"; done))"
cd "$root" || exit 1
