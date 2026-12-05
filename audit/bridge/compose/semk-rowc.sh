# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# SemKAt's export theorem at a release row's own instance, Make(Row) = Endpoint_<M>.RowC, sourced
# by run.sh right after compose/semk-at.sh, whose SemKAt.vo (Bridge,
# in $work) it loads with callchain-table.sh's CallChainImport.vo, the helper exports
# ($root/build/helper-exports, HelperExports) and the AsmBridge set
# $root/build/bridge/certify/asmbridge-gate/all (LeanCodegenParams: Endpoint_<M>, RowVal_<M>,
# RowCClight_<M> of params/rows, written by rowgen.py from params/rowgen/rows.txt).
#   1. compose/semkrowc.py check: each compose/SemKRowC_<M>.v is semkrowc.py's text for its line of
#      compose/semkrowc.txt (every M a row of rows.txt; THEOREM's statement in SemKAt.v's functor as
#      the file uses it; a named E30 the one theorem of its file that states Make(Row)'s equation),
#      and no other SemKRowC_*.v exists; skc_files below is BackRow<M> for each of semkrowc.py's
#      backrows (E30 `-`) and SemKRowC_<M> for each of its rows, in its order;
#   2. per backrow, clightback.py gen-at TREE BackRow<M>.v BackRow<M> Endpoint_<M>.Row
#      Endpoint_<M>.RowAB Endpoint_<M> (a build artifact: BackAt.v's back_correct_at at the
#      AsmBridge instance Endpoint_<M>.RowAB itself, module aliases, so BackRow<M>.M is
#      Endpoint_<M>.RowC) and check-at at CERT_TREE; at another row (WrapOf, E30
#      WrapOfRowC.e30_at_rowC) BackRow<M>.vo and E30's module are the block's that compiles E30's
#      file (params/check-at.sh step 4), checked here; SemKRowC_<M>.v applies no backend functor
#      (BackAt, ClightBack, AsmBridge, WrapOfBridge, CompCertP7.Make), only SemKAt (PARAMS) (BA) at
#      (Endpoint_<M>.Row, BackRow<M>), checked here;
#   3. rocq compile in fail mode (-test-mode, every warning an error) of BackRow<M>.v (backrows) and
#      SemKRowC_<M>.v: e30_at_rowC (backrows: Make(Row)'s equation at RowC for ccomp's export, from
#      the row's clight_asm_eq: K42 at the stage program, at this instance), export_behaves_rowC_on
#      (SemKAt's export theorem at RowSemKAt: K48 and the row's Box, E50 or K11, remain; K15 not
#      used), export_behaves_rowC_at_false, release_and_export_rowC (the row's forward simulation and
#      the export's behaviour at the same asm13); then
#      compose/SemKRow.v, after SemKRowC_WrapOf.v: wrapof_export_behaves_row (K13 at ccomp's export
#      of WrapOfWrap.c under K38, SemKRowC_WrapOf's export_behaves_rowC_at_false at
#      HelperCtor.alloc_ctor_externals_on_of) and wrapof_export_behaves_row_route (the same with
#      the bundle WrapOfExport.wrapof_route_premises for K38);
#   4. Print Assumptions in fail mode against log/trusted-compiled.txt of the backrows' BackRow<M>'s
#      two lemmas, every Theorem, Lemma and Corollary of SemKRowC_<M>.v (by name: the four above at
#      a backrow, the three after e30_at_rowC at another) and of SemKRow.v (the two above).
# Scope: one program per row (ccomp's export of the row's stage program), one P, one asm13, at the
# row's RowC.  Uses run.sh's root, work, tree, ft_includes0, fe_dir, time_cmd and pa_check; restores
# includes to ft_includes0 and the cwd to $root.
cd "$root/$work" || exit 1
skc_set=$root/build/bridge/certify/asmbridge-gate/all
skc_cert=${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}
skc_files="BackRowCallChain SemKRowC_CallChain SemKRowC_WrapOf"
skc_thms="e30_at_rowC export_behaves_rowC_on export_behaves_rowC_at_false release_and_export_rowC"
skc_thms_e30="export_behaves_rowC_on export_behaves_rowC_at_false release_and_export_rowC"
skc_semkrow="wrapof_export_behaves_row wrapof_export_behaves_row_route"
python3 ../../audit/bridge/compose/semkrowc.py check > log/semkrowc.log 2>&1 ||
  { cat log/semkrowc.log; echo "SemK at a release row's instance: semkrowc.py check FAILED"; exit 1; }
skc_rows=$(python3 ../../audit/bridge/compose/semkrowc.py rows) || exit 1
skc_back=" $(python3 ../../audit/bridge/compose/semkrowc.py backrows) " || exit 1
skc_e30=" $(python3 ../../audit/bridge/compose/semkrowc.py e30mods) " || exit 1
skc_want=$(for skc_m in $skc_rows; do case "$skc_back" in *" $skc_m "*) printf '%s ' "BackRow$skc_m";; esac; printf '%s ' "SemKRowC_$skc_m"; done | sed 's/ $//')
[ "$skc_files" = "$skc_want" ] ||
  { echo "SemK at a release row's instance: skc_files ($skc_files) is not $skc_want (BackRow<M> at semkrowc.py's backrows, SemKRowC_<M> at its rows: $skc_rows)"; exit 1; }
for skc_v in SemKAt HelperCtor EvalExpr WrapOfExport; do
  [ -f "$skc_v.vo" ] || { echo "SemK at a release row's instance: $work/$skc_v.vo is missing (semk-at.sh, run.sh)"; exit 1; }
done
skc_names=""
for skc_m in $skc_rows; do
  for skc_v in "Endpoint_$skc_m" "RowVal_$skc_m" "RowCClight_$skc_m"; do
    [ -f "$skc_set/$skc_v.vo" ] || { echo "SemK at a release row's instance: $skc_set/$skc_v.vo is missing (check-asmbridge.sh)"; exit 1; }
  done
  case "$skc_back" in
    *" $skc_m "*)
      skc_args="BackRow$skc_m Endpoint_$skc_m.Row Endpoint_$skc_m.RowAB Endpoint_$skc_m"
      # shellcheck disable=SC2086
      python3 ../../audit/bridge/compose/clightback.py gen-at "$tree" "BackRow$skc_m.v" $skc_args > "log/clightback-at-$skc_m.log" 2>&1 &&
        python3 ../../audit/bridge/compose/clightback.py check-at "$skc_cert" "BackRow$skc_m.v" $skc_args >> "log/clightback-at-$skc_m.log" 2>&1 ||
        { cat "log/clightback-at-$skc_m.log"; echo "SemK at a release row's instance: clightback.py gen-at BackRow$skc_m FAILED"; exit 1; }
      skc_t=$skc_thms
      skc_names="$skc_names BackRow$skc_m:BackRow$skc_m.simpl_locals_eq BackRow$skc_m:BackRow$skc_m.back_correct_at";;
    *)
      skc_f30=$(echo "$skc_e30" | tr ' ' '\n' | sed -n "s/^$skc_m://p")
      for skc_v in "BackRow$skc_m" "$skc_f30"; do
        [ -n "$skc_f30" ] && [ -f "$skc_v.vo" ] || { echo "SemK at a release row's instance: $work/$skc_v.vo (row $skc_m, E30's module ${skc_f30:-none}) is missing (params/check-at.sh)"; exit 1; }
      done
      grep -qx "Require Bridge.$skc_f30." "../../audit/bridge/compose/SemKRowC_$skc_m.v" ||
        { echo "SemK at a release row's instance: SemKRowC_$skc_m.v does not Require Bridge.$skc_f30"; exit 1; }
      skc_t=$skc_thms_e30;;
  esac
  cp "../../audit/bridge/compose/SemKRowC_$skc_m.v" . || exit 1
  # (grep -c exits 1 at the expected count 0: `|| true`, or run.sh's set -e would stop run.sh here)
  skc_apps=$(grep -cE '(BackAt\.BackAt|ClightBack\.ClightBack|AsmBridge\.AsmBridge|WrapOfBridge\.WrapOfBridge|CompCertP7\.Make) ' "SemKRowC_$skc_m.v" || true)
  [ "$skc_apps" -eq 0 ] && grep -qx "Module RowSemKAt := Bridge.SemKAt.SemKAt Row Bridge.BackRow$skc_m.BackRow$skc_m." "SemKRowC_$skc_m.v" ||
    { echo "SemK at a release row's instance: SemKRowC_$skc_m.v has $skc_apps backend functor applications (expected 0) or no RowSemKAt at BackRow$skc_m"; exit 1; }
  skc_have=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' "SemKRowC_$skc_m.v" | tr '\n' ' ' | sed 's/ $//')
  [ "$skc_have" = "$skc_t" ] ||
    { echo "SemK at a release row's instance: the theorems of SemKRowC_$skc_m.v ($skc_have) are not those checked ($skc_t)"; exit 1; }
  for skc_n in $skc_t; do skc_names="$skc_names SemKRowC_$skc_m:$skc_n"; done
done
# compose/SemKRow.v, after SemKRowC_WrapOf.v, whose
# export_behaves_rowC_at_false it uses; no backend functor application and no module of its own
cp ../../audit/bridge/compose/SemKRow.v . || exit 1
skc_apps=$(grep -cE '(BackAt\.BackAt|ClightBack\.ClightBack|AsmBridge\.AsmBridge|WrapOfBridge\.WrapOfBridge|CompCertP7\.Make|SemKAt\.SemKAt) ' SemKRow.v || true)
skc_have=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' SemKRow.v | tr '\n' ' ' | sed 's/ $//')
[ "$skc_apps" -eq 0 ] && [ "$skc_have" = "$skc_semkrow" ] && grep -qx 'Require Bridge.SemKRowC_WrapOf Bridge.WrapOfExport.' SemKRow.v ||
  { echo "SemK at a release row's instance: SemKRow.v has $skc_apps backend or SemKAt functor applications (expected 0), theorems $skc_have (expected $skc_semkrow) or no Require of SemKRowC_WrapOf"; exit 1; }
skc_files="$skc_files SemKRow"
for skc_n in $skc_semkrow; do skc_names="$skc_names SemKRow:$skc_n"; done
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $skc_set LeanCodegenParams"
for skc_f in $skc_files; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $skc_f.v > log/$skc_f.log 2>&1 ||
    { echo "rocq $skc_f: FAILED (log: $work/log/$skc_f.log)"; tail -30 log/$skc_f.log; exit 1; }
  echo "rocq $skc_f: ok, $(tail -1 log/$skc_f.log)"
done
for skc_k in $skc_names; do
  pa_check fail "${skc_k%%:*}" "${skc_k#*:}" "$(echo "$skc_k" | tr ':.' '__')" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "SemK at a release row's instance: ok, rows $skc_rows: semkrowc.py check, clightback.py gen-at BackRow<M> at Endpoint_<M>.RowAB (and check-at at CERT_TREE) at the rows$skc_back(E30 -; at the others BackRow<M> and E30's module of params/check-at.sh:$skc_e30), BackRow<M>.v and SemKRowC_<M>.v in fail mode (RowSemKAt := SemKAt Row BackRow<M>, 0 backend functor applications; e30_at_rowC at E30 -: Make(Row)'s equation at Endpoint_<M>.RowC for ccomp's export, from the row's clight_asm_eq, at WrapOf CERT's WrapOfRowC.e30_at_rowC; export_behaves_rowC_on: SemKAt's export theorem there, K48 and the row's Box (E50, K11) remain, K15 not used; export_behaves_rowC_at_false; release_and_export_rowC: the row's forward simulation and the export's behaviour at the same asm13; one program, one P, one instance per row), SemKRow.v in fail mode (wrapof_export_behaves_row: export_behaves_rowC_at_false at WrapOf under K38; wrapof_export_behaves_row_route: the same at the route bundle), $(echo $skc_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for skc_k in $skc_names; do printf ' %s %s' "${skc_k#*:}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$skc_k" | tr ':.' '__').txt" | tail -1)"; done))"
cd "$root" || exit 1
