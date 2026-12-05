# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# SemK through Make(P) at one backend instance, sourced by run.sh right after
# audit/bridge/certify/params/check-at.sh;
# it loads compose/wrapof-bridge.sh's WrapOfBridge.vo (Bridge, in $work) and the AsmBridge set
# $root/build/bridge/certify/asmbridge-gate/all (LeanCodegenParams).
#   1. compose/SemKAt.v applies no backend functor (BackAt, ClightBack, AsmBridge, WrapOfBridge,
#      CompCertP7.Make): the functor SemKAt (PARAMS) (BA : BackOf PARAMS) takes its instance,
#      StockSemKAt is it at WrapOfBridge.StockWrapOf.BA; the line is checked here (compose/SemKRow.v
#      is compose/semk-rowc.sh's, after SemKRowC_WrapOf.v; its RowSemKAt is at the release row's
#      instance);
#   2. rocq compile in fail mode (-test-mode, every warning an error) of SemKAt.v (route_K_at and
#      wrapof_export_behaves_narrow_at, every P and instance; wrapof_export_behaves_narrow_at_stock;
#      under K48 HelperCtor.alloc_ctor_externals_on: wrapof_export_behaves_narrow_at_on and
#      wrapof_export_behaves_narrow_at_stock_on, with the K38 forms their corollaries by
#      alloc_ctor_externals_on_of; make_step_at (the Make(P) step once
#      for every program: a property of every tp that simulates SimplLocals' output of p holds at
#      every tp that BA.M compiles p to, by BA.back_correct_at), wrapof_export_behaves_narrow_at_on
#      its instance, and its instance at ccomp's export of CallChainWrap.c,
#      callchain_export_behaves_narrow_at_on (SemKExport.callchain_export_behaves_back_on: K48, E50
#      and K15's Make(P) form) with callchain_export_behaves_narrow_at_stock_on at StockSemKAt);
#      then, for the statement gate of K42, compose/SemKAtStockCopy.v: the gate's fixed text of
#      wrapof_export_behaves_narrow_at_stock at StockSemKAtCopy.BA.M, the file's one backend
#      application BA := BackAt CompilerParams.Stock (checked here);
#   3. Print Assumptions in fail mode against log/trusted-compiled.txt (compose/trusted-assumptions.txt
#      and frontend/compiler-statement.txt) of every Theorem, Lemma and Corollary of the two files:
#      the functor's at StockSemKAt, the others by name; a theorem of any of them not in the list
#      fails the block.
# Uses run.sh's root, work, ft_includes0, fe_dir, time_cmd and pa_check; restores includes to
# ft_includes0 and the cwd to $root.
cd "$root/$work" || exit 1
cp ../../audit/bridge/compose/SemKAt.v ../../audit/bridge/compose/SemKAtStockCopy.v . || exit 1
for ska_f in WrapOfBridge WrapOfExport BackAt; do
  [ -f "$ska_f.vo" ] || { echo "SemK through Make(P): $work/$ska_f.vo is missing (check-at.sh, wrapof-bridge.sh, run.sh)"; exit 1; }
done
# || true: grep -c exits 1 at a count of 0, and run.sh's set -eu would stop there without a message
ska_apps=$(grep -cE '(BackAt\.BackAt|ClightBack\.ClightBack|AsmBridge\.AsmBridge|WrapOfBridge\.WrapOfBridge|CompCertP7\.Make) ' SemKAt.v || true)
[ "$ska_apps" -eq 0 ] || { echo "SemK through Make(P): $ska_apps backend functor applications in SemKAt.v (expected 0)"; exit 1; }
grep -qx 'Module StockSemKAt := SemKAt CompilerParams.Stock Bridge.WrapOfBridge.StockWrapOf.BA.' SemKAt.v ||
  { echo "SemK through Make(P): StockSemKAt is not at the row instance"; exit 1; }
ska_apps=$(grep -cE '(BackAt\.BackAt|ClightBack\.ClightBack|AsmBridge\.AsmBridge|WrapOfBridge\.WrapOfBridge|CompCertP7\.Make) ' SemKAtStockCopy.v || true)
[ "$ska_apps" -eq 1 ] && grep -qx 'Module BA := Bridge.BackAt.BackAt CompilerParams.Stock.' SemKAtStockCopy.v ||
  { echo "SemK through Make(P): SemKAtStockCopy.v has $ska_apps backend functor applications (expected 1, BA := BackAt CompilerParams.Stock)"; exit 1; }
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams"
for ska_f in SemKAt SemKAtStockCopy; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $ska_f.v > log/$ska_f.log 2>&1 ||
    { echo "rocq $ska_f: FAILED (log: $work/log/$ska_f.log)"; tail -30 log/$ska_f.log; exit 1; }
  echo "rocq $ska_f: ok, $(tail -1 log/$ska_f.log)"
done
ska_names="SemKAt:StockSemKAt.route_K_at SemKAt:StockSemKAt.make_step_at
  SemKAt:StockSemKAt.wrapof_export_behaves_narrow_at_on
  SemKAt:StockSemKAt.wrapof_export_behaves_narrow_at SemKAt:StockSemKAt.callchain_export_behaves_narrow_at_on
  SemKAt:wrapof_export_behaves_narrow_at_stock_on SemKAt:callchain_export_behaves_narrow_at_stock_on
  SemKAt:wrapof_export_behaves_narrow_at_stock
  SemKAtStockCopy:wrapof_export_behaves_narrow_at_stock_copy"
ska_fun=$(sed -n '/^Module SemKAt /,/^End SemKAt\./s/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/SemKAt:StockSemKAt.\2/p' SemKAt.v)
ska_top=$(sed '/^Module SemKAt /,/^End SemKAt\./d' SemKAt.v | sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/SemKAt:\2/p')
ska_s54=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/SemKAtStockCopy:\2/p' SemKAtStockCopy.v)
[ "$(echo $ska_fun $ska_top $ska_s54 | tr ' ' '\n' | sort | tr '\n' ' ')" = "$(echo $ska_names | tr ' ' '\n' | sort | tr '\n' ' ')" ] ||
  { echo "SemK through Make(P): the theorems of SemKAt.v and SemKAtStockCopy.v ($(echo $ska_fun $ska_top $ska_s54)) are not those checked ($(echo $ska_names))"; exit 1; }
for ska_n in $ska_names; do
  pa_check fail "${ska_n%%:*}" "${ska_n#*:}" "$(echo "$ska_n" | tr ':.' '__')" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "SemK through Make(P) at one backend instance: ok, SemKAt.v with 0 backend functor applications (StockSemKAt at WrapOfBridge.StockWrapOf.BA; SemKRow.v is compose/semk-rowc.sh's), in fail mode; route_K_at and wrapof_export_behaves_narrow_at (every P and instance; the old wrapof_export_behaves_narrow the corollary of SemKExport.wrapof_export_behaves_back at back_correct), wrapof_export_behaves_narrow_at_stock, and SemKAtStockCopy.v's wrapof_export_behaves_narrow_at_stock_copy (the earlier wrapof_export_behaves_narrow_at_stock word for word at StockSemKAtCopy.BA.M, BA := BackAt CompilerParams.Stock); wrapof_export_behaves_narrow_at_on and wrapof_export_behaves_narrow_at_stock_on, the two under K48 HelperCtor.alloc_ctor_externals_on external_functions_sem (mi_malloc only at the sizes mi_malloc_size_ok accepts) in place of K38, through SemKExport.wrapof_export_behaves_back_on, with wrapof_export_behaves_narrow_at and wrapof_export_behaves_narrow_at_stock their corollaries by alloc_ctor_externals_on_of; make_step_at (the Make(P) step, every program), wrapof_export_behaves_narrow_at_on its instance, callchain_export_behaves_narrow_at_on at ccomp's export of CallChainWrap.c (SemKExport.callchain_export_behaves_back_on at make_step_at; K48, E50 and K15's Make(P) form) and callchain_export_behaves_narrow_at_stock_on (StockSemKAt, both agreements eq_refl; Make(Stock)'s equation OPEN); $(echo $ska_names | wc -w) theorems in fail mode with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for ska_n in $ska_names; do printf ' %s %s' "${ska_n#*:}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$ska_n" | tr ':.' '__').txt" | tail -1)"; done))"
cd "$root" || exit 1
