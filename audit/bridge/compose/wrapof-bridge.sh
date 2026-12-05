# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# WrapOf through Make(P), sourced by run.sh right after
# the AsmBridge stage (check-asmbridge.sh), whose compiled set
# $root/build/bridge/certify/asmbridge-gate/all (LeanCodegenParams: chunks 1-7, ClightAt,
# CompilerParams, AsmBridge, and Bridge1, which that stage compiles as a dependency of
# rows/BridgeRow_*.v; checked first) it loads; the work dir's FrontendTable.vo and WrapOfExport.vo
# are their blocks'.
#   1. compose/clightback.py gen writes $work/ClightBack.v from $tree's driver/Compiler.v (through
#      clightat.py's text, pinned sha256; a build artifact, never committed) and its check compares
#      it with the text from $tree and from CERT_TREE;
#   1b. clightback.py gen-at writes, for each line NAME P AB [LIB...] of $wb_at, $work/NAME.v:
#      ClightBack's text and BackAt.v's back_correct_at at the AsmBridge instance AB that another
#      file creates (module aliases: its names are the instance's), and check-at compares it with
#      the text from CERT_TREE (AsmBridge.v's own StockBridge; a certify row's
#      Endpoint_<row>.RowAB is one more line once Make(Row)'s equation at ExportWrapOfWrap.prog is
#      proved there);
#   2. rocq compile in fail mode (-test-mode, every warning an error) of ClightBack.v, BackAt.v
#      (back_correct_at: Make(P)'s backend from SimplLocals' output on, at CompCert's Asm, for every
#      P), the gen-at files, and WrapOfBridge.v (wrapof_main_compiled_at and
#      wrapof_export_compiled_at: FrontendTable.wrapof_main_compiled's and
#      WrapOfExport.wrapof_export_compiled's statements with Make(P)'s equation and the two
#      agreements, for every P; wrapof_main_compiled_stockbridge at StockBridge's equation);
#   3. Print Assumptions in fail mode against log/trusted-compiled.txt (compose/trusted-assumptions.txt
#      and frontend/compiler-statement.txt) of the functor theorems at their Stock instances and
#      of the Stock theorems.
#   4. the WrapOf route's one compatible witness: the
#      WrapOfExport block above checks WrapOfExport.v's wrapof_route_satisfiable (es_store inits
#      meets wrapof_route_premises inits: premises (1)-(3), (5), (6) of wrapof_main_compiled and
#      K38 alloc_ctor_externals, with extcall_properties at every name and signature) and
#      wrapof_route_premises_use, wrapof_route_premises_of (the bundle at external_functions_sem
#      is exactly the route's premises) in fail mode; here $work/WrapOfRouteCheck.v (a build artifact)
#      restates wrapof_route_satisfiable's statement with the bundle written out, and at
#      external_functions_sem feeds the bundle to WrapOfExport.wrapof_export_compiled and to
#      SemKExport.wrapof_export_behaves_narrow (K38), compiled and its three examples'
#      Print Assumptions in fail mode against log/trusted-compiled.txt.  Satisfiability of the
#      joint premise set, not a discharge at external_functions_sem.
# Uses run.sh's root, work, tree, ft_includes0, fe_dir, time_cmd and pa_check; restores includes
# to ft_includes0 and the cwd to $root.
cd "$root/$work" || exit 1
wb_set=$root/build/bridge/certify/asmbridge-gate/all
for wb_v in CompilerParams CompCertP7 AsmBridge Bridge1; do
  [ -f "$wb_set/$wb_v.vo" ] ||
    { echo "WrapOf through Make(P): $wb_set/$wb_v.vo is missing (the AsmBridge stage's set)"; exit 1; }
done
wb_cert=${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}
python3 ../../audit/bridge/compose/clightback.py gen "$tree" ClightBack.v > log/clightback-gen.log 2>&1 &&
  python3 ../../audit/bridge/compose/clightback.py check "$tree" ClightBack.v >> log/clightback-gen.log 2>&1 &&
  python3 ../../audit/bridge/compose/clightback.py check "$wb_cert" ClightBack.v >> log/clightback-gen.log 2>&1 ||
  { cat log/clightback-gen.log; echo "WrapOf through Make(P): clightback.py FAILED"; exit 1; }
wb_at="BackStockBridge CompilerParams.Stock AsmBridge.StockBridge CompilerParams"
wb_atf=
while read -r wb_n wb_p wb_ab wb_libs; do
  [ -n "$wb_n" ] || continue
  # shellcheck disable=SC2086
  python3 ../../audit/bridge/compose/clightback.py gen-at "$tree" $wb_n.v $wb_n $wb_p $wb_ab $wb_libs >> log/clightback-gen.log 2>&1 &&
    python3 ../../audit/bridge/compose/clightback.py check-at "$wb_cert" $wb_n.v $wb_n $wb_p $wb_ab $wb_libs >> log/clightback-gen.log 2>&1 ||
    { cat log/clightback-gen.log; echo "WrapOf through Make(P): clightback.py gen-at $wb_n FAILED"; exit 1; }
  wb_atf="$wb_atf $wb_n"
done <<EOF
$wb_at
EOF
cp ../../audit/bridge/compose/BackAt.v ../../audit/bridge/compose/WrapOfBridge.v . || exit 1
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $wb_set LeanCodegenParams"
for wb_f in ClightBack BackAt $wb_atf WrapOfBridge; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $wb_f.v > log/$wb_f.log 2>&1 ||
    { echo "rocq $wb_f: FAILED (log: $work/log/$wb_f.log)"; tail -20 log/$wb_f.log; exit 1; }
  echo "rocq $wb_f: ok, $(tail -1 log/$wb_f.log)"
done
wb_names="BackAt:StockBackAt.simpl_locals_eq BackAt:StockBackAt.back_correct_at BackAt:agreement_at_stock
  BackAt:back_correct_at_stock WrapOfBridge:StockWrapOf.wrapof_main_compiled_at
  WrapOfBridge:wrapof_main_compiled_at_stock WrapOfBridge:StockWrapOf.wrapof_export_compiled_at
  $(for wb_n in $wb_atf; do printf ' %s:%s.back_correct_at' $wb_n $wb_n; done) WrapOfBridge:wrapof_main_compiled_stockbridge"
for wb_n in $wb_names; do
  pa_check fail "${wb_n%%:*}" "${wb_n#*:}" "$(echo "$wb_n" | tr ':.' '__')" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
cat > WrapOfRouteCheck.v <<'WBV'
(* Generated by audit/bridge/compose/wrapof-bridge.sh; a
   build artifact, never committed. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib AST Events Smallstep Behaviors.
From compcert Require Errors Integers Asm Compiler.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.EvalExpr Bridge.ImportStep Bridge.NamesWrapOfWrap Bridge.Satisfiable Bridge.FrontendTable.
Require Bridge.HelperCtor Bridge.WrapOfExport Bridge.SemKExport.
Require HelperExports.ExportWrapOfWrap.
From Frontend Require Transport Globals Temps.

(** WrapOfExport.wrapof_route_satisfiable with the bundle written out: one semantics, CompCert's
    [extcall_properties] at every name and signature, the six premises of the route that name it. *)
Example wrapof_route_statement : forall inits : list string,
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  LeanRuntimeContracts ES /\ ModuleInitializerContracts inits ES /\
  (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error ES) /\
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) Frontend.Transport.helper_rows) /\
  Bridge.Satisfiable.rename_at ES
    (Frontend.Temps.sw_app
       (Frontend.Temps.sw_build (Bridge.FrontendTable.export_pairs Bridge.NamesWrapOfWrap.names) nil))
    (fun ef => In ef Bridge.FrontendTable.wrapof_A) /\
  Bridge.HelperCtor.alloc_ctor_externals ES.
Proof. exact Bridge.WrapOfExport.wrapof_route_satisfiable. Qed.

(** At CompCert's semantics the bundle gives [WrapOfExport.wrapof_export_compiled] its five premises (1)-(3), (5), (6). *)
Example wrapof_route_feeds_export (inits : list string) tp :
  Bridge.WrapOfExport.wrapof_route_premises inits external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros J FB C.
  destruct (Bridge.WrapOfExport.wrapof_route_premises_use inits J) as (Rc & Mi & Rh & ROWS & EX & _).
  exact (Bridge.WrapOfExport.wrapof_export_compiled inits init_box0 mark_scalar (fun _ _ => False) tp
    Rc Mi (Rh _) FB ROWS EX C).
Qed.

(** ... and [SemKExport.wrapof_export_behaves_narrow] its premise K38 ([alloc_ctor_externals external_functions_sem]). *)
Example wrapof_route_feeds_narrow (inits : list string) tp :
  Bridge.WrapOfExport.wrapof_route_premises inits external_functions_sem ->
  Bridge.EvalExpr.Box Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr 7)).
Proof.
  intros J FB C.
  destruct (Bridge.WrapOfExport.wrapof_route_premises_use inits J) as (_ & _ & _ & _ & _ & K).
  exact (Bridge.SemKExport.wrapof_export_behaves_narrow K FB tp C).
Qed.
WBV
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes WrapOfRouteCheck.v > log/WrapOfRouteCheck.log 2>&1 ||
  { echo "rocq WrapOfRouteCheck: FAILED (log: $work/log/WrapOfRouteCheck.log)"; tail -20 log/WrapOfRouteCheck.log; exit 1; }
echo "rocq WrapOfRouteCheck: ok, $(tail -1 log/WrapOfRouteCheck.log)"
wr_names="wrapof_route_statement wrapof_route_feeds_export wrapof_route_feeds_narrow"
for wr_n in $wr_names; do
  pa_check fail WrapOfRouteCheck "$wr_n" "WrapOfRouteCheck_$wr_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "WrapOf route, one compatible witness: ok, WrapOfRouteCheck.v in fail mode (WrapOfExport.wrapof_route_satisfiable restated; the bundle at external_functions_sem feeds WrapOfExport.wrapof_export_compiled and SemKExport.wrapof_export_behaves_narrow), $(echo $wr_names | wc -w) examples with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for wr_n in $wr_names; do printf ' %s %s' "$wr_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-WrapOfRouteCheck_$wr_n.txt" | tail -1)"; done)); satisfiability, not a discharge at external_functions_sem"
includes=$ft_includes0
echo "WrapOf through Make(P): ok, clightback.py gen, gen-at ($wb_atf) and $(grep -c "^clightback: ok" log/clightback-gen.log) checks (TREE, CERT_TREE), ClightBack.v BackAt.v$(printf ' %s.v' $wb_atf) WrapOfBridge.v in fail mode, $(echo $wb_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for wb_n in $wb_names; do printf ' %s %s' "${wb_n#*:}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$wb_n" | tr ':.' '__').txt" | tail -1)"; done))"
cd "$root" || exit 1
