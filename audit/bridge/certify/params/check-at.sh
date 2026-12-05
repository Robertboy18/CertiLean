# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# E30 at one P, sourced by compose/run.sh
# after compose/wrapof-bridge.sh and before compose/semk-at.sh (SemKRow.v is semk-rowc.sh's,
# at step 4's instance, and no compose file loads steps 1-3's).  P is the row WrapOf of params/rowgen/rows.txt: the
# Parameters that ccomp records at WrapOfWrap.c (helper_exports.sh's build/helper-exports, the C
# whose export is HelperExports.ExportWrapOfWrap), which the AsmBridge stage (check-asmbridge.sh,
# HELPER_EXPORTS) records with run-row.sh and compiles as LeanCodegenParams.Endpoint_WrapOf.Row.
# Make(P), the compose bridge and the equation sit on one instance: WrapOfBridge.WrapOfBridge Row's
# own AsmBridge (its .M), since two applications of a functor do not share its inductive types and
# opaque constants (Constprop, Allocation and Tunneling are not convertible across
# instances).  So the equation is proved at that instance:
#   1. rowgen.py at WrapOf <tmp> W Bridge.WrapOfBridge.WrapOfBridge Bridge regenerates
#      params/at/RowW*_WrapOf.v (WI := WrapOfBridge Row, RowW := WI.M, and the chain of
#      rowgen/RowC*.v.in at RowW); each must equal the committed file byte for byte;
#   2. rocq compile in fail mode (-test-mode, every warning an error) of those files and of
#      params/at/WrapOfRow.v (export_eq, e30_at_row: RowW.Compiler.transf_clight_program
#      HelperExports.ExportWrapOfWrap.prog = OK asm13, wrapof_main_compiled_row(_at_false):
#      WI.wrapof_main_compiled_at with that equation discharged, and wrapof_export_compiled_row:
#      WI.wrapof_export_compiled_at the same way), in $work (logical name Bridge,
#      beside WrapOfBridge.vo), with helper-exports, the front end and the stage's set
#      $root/build/bridge/certify/asmbridge-gate/all (LeanCodegenParams);
#   3. Print Assumptions in fail mode of every Theorem, Lemma and Corollary of these files against
#      log/trusted-compiled.txt (compose/trusted-assumptions.txt and frontend/compiler-statement.txt).
#   4. WrapOf's export and its release row at
#      ONE instance, the release row's Endpoint_WrapOf.RowC (= AsmBridge.AsmBridge(Row).CA.M, where
#      rows/RowCClight_WrapOf.v proves clight_asm_eq and row_release_C): clightback.py gen-at writes
#      $work/BackRowWrapOf.v (a build artifact: ClightBack's text and BackAt.v's back_correct_at at
#      the AsmBridge instance Endpoint_WrapOf.RowAB itself, module aliases; the certify-row line that
#      wrapof-bridge.sh's step 1b anticipates) and check-at compares it with the text from CERT_TREE;
#      params/at/WrapOfRowC.v (e30_at_rowC, back_correct_rowC, wrapof_main_compiled_rowC(_at_false),
#      wrapof_export_compiled_rowC, wrapof_release_and_export_rowC) is compiled in fail mode, and
#      BackRowWrapOf's two lemmas and every Theorem, Lemma and Corollary of WrapOfRowC.v are checked
#      in fail mode against log/trusted-compiled.txt.
# Uses run.sh's root, work, ft_includes0, fe_dir, tree, time_cmd and pa_check (and its OCAMLPATH: the
# files load the plugin through WrapOfBridge's Requires); restores includes to ft_includes0 and the
# cwd to $root.
cd "$root/$work" || exit 1
at_dir=$root/audit/bridge/certify/params/at
at_files="RowWAt_WrapOf RowWVal_WrapOf RowWPass6_WrapOf RowWPass7_WrapOf RowWPass8_WrapOf RowWPass9_WrapOf
  RowWPass10_WrapOf RowWRtl_WrapOf RowWClight_WrapOf"
rm -rf at-gen && mkdir at-gen || exit 1
python3 "$root/audit/bridge/certify/params/rowgen.py" at WrapOf at-gen W Bridge.WrapOfBridge.WrapOfBridge Bridge > log/rowgen-at.log 2>&1 ||
  { cat log/rowgen-at.log; echo "E30 at one P: rowgen.py at FAILED"; exit 1; }
at_gen=$(cd at-gen && ls *.v | sed 's/\.v$//' | sort | tr '\n' ' ')
[ "$at_gen" = "$(echo $at_files | tr ' ' '\n' | sort | tr '\n' ' ')" ] ||
  { echo "E30 at one P: rowgen.py at wrote $at_gen, check-at.sh compiles $(echo $at_files)"; exit 1; }
for at_f in $at_files; do
  cmp -s "at-gen/$at_f.v" "$at_dir/$at_f.v" ||
    { diff "at-gen/$at_f.v" "$at_dir/$at_f.v" | head -20; echo "E30 at one P: params/at/$at_f.v differs from rowgen.py at"; exit 1; }
done
cp "$at_dir"/RowW*_WrapOf.v "$at_dir/WrapOfRow.v" . || exit 1
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams"
for at_f in $at_files WrapOfRow; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $at_f.v > log/$at_f.log 2>&1 ||
    { echo "rocq $at_f: FAILED (log: $work/log/$at_f.log)"; tail -30 log/$at_f.log; exit 1; }
  echo "rocq $at_f: ok, $(tail -1 log/$at_f.log)"
done
for at_n in export_eq e30_at_row wrapof_main_compiled_row wrapof_main_compiled_row_at_false wrapof_export_compiled_row; do
  grep -Eq "^(Theorem|Corollary) $at_n( |$)" WrapOfRow.v || { echo "E30 at one P: no theorem $at_n in WrapOfRow.v"; exit 1; }
done
grep -Eq "^(Theorem|Lemma) clight_asm_eq( |$)" RowWClight_WrapOf.v || { echo "E30 at one P: no clight_asm_eq in RowWClight_WrapOf.v"; exit 1; }
at_names=""
for at_f in $at_files WrapOfRow; do
  for at_n in $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' $at_f.v); do
    pa_check fail "$at_f" "$at_n" "${at_f}_$at_n" 1 log/trusted-compiled.txt || exit 1
    at_names="$at_names $at_f.$at_n"
  done
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "E30 at one P: ok, rowgen.py at WrapOf = params/at ($(echo $at_files | wc -w) files), $(echo $at_files WrapOfRow | wc -w) files in fail mode, $(echo $at_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for at_k in $at_names; do printf ' %s %s' "${at_k#*.}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$at_k" | tr '.' '_').txt" | tail -1)"; done))"
# 4. WrapOf's export at the release row's instance Endpoint_WrapOf.RowC
at4_cert=${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}
at4_args="BackRowWrapOf Endpoint_WrapOf.Row Endpoint_WrapOf.RowAB Endpoint_WrapOf"
# shellcheck disable=SC2086
python3 ../../audit/bridge/compose/clightback.py gen-at "$tree" BackRowWrapOf.v $at4_args > log/clightback-at-wrapof.log 2>&1 &&
  python3 ../../audit/bridge/compose/clightback.py check-at "$at4_cert" BackRowWrapOf.v $at4_args >> log/clightback-at-wrapof.log 2>&1 ||
  { cat log/clightback-at-wrapof.log; echo "E30 at the release row's instance: clightback.py gen-at BackRowWrapOf FAILED"; exit 1; }
cp "$at_dir/WrapOfRowC.v" . || exit 1
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams"
for at_f in BackRowWrapOf WrapOfRowC; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $at_f.v > log/$at_f.log 2>&1 ||
    { echo "rocq $at_f: FAILED (log: $work/log/$at_f.log)"; tail -30 log/$at_f.log; exit 1; }
  echo "rocq $at_f: ok, $(tail -1 log/$at_f.log)"
done
for at_n in e30_at_rowC back_correct_rowC wrapof_main_compiled_rowC wrapof_main_compiled_rowC_at_false wrapof_export_compiled_rowC wrapof_release_and_export_rowC; do
  grep -Eq "^(Theorem|Corollary) $at_n( |$)" WrapOfRowC.v || { echo "E30 at the release row's instance: no theorem $at_n in WrapOfRowC.v"; exit 1; }
done
at4_names="BackRowWrapOf:BackRowWrapOf.simpl_locals_eq BackRowWrapOf:BackRowWrapOf.back_correct_at"
for at_n in $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' WrapOfRowC.v); do
  at4_names="$at4_names WrapOfRowC:$at_n"
done
for at_k in $at4_names; do
  pa_check fail "${at_k%%:*}" "${at_k#*:}" "$(echo "$at_k" | tr ':.' '__')" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "E30 at the release row's instance: ok, clightback.py gen-at BackRowWrapOf at Endpoint_WrapOf.RowAB (and check-at at CERT_TREE), BackRowWrapOf.v and params/at/WrapOfRowC.v in fail mode, $(echo $at4_names | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for at_k in $at4_names; do printf ' %s %s' "${at_k#*:}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$at_k" | tr ':.' '__').txt" | tail -1)"; done))"
cd "$root" || exit 1
