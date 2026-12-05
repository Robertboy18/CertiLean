# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# K13 at ccomp's export with K38 at the runtime model, sourced by run.sh right after
# audit/bridge/compose/alloc-model.sh, whose AllocModel.vo
# (Bridge, in $work) it loads with compose/semk-rowc.sh's SemKRowC_WrapOf.vo:
#   1. rocq compile in fail mode of compose/SemKRowModel.v (wrapof_export_behaves_row_model_ctor:
#      SemKRowC_WrapOf's export_behaves_rowC_at_false (K48) with AllocModel's model_linked_ctor
#      external_functions_sem in its place, by alloc_ctor_externals_on_of_model_ctor;
#      wrapof_export_behaves_row_model: SemKRow's wrapof_export_behaves_row with AllocModel's
#      model_linked_on external_functions_sem in place of K38, its corollary by
#      model_linked_ctor_of_on), with semk-at.sh's include set; the
#      file loads the rocq-lean-import plugin (through ImportStep), whose META requires the OCaml
#      library yojson, so OCAMLPATH must name a directory with yojson/META, as compose.sh sets
#      it (audit/bridge/README.md);
#   2. Print Assumptions in fail mode against log/trusted-compiled.txt (the theorem applies
#      CompCert's pass proofs, through SemKRowC_WrapOf) of every Theorem, Lemma and Corollary of the file.
# Uses run.sh's root, work, ft_includes0, fe_dir, time_cmd and pa_check; restores includes to
# ft_includes0 and the cwd to $root.
cd "$root/$work" || exit 1
for skm_f in AllocModel SemKRowC_WrapOf; do
  [ -f $skm_f.vo ] || { echo "SemK row at the runtime model: $work/$skm_f.vo is missing"; exit 1; }
done
cp ../../audit/bridge/compose/SemKRowModel.v . || exit 1
skm_yo=
for skm_d in $(echo "${OCAMLPATH:-}" | tr ':' ' '); do [ -f "$skm_d/yojson/META" ] && skm_yo=$skm_d; done
[ -n "$skm_yo" ] || { echo "SemK row at the runtime model: no yojson/META on OCAMLPATH (${OCAMLPATH:-unset}); the rocq-lean-import plugin needs it (audit/bridge/README.md)"; exit 1; }
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend -R $root/build/bridge/certify/asmbridge-gate/all LeanCodegenParams"
for skm_f in SemKRowModel; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $skm_f.v > log/$skm_f.log 2>&1 ||
    { echo "rocq $skm_f: FAILED (log: $work/log/$skm_f.log)"; tail -30 log/$skm_f.log; exit 1; }
  echo "rocq $skm_f: ok, $(tail -1 log/$skm_f.log)"
done
skm_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' SemKRowModel.v)
[ "$(echo $skm_names)" = "wrapof_export_behaves_row_model_ctor wrapof_export_behaves_row_model" ] ||
  { echo "SemK row at the runtime model: the theorems of SemKRowModel.v ($(echo $skm_names)) are not those checked (wrapof_export_behaves_row_model_ctor wrapof_export_behaves_row_model)"; exit 1; }
for skm_n in $skm_names; do
  pa_check fail SemKRowModel "$skm_n" "SemKRowModel_$skm_n" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
skm_count=$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-SemKRowModel_wrapof_export_behaves_row_model.txt | tail -1)
skm_count_ctor=$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-SemKRowModel_wrapof_export_behaves_row_model_ctor.txt | tail -1)
includes=$ft_includes0
echo "SemK row at the runtime model: ok, SemKRowModel.v in fail mode; wrapof_export_behaves_row_model_ctor (SemKRowC_WrapOf's export_behaves_rowC_at_false, K48, with model_linked_ctor external_functions_sem, K47 at alloc_ctor_call_on, in its place, by AllocModel's alloc_ctor_externals_on_of_model_ctor; SATISFIABLE by model_linked_ctor_counter) with $skm_count_ctor assumptions and wrapof_export_behaves_row_model (SemKRow's wrapof_export_behaves_row with model_linked_on external_functions_sem, K47, in place of K38; the corollary of wrapof_export_behaves_row_model_ctor by model_linked_ctor_of_on; K11 and the two agreements K44 remain; K47 SATISFIABLE by model_linked_on_satisfiable, OPEN at external_functions_sem) with $skm_count assumptions, none outside log/trusted-compiled.txt"
cd "$root" || exit 1
