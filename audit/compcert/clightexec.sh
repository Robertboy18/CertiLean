#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Check audit/compcert/ClightExec.v (the functional Clight interpreter
# and its soundness against CompCert 3.18's Clight.step1),
# audit/compcert/DeterminateTermination.v (unique behaviour of a
# determinate semantics, transport of a Clight termination to Asm) and
# audit/compcert/LeanRuntimeContracts.v (the runtime contracts, their
# model, the contract oracle and the internal lean_run_main; it imports the
# generated audit/compcert/LeanHeaderConstants.v) with coqc, and
# print `Print Assumptions` of their main lemmas:
#
#   COMPCERT_TREE=/path/to/CompCert audit/compcert/clightexec.sh
#
# COMPCERT_TREE is a CompCert 3.18 tree (x86_64-linux, Rocq 9.2.0) whose .vo
# files and ClightBackendSemantics.vo (audit/compcert/README.md) are built; it
# is used read-only. coqc must be on PATH.
# The files are compiled
# under build/clightexec of this repository.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
# The tree is identified by its path, not by `ccomp -version` (the v3.18
# release prints 3.17; audit/compcert/README.md).
echo "CompCert tree: $(cd "$tree" && pwd -P)"
coqc=${COQC:-rocq compile}
work=build/clightexec

rm -rf "$work"
mkdir -p "$work"
cp audit/compcert/ClightExec.v audit/compcert/DeterminateTermination.v \
  audit/compcert/LeanHeaderConstants.v audit/compcert/LeanRuntimeContracts.v "$work/"
ln -s "$tree/ClightBackendSemantics.vo" "$work/ClightBackendSemantics.vo"

includes=""
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

{
  echo "Require Import ClightExec DeterminateTermination LeanRuntimeContracts."
  for name in eval_expr_exec_sound eval_lvalue_exec_sound eval_exprlist_exec_sound \
      function_entry1_exec_sound step1_exec_sound_at step1_exec_sound run_sound \
      run_rec_sound run_terminates init_mem_exec_eq run_program_terminates \
      run_program_rec_terminates run_program_rec_answered; do
    echo "Print Assumptions ClightExec.$name."
  done
  for name in terminates_unique clight_asm_terminates; do
    echo "Print Assumptions DeterminateTermination.$name."
  done
  for name in lean_runtime_model_properties lean_runtime_model_contracts \
      lean_runtime_model_initializers initializer_footprint_frame \
      lean_runtime_contracts_satisfiable contract_oracle_answered_in recorded_calls_in \
      recorded_calls_sound recorded_calls_in_model contract_oracle_answered_contracted \
      recorded_calls_contracted run_contracts_terminates \
      run_main_forwarder_type lean_max_ctor_tag_promise ctor_spec_max_ctor_tag \
      ctor_spec_above_max_ctor_tag ctor_spec_promise_tag unshared_scalar_ctor_max_ctor_tag \
      unshared_scalar_ctor_above_max_ctor_tag unshared_scalar_ctor_promise_tag; do
    echo "Print Assumptions LeanRuntimeContracts.$name."
  done
} > "$work/ClightExecAssumptions.v"

(cd "$work" && $coqc -q $includes -R . "" ClightExec.v &&
  $coqc -q $includes -R . "" DeterminateTermination.v &&
  $coqc -q $includes -R . "" LeanHeaderConstants.v &&
  $coqc -q $includes -R . "" LeanRuntimeContracts.v &&
  $coqc -q $includes -R . "" ClightExecAssumptions.v)
echo "checked $work/ClightExec.v, $work/DeterminateTermination.v, $work/LeanHeaderConstants.v and $work/LeanRuntimeContracts.v"
