#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Export the program of `main` of a Lean module with `lake exe certify --compcert`
# and check the two Rocq files it writes (the exporter):
#
#   COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh <Module> [<Directory>]
#
# `lake exe certify --compcert --package leanCodegen <Module> <Directory>`
# (LeanCodegenCertify/CompCert.lean) checks by the Lean kernel that the
# exported program is `RocqExport.program?` of the recording of `main`
# (`main.codegen.exported_eq`) and writes <Directory>/LeanCodegenProgram.v,
# its Rocq encoding, and <Directory>/LeanCodegenRun.v, its run by
# audit/compcert/ClightExec.v under the runtime contracts of
# audit/compcert/LeanRuntimeContracts.v with the Clight and Asm theorems.
# This script then compiles LeanCodegenProgram.v, ClightExec.v,
# DeterminateTermination.v, LeanHeaderConstants.v, LeanRuntimeContracts.v and
# LeanCodegenRun.v in <Directory> (default build/compcert/<Module>), which
# prints the run's trace, exit code and external calls and the
# `Print Assumptions` of the theorems.
# audit/compcert/binary.sh <Directory> LeanCodegenRun leancodegen_run_program
# leancodegen_asm_terminates <Module> then builds and runs the binary of the
# program and checks its exit code against the theorem (the extracted driver).
#
# COMPCERT_TREE is a CompCert 3.18 tree (x86_64-linux, Rocq 9.2.0) whose .vo
# files and the audit modules ClightBackendSemantics.vo,
# BackendCertificateSemantics.vo and LeanClightRepresentation.vo
# (audit/compcert/README.md) are built; it is used read-only. `rocq` must be
# on PATH. Set PACKAGE to pass another Lake package to `--package`.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with the audit modules built}
# The tree is identified by its path, not by `ccomp -version` (the v3.18
# release prints 3.17; audit/compcert/README.md).
echo "CompCert tree: $(cd "$tree" && pwd -P)"
coqc=${COQC:-rocq compile}
module=${1:?usage: audit/compcert/export.sh <Module> [<Directory>]}
work=${2:-build/compcert/$module}
package=${PACKAGE:-leanCodegen}

rm -rf "$work"
mkdir -p "$work"
lake exe certify --compcert --package "$package" "$module" "$work"
for module_vo in ClightBackendSemantics BackendCertificateSemantics LeanClightRepresentation; do
  ln -s "$tree/$module_vo.vo" "$work/$module_vo.vo"
done
cp audit/compcert/ClightExec.v audit/compcert/DeterminateTermination.v \
  audit/compcert/LeanHeaderConstants.v audit/compcert/LeanRuntimeContracts.v "$work/"

includes=""
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

(cd "$work" && $coqc -q $includes LeanCodegenProgram.v &&
  $coqc -q $includes ClightExec.v && $coqc -q $includes DeterminateTermination.v &&
  $coqc -q $includes LeanHeaderConstants.v && $coqc -q $includes LeanRuntimeContracts.v &&
  $coqc -q $includes LeanCodegenRun.v)
echo "checked $work/LeanCodegenProgram.v and $work/LeanCodegenRun.v"
