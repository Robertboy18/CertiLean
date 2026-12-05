#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Check CompCert's initial state at the Clight program of
# LeanCodegen.EndToEnd.ExitSeven (`main : IO UInt32 := pure 7`) with the
# `int (void)` entry lean_codegen_entry (LeanCodegen/EmitC/ZeroParameterMain.lean):
#
#   COMPCERT_TREE=/path/to/compcert-3.18 audit/bridge/entry/run.sh
#
# COMPCERT_TREE is a CompCert 3.18 tree (x86_64-linux, Rocq 9.2.0) with its
# .vo files built; it is used read-only.  rocq must be on PATH.  The Lean modules must be built
# (lake build LeanCodegen LeanCodegenTest).
#
# audit/bridge/entry/EntryRocqFile.lean writes build/entry/LeanCodegenEntryBackend.v,
# the Rocq backend-certificate file of
# LeanCodegenTest.Program.ZeroParameterMain.entryProgram (its statement
# entryProgram?_eq is checked first).  Rocq then compiles the three
# audit/compcert modules the file imports, audit/bridge/rocq/LeanIdent.v (Lean's
# identifiers of source names), audit/bridge/rocq/ClightEq.v (the initializer
# check of Genv.init_mem) and audit/bridge/rocq/DefinitionsCheck.v (the check at the
# global environment, which agrees with ClightEq.v's at every Clight program),
# which EntryInitialState.v uses, the file itself (CompCert's
# Ctypes.make_program accepts the program, by vm_compute, and the backend
# certificate specializes to it) and EntryInitialState.v (Genv.init_mem
# succeeds, prog_main is the zero-parameter entry of type int (void), and
# Clight.semantics1 of the program has an initial state) and EntryRun.v
# (under the runtime contracts of audit/compcert/LeanRuntimeContracts.v,
# Clight.semantics1 of the program terminates with 7, and so does its
# assembly if CompCert compiles it).  Logs, timings and Print Assumptions:
# build/entry/log/.
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
echo "CompCert tree: $(cd "$tree" && pwd -P)"
out=build/entry
work=$out/rocq
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"

lake env lean audit/bridge/entry/EntryRocqFile.lean

rm -rf "$work" "$out/log"
mkdir -p "$work" "$out/log"
cp audit/compcert/ClightBackendSemantics.v audit/compcert/BackendCertificateSemantics.v \
  audit/compcert/LeanClightRepresentation.v audit/compcert/ClightExec.v \
  audit/compcert/DeterminateTermination.v audit/compcert/LeanHeaderConstants.v \
  audit/compcert/LeanRuntimeContracts.v "$out/LeanCodegenEntryBackend.v" \
  audit/bridge/rocq/LeanIdent.v audit/bridge/rocq/ClightEq.v audit/bridge/rocq/DefinitionsCheck.v \
  audit/bridge/entry/EntryInitialState.v audit/bridge/entry/EntryRun.v "$work/"

includes="-R . Entry"
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

cd "$work"
for f in ClightBackendSemantics BackendCertificateSemantics LeanClightRepresentation \
    LeanCodegenEntryBackend LeanIdent ClightEq DefinitionsCheck EntryInitialState ClightExec DeterminateTermination \
    LeanHeaderConstants LeanRuntimeContracts EntryRun; do
  # shellcheck disable=SC2086
  if $time_cmd rocq compile -q $includes "$f.v" > "$root/$out/log/$f.log" 2>&1; then
    echo "rocq $f: ok, $(tail -1 "$root/$out/log/$f.log")"
  else
    echo "rocq $f: FAILED (log: $out/log/$f.log)"; tail -20 "$root/$out/log/$f.log"; exit 1
  fi
done
echo "Print Assumptions: $out/log/EntryInitialState.log, $out/log/EntryRun.log"
