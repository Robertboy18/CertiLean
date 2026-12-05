#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Re-check the Lean model of CompCert 3.18 (LeanCodegen/CompCert/V318) in
# Rocq's kernel and check the Rocq proofs that its Cop classification
# functions equal CompCert's (audit/bridge/README.md):
#
#   LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export \
#   LEAN_IMPORT=/path/to/rocq-lean-import \
#   COMPCERT_TREE=/path/to/compcert-3.18 \
#   audit/bridge/run.sh [quick|full]
#
# LEAN4EXPORT is lean4export at tag v4.35.0, built with `lake build`.
# LEAN_IMPORT is rocq-lean-import at commit 2d28bbe with patches/*.patch
# applied (`git am`) and built with `make` against Rocq 9.2.0; the plugin
# needs yojson on OCAMLPATH (README.md, "Tools").  COMPCERT_TREE is a
# CompCert 3.18 tree (x86_64-linux, Rocq 9.2.0) with its .vo files built; it
# is used read-only.  rocq must be on PATH.  The Lean
# modules must be built (lake build).
#
# quick (default): the step export (the Cop classification functions, the
# Clight syntax, the values, the memory operations,
# ProgramInput.OffsetsInRange, the step relation and Concrete.clightModel,
# the inputs of the toneOf and keepOpt certificates and the contract of
# lean_inc, lean/Emitted.lean), its import (ImportStep.v, the one import every lemma is stated over), the
# test of checked replacements (Checked.v), the correspondences and
# equalities (Types.v, Cop.v, Expr.v, Stmt.v, Function.v, Program.v,
# Value.v, Memory.v, Offsets.v), S7 at the emitted programs (Emitted.v,
# KeepOpt.v), the field read of the field entry (FieldWord.v, its three theorems'
# Print Assumptions checked by scripts/check_assumptions.py in fail mode), the
# SProp probe, the literal probe and the tests of the census
# scripts (census/test_fragment_census.py, census/test_rocq_check.py);
# about ten minutes, about half of it Assumptions.v.
# full: also the export and import of every constant of Values/Memory/Cop
# (a coverage count in Error Mode "Skip"; no lemma uses it; its skipped
# entries make the last line "INCOMPLETE: <n> entries skipped" and the exit
# 3); about fifteen minutes.  An import is reported "ok" only with 0 skipped
# entries.  Logs and timings: build/bridge/log/.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
# The tree is identified by its path, not by `ccomp -version` (the v3.18
# release prints 3.17).
echo "CompCert tree: $(cd "$tree" && pwd -P)"
mode=${1:-quick}
work=build/bridge
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"

rm -rf "$work"
mkdir -p "$work/out" "$work/log" "$work/lit"
cp audit/bridge/rocq/*.v "$work/"
# rocq/Compose.v composes with the backend certificate of audit/compcert.
cp audit/compcert/ClightBackendSemantics.v audit/compcert/BackendCertificateSemantics.v "$work/"

# The tests of the census script (audit/bridge/fragment_census.py, a Python
# measurement): every error exits 1, stale dumps are refused, every requested
# function is accounted for, address-taken functions are reached.
python3 audit/bridge/census/test_fragment_census.py > "$work/log/census-tests.log" 2>&1 ||
  { echo "census tests: FAILED (log: $work/log/census-tests.log)"; tail -20 "$work/log/census-tests.log"; exit 1; }
echo "census tests: ok, $(grep -o 'Ran [0-9]* tests' "$work/log/census-tests.log")"
# The tests of the input side of the Rocq census (audit/bridge/census/rocq_check.py):
# identifiers, the rewrite and its inverse, sharing, the value pattern.
python3 audit/bridge/census/test_rocq_check.py > "$work/log/rocq-check-tests.log" 2>&1 ||
  { echo "rocq_check tests: FAILED (log: $work/log/rocq-check-tests.log)"; tail -20 "$work/log/rocq-check-tests.log"; exit 1; }
echo "rocq_check tests: ok, $(grep -o 'Ran [0-9]* tests' "$work/log/rocq-check-tests.log")"

V=LeanCodegen.CompCert.V318
C=$V.Concrete

lean_path=$(lake env printenv LEAN_PATH)
lean_bin=lean
# The emitted programs (lean/Emitted.lean) are compiled outside the Lake build
# and exported with the step roots, in one import universe.
cp audit/bridge/lean/Emitted.lean "$work/lit/BridgeEmitted.lean"
LEAN_PATH="$lean_path" "$lean_bin" --root="$work/lit" -o "$work/lit/BridgeEmitted.olean" \
  "$work/lit/BridgeEmitted.lean"
# lean_export NAME MODULES -- ROOTS: export the closure of ROOTS.
lean_export() {
  name=$1; shift
  LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" "$@" > "$work/out/$name.ndjson" \
    2> "$work/log/export-$name.log"
  echo "export $name: $(wc -c < "$work/out/$name.ndjson") bytes, $(wc -l < "$work/out/$name.ndjson") lines, $(tail -1 "$work/log/export-$name.log")"
}

# The one export: every lemma of rocq/ is stated over its import (ImportStep.v).
lean_export step $C.Cop $C.Memory.Basic LeanCodegen.EndToEnd.ExportOffsets $V.Semantics.Steps $C.Model \
  LeanCodegen.Runtime.Contract BridgeEmitted LeanCodegen.EndToEnd.ToneOf.Tone LeanCodegen.Simulation.Concrete.Inline -- \
  $C.removeAttributes $C.typeConversion $C.classifyBool \
  $C.classifyCast $C.classifyNegative $C.classifyNotInt $C.classifyBinaryArithmetic \
  $C.binaryArithmeticType $C.classifyAdd $C.classifySubtract $C.classifyShift \
  $C.classifyCompare $C.classifyFunction $C.classifySwitch $V.Clight.Expr \
  $V.Clight.Statement $V.Clight.Fundef $C.Value $V.Clight.ProgramInput \
  $C.Memory.State.load $C.Memory.State.store $C.Memory.State.allocate $C.Memory.State.free $C.Memory.State.malloc $C.Memory.State.mallocFree \
  $C.Memory.State.validPointer $C.Memory.State.loadBytes $C.Memory.State.storeBytes $C.Memory.empty \
  Nat.mod_add_div Nat.mod_lt Nat.div_add_mod $V.Clight.ProgramInput.OffsetsInRange \
  String.ofList Char.ofNat $V.ClightSemantics.Step $V.ClightSemantics.Steps $C.clightModel \
  $V.ClightSemantics.findLabelInLabeled $V.ClightSemantics.FunctionEntry1 $C.allocator \
  $C.Runtime.Contract.NatComparison.Rule $C.Runtime.Contract.NatComparison.symbol \
  BridgeEmitted.toneOfInput BridgeEmitted.keepOptInput BridgeEmitted.incExternal BridgeEmitted.IncCall \
  BridgeEmitted.IncIncludes $V.ClightSemantics.InitialState BridgeEmitted.toneOfFunction $C.Laws.Clight1FunctionEntry \
  UInt8.toUInt32 LeanCodegen.EndToEnd.ToneOf.toneWord

cp audit/bridge/lean/Literals.lean "$work/lit/BridgeLiterals.lean"
LEAN_PATH="$lean_path" "$lean_bin" --root="$work/lit" -o "$work/lit/BridgeLiterals.olean" \
  "$work/lit/BridgeLiterals.lean"
LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" BridgeLiterals -- \
  BridgeLiterals.nat_small_mul BridgeLiterals.nat_mid_mul BridgeLiterals.nat_big_add \
  BridgeLiterals.nat_pow32 BridgeLiterals.nat_pow64 BridgeLiterals.bitvec8_add \
  BridgeLiterals.bitvec16_add BridgeLiterals.bitvec32_add BridgeLiterals.int_neg \
  BridgeLiterals.lt64_true > "$work/out/literals.ndjson" 2> "$work/log/export-literals.log"

if [ "$mode" = full ]; then
  mods="$C.Value $C.Memory.Basic $C.Memory.ByteLoad $C.Memory.Lemmas $C.Memory.Locals $C.Cop"
  # shellcheck disable=SC2086
  lake env lean --run audit/bridge/scripts/ListConstants.lean $mods > "$work/out/values.names"
  # shellcheck disable=SC2046,SC2086
  lean_export values $mods -- $(cat "$work/out/values.names")
fi

includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge"
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

# The import of the step and values exports is split at the three entries with
# checked replacements, Char.ofNatAux, ExprCnstr.denote_toNormPoly and
# Nat.mul_add_div._f (and that of the step export also at the fourth,
# RuntimeLimits.lean64._proof_1), and around Scalar.comparisonOfOperation._sparseCasesOn_1,
# which gets a larger bound (Import*.v).  Checked.v replaces Clight.noAttr of
# the step export.
exports=step
[ "$mode" = full ] && exports="step values"
for f in $exports; do
  names=$(python3 audit/bridge/scripts/ndjson_names.py "$work/out/$f.ndjson")
  char=$(echo "$names" | awk '$3 == "Char.ofNatAux" { print $1 }')
  norm=$(echo "$names" | awk '$3 == "Nat.Internal.Linear.ExprCnstr.denote_toNormPoly" { print $1 }')
  mad=$(echo "$names" | awk '$3 == "Nat.mul_add_div._f" { print $1 }')
  [ -n "$char" ] && [ -n "$norm" ] && [ -n "$mad" ] && [ "$char" -lt "$norm" ] && [ "$norm" -lt "$mad" ] ||
    { echo "$f.ndjson: expected Char.ofNatAux ($char) < ExprCnstr.denote_toNormPoly ($norm) < Nat.mul_add_div._f ($mad)"; exit 1; }
  sparse=$(echo "$names" | awk -v n="$C.Scalar.comparisonOfOperation._sparseCasesOn_1" '$3 == n { print $1 }')
  [ -n "$sparse" ] && [ "$mad" -lt "$sparse" ] ||
    { echo "$f.ndjson: expected Nat.mul_add_div._f ($mad) < Scalar.comparisonOfOperation._sparseCasesOn_1 ($sparse)"; exit 1; }
  sparse_end=$(echo "$names" | awk -v l="$sparse" '$1 > l { print $1; exit }')
  [ -n "$sparse_end" ] || { echo "$f.ndjson: no entry after line $sparse"; exit 1; }
  F=$(echo "$f" | sed 's/^./\U&/')
  sed -i "s/@CHAR_LINE@/$char/g; s/@NORM_LINE@/$norm/g; s/@MAD_LINE@/$mad/g" "$work/Import$F.v"
  sed -i "s/@SPARSE_LINE@/$sparse/g; s/@SPARSE_END@/$sparse_end/g" "$work/Import$F.v"
  if [ "$f" = step ]; then
    noattr=$(echo "$names" | awk -v n="$V.Clight.noAttr" '$3 == n { print $1 }')
    [ -n "$noattr" ] && [ "$noattr" -lt "$char" ] ||
      { echo "$f.ndjson: expected Clight.noAttr ($noattr) < Char.ofNatAux ($char)"; exit 1; }
    sed -i "s/@NOATTR_LINE@/$noattr/g; s/@NOATTR_END@/$((noattr + 1))/g; s/@CHAR_LINE@/$char/g" "$work/Checked.v"
    limits=$(echo "$names" | awk '$3 == "LeanCodegen.RuntimeLimits.lean64._proof_1" { print $1 }')
    [ -n "$limits" ] && [ "$sparse_end" -lt "$limits" ] ||
      { echo "$f.ndjson: expected the entry after line $sparse ($sparse_end) < RuntimeLimits.lean64._proof_1 ($limits)"; exit 1; }
    sed -i "s/@LIMITS_LINE@/$limits/g" "$work/Import$F.v"
  fi
done

cd "$work"
files="SPropProp ImportStep Checked Types Cop ClightEq Expr Stmt Function Program Value Memory Scalar EvalExpr Offsets Access FieldWord Statement Call Layout External Emitted Assumptions ImportLiterals KeepOpt Initial ClightBackendSemantics BackendCertificateSemantics Compose"
[ "$mode" = full ] && files="$files ImportValues"
# An import is "ok" only with 0 skipped entries: ImportStep is in
# Error Mode "Fail"; ImportLiterals is a probe in Error Mode "Skip" (its skips
# are the finding, not a check); ImportValues (full) is a diagnostic in Error
# Mode "Skip" whose skips make the last line "INCOMPLETE: ..." and the exit 3.
incomplete="" nskipped=0
for f in $files; do
  # shellcheck disable=SC2086
  if ! $time_cmd rocq compile -test-mode -w -register-all $includes "$f.v" > "log/$f.log" 2>&1; then
    echo "rocq $f: FAILED (log: $work/log/$f.log)"; tail -20 "log/$f.log"; exit 1
  fi
  case $f in
    Import*)
      # the last "Done!" summary of the plugin counts every entry declared so far
      n=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' "log/$f.log" | tail -1)
      s=$(grep -c '^Skipping' "log/$f.log" || true)
      if [ "$f" = ImportLiterals ]; then
        echo "rocq $f: compiled (a probe in Error Mode Skip, not a check), $n entries imported, $s skipped, $(tail -1 "log/$f.log")"
      elif [ "$s" -eq 0 ]; then
        echo "rocq $f: ok, $n entries imported, 0 skipped, $(tail -1 "log/$f.log")"
      elif [ "$f" = ImportStep ]; then
        echo "rocq $f: FAILED, $s skipped entries in Error Mode Fail (log: $work/log/$f.log)"; exit 1
      else
        echo "rocq $f: INCOMPLETE: $s entries skipped ($n entries imported in Error Mode Skip), $(tail -1 "log/$f.log")"
        incomplete="$incomplete $f" nskipped=$((nskipped + s))
      fi ;;
    *) echo "rocq $f: ok, $(tail -1 "log/$f.log")" ;;
  esac
  case $f in
    ImportValues|ImportStep)
      used="Char_ofNatAux_checked denote_toNormPoly_checked mul_add_div_f_checked"
      [ "$f" = ImportStep ] && used="$used lean64_proof_1_checked"
      for c in $used; do
        grep -q "is replaced by $c (type and body convertible)" "log/$f.log" ||
          { echo "  $f: the replacement $c was not used (log: $work/log/$f.log)"; exit 1; }
      done
      echo "  checked replacements used: $(echo "$used" | sed 's/ /, /g')" ;;
    Checked)
      if [ "$(grep -c 'is not convertible to the one of noAttr_wrong_' log/Checked.log)" = 2 ] &&
         grep -q 'noAttr is replaced by noAttr_checked' log/Checked.log; then
        echo "  checked replacements: 2 rejected (type, body), 1 accepted"
      else
        echo "  Checked.v: unexpected messages (log: $work/log/Checked.log)"; exit 1
      fi ;;
  esac
done
# FieldWord.v: one Print Assumptions file per theorem, checked against compose's trusted list.
fw_counts=""
for t in unbox_word_eval field_word_eval field_byte_eval; do
  printf 'Require Bridge.FieldWord.\nPrint Assumptions Bridge.FieldWord.%s.\n' "$t" > "PA_FieldWord_$t.v"
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "PA_FieldWord_$t.v" > "log/PA_FieldWord_$t.log" 2>&1 &&
    python3 "$root/audit/bridge/scripts/check_assumptions.py" "$root/audit/bridge/compose/trusted-assumptions.txt" \
      "log/PA_FieldWord_$t.log" fail > "log/PA_FieldWord_$t.check" 2>&1 ||
    { echo "FieldWord $t: FAILED (log: $work/log/PA_FieldWord_$t.log)"; cat "log/PA_FieldWord_$t.check" 2>/dev/null; exit 1; }
  fw_counts="$fw_counts $t $(sed -n 's/.*: \([0-9]*\) assumptions,.*/\1/p' "log/PA_FieldWord_$t.check")"
done
echo "FieldWord: ok, 3 theorems in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$fw_counts)"
for f in ImportLiterals ImportValues ImportStep; do
  [ -f "log/$f.log" ] && python3 "$root/audit/bridge/scripts/skip_roots.py" "log/$f.log" > "log/$f.roots"
done
python3 "$root/audit/bridge/scripts/import_table.py" out/step.ndjson log/ImportStep.log > log/ImportStep.table
if [ "$mode" = full ]; then
  python3 "$root/audit/bridge/scripts/import_table.py" out/values.ndjson log/ImportValues.log > log/ImportValues.table
fi
echo "Skips by root cause: $work/log/Import*.roots; per declaration: $work/log/Import*.table"
echo "Print Assumptions: $work/log/Assumptions.log"
[ -z "$incomplete" ] || { echo "INCOMPLETE: $nskipped entries skipped (in$incomplete)"; exit 3; }
