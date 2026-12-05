#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# The composition with the Lean theorem as an imported statement
# (audit/bridge/README.md):
#
#   LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export \
#   LEAN_IMPORT=/path/to/rocq-lean-import \
#   COMPCERT_TREE=/path/to/compcert-3.18 \
#   audit/bridge/compose/run.sh
#
# The variables are those of ../run.sh (lean4export at tag v4.35.0;
# rocq-lean-import at 2d28bbe with ../patches/*.patch; a CompCert 3.18 tree with
# its .vo files); rocq must be on PATH.  The Lean modules must be built.
#
# It compiles ../lean/Emitted.lean, compose/Statement.lean (the statement
# BridgeCompose.ToneOfReturns of EndToEnd.ToneOf.returns at the literals, and its
# Lean proof from returns) and compose/EmptyByteStatement.lean (the same for
# EndToEnd.EmptyByte.reachesPanic, BridgeCompose.EmptyByteReachesPanic) outside
# the Lake build, and writes the step export of ../run.sh with three more roots,
# BridgeCompose.ToneIndex, BridgeCompose.ToneOfReturns and
# BridgeCompose.EmptyByteReachesPanic: only the statements, so the closure is
# that of the types of the theorems.  The roots below are those of ../run.sh
# followed by the three; keep them in step with ../run.sh.  The import (../rocq/ImportStep.v)
# is in Error Mode "Fail"; the script fails unless the log has 0 skipped
# entries and the three roots were exported, and prints the entries imported
# and 0 skipped.  Then it compiles the bridge files that compose/ToneOfCompose.v
# needs (not Assumptions.v, Checked.v, SPropProp.v or ImportLiterals.v),
# ToneOfCompose.v and EmptyByteCompose.v, whose logs have the Print Assumptions
# of tone_of_returns_of_lean and empty_byte_reaches_panic_of_lean and the Print
# of the imported statements; then ../rocq/Mirror.v (L5: CType, Expr, Statement,
# Function, Fundef, InitData and programs) on
# ../../compcert/LeanClightRepresentation.v; then copies of
# ../../compcert/ClightExec.v, LeanHeaderConstants.v and LeanRuntimeContracts.v
# and compose/EntryCompose.v (the entry program): compose/EntryStatement.lean
# (BridgeComposeEntry) adds the roots BridgeComposeEntry.entryInputWith and
# BridgeComposeEntry.entryLong, the program of the int (void) entry of
# EmitC/ZeroParameterMain.lean at the test input
# LeanCodegenTest.Program.ZeroParameterMain.entryProgram with its one UInt64
# constant abstracted, and the log of EntryCompose.v has the Print Assumptions
# of entry_program, entry_prog_main, run_contracts_asm_terminates, entry_cp_nf_eq,
# entry_run_shape (the run of the entry program to exit code 7) and
# entry_end_to_end (stated with its premises open).  Then ../rocq/Compose.v,
# a copy of ../../compcert/DeterminateTermination.v and compose/ShortPath.v
# (the Rocq side of the short path: box_squash,
# the Clight-level termination lean_clight_terminates_of_check and
# entry_runs_terminates (at every runtime family), the assembly step
# asm_behaves_of_terminates with the simulation record lean_forward_simulation
# (audit/compcert/BackendCertificateSemantics.v) and determinacy as premises,
# lean_asm_behaves_unique_of_calls and lean_asm_behaves_unique_of_check with the
# program premises from bridge_check).  The script is also the one gate of the short
# path (compose/tone-entry.sh is a wrapper of this script): it compiles compose/GeneralEntryStatement.lean as
# BridgeGeneralEntry (the structure Entry of the literals of one application,
# Entry.Runs, its run at every runtime interface, and Entry.RunsAt, its run at
# one, MainRunsAt at the C0 wrapper) and then compose/ToneEntryStatement.lean as BridgeShortPath
# (the instances toneEntry, toneOf(1) of tone, and flipLoopEntry,
# flipLoop(1, 7), and the statement ToneEntryRuns at toneEntryInput; the Lake
# build must have LeanCodegen/EndToEnd/ToneOf/Entry.olean,
# FlipLoop/Execution.olean and Closing/Object.olean), checks the axioms of
# their proofs, adds the roots BridgeShortPath.toneEntry, flipLoopEntry,
# ToneEntryRuns, toneEntryInput, BridgeGeneralEntry.Entry.temp (used only by
# ShortPath.v), Entry.Runs, Entry.RunsAt, ClightSemantics.FinalState,
# EmitC.EntryPointClight.scalarCType (ShortPath.v and ../rocq/EntryCheck.v)
# and EndToEnd.entryProgram (../rocq/EntryCheck.v) to the export, fails if one
# of them is not exported or if a proof (toneEntryPremisesAt, toneEntryRuns,
# flipLoopEntryPremisesAt, flipLoopEntryRuns, Entry.runs_at, Entry.runs_of_at,
# EndToEnd.ToneOf.returns, EndToEnd.FlipLoop.returns, entry_runs,
# entryChecked, EndToEnd.CheckedProgram.eq_of_input) is,
# compiles ../rocq/FragmentCheck.v (R2: the boolean fragments and their
# soundness), ../rocq/BridgeCheck.v (R1: program_of_lean from
# build_composite_env; R3: bridge_check and ids_check_sound, the program
# premises of ShortPath.v from booleans; reach_from_closed, the fixpoint of
# reach_from) and ../rocq/EntryCheck.v (R5: the translation and the check of
# a program with an appended main, from the program and a check at it;
# entry_bridge_check, bridge_check at the entry program from entry_check;
# entry_check_arguments, the check the same at every two argument lists of
# the C0 wrapper with the same Clight types) before ShortPath.v (with
# main_runs_terminates from MainRunsAt at every zero-parameter main and runtime
# family, its corollary entry_runs_terminates
# from Entry.RunsAt at every runtime family, its corollary entry_runs_behaves
# from Entry.Runs and bridge_check at the entry program, entry_runs_instance from
# Entry.Runs and entry_check at the input, and entry_runs_arguments from one
# argument list to every argument list of the same types, with Entry.Runs at
# each), and after it compose/ToneEntry.v (the
# worked instances of entry_runs_instance at tone, the statement of the short
# path from ToneEntryRuns, tone_entry_runs_asm_behaves_unique, and at
# flipLoop, flip_loop_entry_runs_asm_behaves_unique from Entry.Runs
# flipLoopEntry).
# Last, the assumption check: for each
# theorem of the list "checks" below it compiles a file with its one Print
# Assumptions (log/PA_<name>.log) and compares it with the trusted
# assumptions of compose/trusted-assumptions.txt (../scripts/check_assumptions.py,
# the result in log/assumptions-<name>.txt).  A file that names the import
# through a module alias (Module L := Bridge.ImportStep.) has the import's
# flags under the alias (ToneOfCompose.L.True for ImportStep.True); for the
# flags of a log not in the list the script writes LOC_<name>.v, one Rocq
# Locate per flag, and accepts a flag only if Locate prints it "syntactically
# equal to" (the canonical kernel name) a flag of the list
# (log/LOC_<name>.log).  A theorem in fail mode fails the script on any other
# assumption not in the list (the list has, besides Lean's three axioms and
# the accepted CompCert parameters and Rocq axioms, the 52 + 19 flags of the
# import in its section "import flags" and three
# aliases of Lean's HEq that the C4 comparisons of audit/bridge/frontend/c4.sh
# print): the short-path
# theorems box_squash, terminates_behaves_unique, asm_behaves_of_terminates,
# lean_clight_terminates_of_calls, lean_clight_terminates_of_check,
# entry_behaves_of_terminates, main_runs_terminates, entry_runs_terminates,
# lean_asm_behaves_unique_of_calls,
# lean_asm_behaves_unique_of_check, entry_runs_behaves, entry_runs_instance,
# entry_runs_arguments, tone_entry_runs_asm_behaves_unique and
# flip_loop_entry_runs_asm_behaves_unique, those of BridgeCheck.v, EntryCheck.v and
# FragmentCheck.v, step1_lean_matched_no_runtime,
# sizes_agree_of_program and state_fragment_step (Layout.v),
# and tone_of_returns_of_lean, empty_byte_reaches_panic_of_lean,
# empty_byte_reaches_panic_compcert, entry_program and entry_prog_main.
# Every check of this file is in fail mode, and the exit status is that of
# the whole file; an EXIT trap prints "must-pass part: ok" or "must-pass part:
# FAILED" last.  The theorems of compiled_checks (those that apply CompCert's
# correctness proof, with its parameters and Events.external_functions_properties
# and inline_assembly_properties, or Axioms.proof_irr or Eq_rect_eq.eq_rect_eq,
# and entry_end_to_end) are checked against log/trusted-compiled.txt
# (compose/trusted-assumptions.txt and frontend/compiler-statement.txt
# together).  About eleven minutes.  Logs: build/compose/log/.
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
# every compiled file requires only files compiled before it (order.py: about a second)
python3 audit/bridge/compose/order.py
export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
echo "CompCert tree: $(cd "$tree" && pwd -P)"
work=build/compose
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"

rm -rf "$work"
mkdir -p "$work/out" "$work/log" "$work/lit"
cp audit/bridge/rocq/*.v "$work/"
# the checked replacements that compose/import_tail.sh may load in the tail of ImportStep.v
cp audit/bridge/uint/*.v audit/bridge/roots/*.v audit/bridge/lcnf/*.v "$work/"
cp audit/compcert/ClightBackendSemantics.v audit/compcert/BackendCertificateSemantics.v \
  audit/compcert/LeanClightRepresentation.v "$work/"
cp audit/bridge/compose/ToneOfCompose.v audit/bridge/compose/EmptyByteCompose.v \
  audit/bridge/compose/EntryCompose.v "$work/"
cp audit/compcert/ClightExec.v audit/compcert/LeanHeaderConstants.v audit/compcert/LeanRuntimeContracts.v "$work/"
cp audit/compcert/DeterminateTermination.v audit/bridge/compose/ShortPath.v audit/bridge/compose/ToneEntry.v "$work/"
# Bridge.Cop (rocq/Cop.v) shadows CompCert's Cop here, so the copy of
# LeanClightRepresentation.v names CompCert's module (one line).
sed -i 's/^Require Import Cop\.$/From compcert Require Import Cop./' "$work/LeanClightRepresentation.v"
grep -q '^From compcert Require Import Cop\.$' "$work/LeanClightRepresentation.v" ||
  { echo "LeanClightRepresentation.v: the Require Import Cop line was not found"; exit 1; }
# The same for Bridge.Memory and Bridge.Cop in the copies of ClightExec.v and
# LeanRuntimeContracts.v (their CompCert Require Import lines).
for f in ClightExec LeanRuntimeContracts; do
  sed -i 's/^Require Import Coqlib /From compcert Require Import Coqlib /; s/^Require Import Events /From compcert Require Import Events /; s/^Require Import Axioms\.$/From compcert Require Import Axioms./' "$work/$f.v"
  [ "$(grep -c '^From compcert Require Import \(Coqlib\|Events\) ' "$work/$f.v")" -eq 2 ] ||
    { echo "$f.v: the CompCert Require Import lines were not found"; exit 1; }
done
grep -q '^From compcert Require Import Axioms\.$' "$work/ClightExec.v" ||
  { echo "ClightExec.v: the Require Import Axioms line was not found"; exit 1; }

V=LeanCodegen.CompCert.V318
C=$V.Concrete

lean_path=$(lake env printenv LEAN_PATH)
cp audit/bridge/lean/Emitted.lean "$work/lit/BridgeEmitted.lean"
cp audit/bridge/compose/Statement.lean "$work/lit/BridgeCompose.lean"
cp audit/bridge/compose/EmptyByteStatement.lean "$work/lit/BridgeComposeEmptyByte.lean"
cp audit/bridge/compose/EntryStatement.lean "$work/lit/BridgeComposeEntry.lean"
cp audit/bridge/compose/ToneEntryStatement.lean "$work/lit/BridgeShortPath.lean"
cp audit/bridge/compose/GeneralEntryStatement.lean "$work/lit/BridgeGeneralEntry.lean"
cp audit/bridge/compose/WrapOfEntryStatement.lean "$work/lit/BridgeWrapOf.lean"
cp audit/bridge/compose/CallChainEntryStatement.lean "$work/lit/BridgeCallChain.lean"
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/ToneOf/Entry.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/ToneOf/Entry.olean (run lake build first)"; exit 1; }
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/Entry.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/Entry.olean (run lake build first)"; exit 1; }
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/FlipLoop/Execution.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/FlipLoop/Execution.olean (run lake build first)"; exit 1; }
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/Closing/Object.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/Closing/Object.olean (run lake build first)"; exit 1; }
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/WrapOf/IncludesFor.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/WrapOf/IncludesFor.olean (run lake build first)"; exit 1; }
[ -f .lake/build/lib/lean/LeanCodegen/EndToEnd/CallChain/IncludesFor.olean ] ||
  { echo "the Lake build has no LeanCodegen/EndToEnd/CallChain/IncludesFor.olean (run lake build first)"; exit 1; }
for m in BridgeEmitted BridgeCompose BridgeComposeEmptyByte BridgeComposeEntry BridgeGeneralEntry BridgeShortPath BridgeWrapOf \
    BridgeCallChain; do
  LEAN_PATH="$lean_path:$work/lit" $time_cmd lean --root="$work/lit" -o "$work/lit/$m.olean" "$work/lit/$m.lean" \
    > "$work/log/lean-$m.log" 2>&1 || { echo "lean $m: FAILED"; cat "$work/log/lean-$m.log"; exit 1; }
  echo "lean $m: ok, $(tail -1 "$work/log/lean-$m.log")"
done
# Entry.runs_at (Entry.RunsAt from Entry.PremisesAt, at every Entry and runtime interface),
# Entry.runs_of_at (Entry.Runs from Entry.RunsAt at every runtime interface) and
# the assembled? literal route (every certificate under Config.lp64): no axiom but Lean's three.
for t in Entry.runs_at Entry.runs_of_at input_of_assembled function_of_assembled; do
  a=$(grep -A1 "'BridgeGeneralEntry.$t' d" "$work/log/lean-BridgeGeneralEntry.log" | tr -s ' \n' ' ' |
    sed -n "s/.*'BridgeGeneralEntry.$t' depends on axioms: \[\([^]]*\)\].*/\1/p; s/.*'BridgeGeneralEntry.$t' does not depend on any axioms.*/none/p")
  [ -n "$a" ] && ! echo "$a" | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -qvxE 'none|propext|Classical.choice|Quot.sound' ||
    { echo "lean BridgeGeneralEntry: unexpected axioms of $t"; cat "$work/log/lean-BridgeGeneralEntry.log"; exit 1; }
  echo "lean BridgeGeneralEntry: $t axioms: $a"
done
for t in toneEntryPremisesAt toneEntryRuns flipLoopEntryPremisesAt flipLoopEntryRuns; do
  grep -A1 "'BridgeShortPath.$t' depends on axioms" "$work/log/lean-BridgeShortPath.log" |
    tr -s ' \n' ' ' | grep -q 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' ||
    { echo "lean BridgeShortPath: unexpected axioms of $t"; cat "$work/log/lean-BridgeShortPath.log"; exit 1; }
done
# compose/WrapOfEntryStatement.lean as BridgeWrapOf, WrapOf.wrapOf's field
# entry: wrapOfInput (the assembled program of WrapOf), wrapOfFieldMain x (its field wrapper),
# WrapOfFieldRunsAt runtime (MainRunsAt there at every x) and its proof wrapOfFieldRuns from
# WrapOf.IncludesFor runtime ids (WrapOf.wrapOfEntry_runs); includesOn_of_externalRules (the rule
# table externalRules, one rule per external of the generated runtime's layers, gives
# GeneratedRuntime.IncludesOn E at every E and every program); fieldRunsOfRulesOn
# (FieldRunsOfRulesOn, WrapOfFieldRunsAt at every runtime with the table's rules at
# WrapOfExternal, the literal form of WrapOf.CalledExternal) and its corollary fieldRunsOfRules
# (FieldRunsOfRules, WrapOfFieldRunsAt at every runtime with the three rules BoxRule, AllocRule
# and SetRule over the literal externals): no axiom but Lean's three.
for t in wrapOf_checked_input wrapOf_lowered_function wrapOfFieldRuns includesOn_of_externalRules \
    fieldRunsOfRulesOn fieldRunsOfRules; do
  grep -A1 "'BridgeWrapOf.$t' depends on axioms" "$work/log/lean-BridgeWrapOf.log" |
    tr -s ' \n' ' ' | grep -q 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' ||
    { echo "lean BridgeWrapOf: unexpected axioms of $t"; cat "$work/log/lean-BridgeWrapOf.log"; exit 1; }
done
# The rule table stays exportable: the closure of BridgeWrapOf.RulesOn (the table
# and its rules over the literal externals) reaches neither LP64ClightContext.context nor
# String.toList nor Lean core's UTF-8 decoding (audit/bridge/scripts/Closure.lean, fail mode).
LEAN_PATH="$lean_path:$work/lit" lean --run audit/bridge/scripts/Closure.lean BridgeWrapOf \
  BridgeWrapOf.RulesOn String.toList LeanCodegen.EmitC.LP64ClightContext.context \
  'ByteArray.utf8Decode*' > "$work/log/closure-RulesOn.txt" 2>&1 ||
  { cat "$work/log/closure-RulesOn.txt"; echo "closure BridgeWrapOf.RulesOn: FAILED"; exit 1; }
echo "closure BridgeWrapOf.RulesOn: ok, $(grep '^closure:' "$work/log/closure-RulesOn.txt"), refused-free"
# compose/CallChainEntryStatement.lean as BridgeCallChain, the field entry of a
# second program, CallChain's top (top x := mid x, mid x := leaf x, leaf x := some x, x : UInt8):
# callChainInput, topFieldMain x, TopFieldRunsAt runtime and its proof topFieldRuns from
# CallChain.IncludesFor runtime ids (CallChain.topEntry_runs), and fieldRunsOfRulesOn
# (FieldRunsOfRulesOn, TopFieldRunsAt at every runtime with the table's rules at CallChainExternal,
# CallChain's two externals lean_alloc_ctor and lean_ctor_set as BridgeWrapOf's literals): no axiom
# but Lean's three, and the closure of FieldRunsOfRulesOn refused-free. Not exported yet (no Rocq
# statement at CallChain: its C export and names table are not written).
for t in callChain_checked_input top_lowered_function topFieldRuns fieldRunsOfRulesOn; do
  grep -A1 "'BridgeCallChain.$t' depends on axioms" "$work/log/lean-BridgeCallChain.log" |
    tr -s ' \n' ' ' | grep -q 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' ||
    { echo "lean BridgeCallChain: unexpected axioms of $t"; cat "$work/log/lean-BridgeCallChain.log"; exit 1; }
done
LEAN_PATH="$lean_path:$work/lit" lean --run audit/bridge/scripts/Closure.lean BridgeCallChain \
  BridgeCallChain.FieldRunsOfRulesOn String.toList LeanCodegen.EmitC.LP64ClightContext.context \
  'ByteArray.utf8Decode*' > "$work/log/closure-CallChainRulesOn.txt" 2>&1 ||
  { cat "$work/log/closure-CallChainRulesOn.txt"; echo "closure BridgeCallChain.FieldRunsOfRulesOn: FAILED"; exit 1; }
echo "closure BridgeCallChain.FieldRunsOfRulesOn: ok, $(grep '^closure:' "$work/log/closure-CallChainRulesOn.txt"), refused-free"

step_mods="$C.Cop $C.Memory.Basic LeanCodegen.EndToEnd.ExportOffsets $V.Semantics.Steps $C.Model
  LeanCodegen.Runtime.Contract BridgeEmitted LeanCodegen.EndToEnd.ToneOf.Tone LeanCodegen.Simulation.Concrete.Inline
  BridgeCompose BridgeComposeEmptyByte BridgeComposeEntry BridgeShortPath BridgeGeneralEntry BridgeWrapOf"
# shellcheck disable=SC2086
LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" $step_mods -- \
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
  UInt8.toUInt32 LeanCodegen.EndToEnd.ToneOf.toneWord \
  BridgeCompose.ToneIndex BridgeCompose.ToneOfReturns BridgeCompose.EmptyByteReachesPanic \
  BridgeComposeEntry.entryInputWith BridgeComposeEntry.entryLong \
  BridgeShortPath.toneEntry BridgeShortPath.flipLoopEntry BridgeGeneralEntry.Entry.temp \
  BridgeGeneralEntry.Entry.Runs BridgeGeneralEntry.Entry.RunsAt BridgeShortPath.ToneEntryRuns BridgeShortPath.toneEntryInput \
  $V.ClightSemantics.FinalState \
  LeanCodegen.EmitC.EntryPointClight.scalarCType LeanCodegen.EndToEnd.entryProgram \
  BridgeWrapOf.WrapOfFieldRunsAt BridgeWrapOf.wrapOfInput BridgeWrapOf.wrapOfFieldMain \
  BridgeWrapOf.FieldRunsOfRules BridgeWrapOf.BoxRule BridgeWrapOf.AllocRule BridgeWrapOf.SetRule \
  $C.Runtime.ConstructorAllocationMemory \
  > "$work/out/step.ndjson" 2> "$work/log/export-step.log"
echo "export step: $(wc -l < "$work/out/step.ndjson") lines, $(tail -1 "$work/log/export-step.log")"

# The line numbers of ../rocq/ImportStep.v, as in ../run.sh.
names=$(python3 audit/bridge/scripts/ndjson_names.py "$work/out/step.ndjson")
line() { echo "$names" | awk -v n="$1" '$3 == n { print $1; exit }'; }
char=$(line Char.ofNatAux) norm=$(line Nat.Internal.Linear.ExprCnstr.denote_toNormPoly) mad=$(line Nat.mul_add_div._f)
sparse=$(line "$C.Scalar.comparisonOfOperation._sparseCasesOn_1")
limits=$(line LeanCodegen.RuntimeLimits.lean64._proof_1)
for n in "$char" "$norm" "$mad" "$sparse" "$limits"; do
  [ -n "$n" ] || { echo "step.ndjson: a split entry of ImportStep.v is missing"; exit 1; }
done
[ "$char" -lt "$norm" ] && [ "$norm" -lt "$mad" ] && [ "$mad" -lt "$sparse" ] ||
  { echo "step.ndjson: unexpected order of the split entries"; exit 1; }
sparse_end=$(echo "$names" | awk -v l="$sparse" '$1 > l { print $1; exit }')
[ -n "$sparse_end" ] && [ "$sparse_end" -lt "$limits" ] || { echo "step.ndjson: unexpected entry after line $sparse"; exit 1; }
for c in BridgeCompose.ToneIndex BridgeCompose.ToneOfReturns BridgeCompose.EmptyByteReachesPanic BridgeCompose.emptyByteInput \
    BridgeComposeEntry.entryInputWith BridgeComposeEntry.entryLong BridgeShortPath.toneEntry \
    BridgeShortPath.flipLoopEntry BridgeGeneralEntry.Entry.temp \
    BridgeGeneralEntry.Entry.Runs BridgeGeneralEntry.Entry.RunsAt BridgeGeneralEntry.MainRunsAt \
    BridgeShortPath.ToneEntryRuns BridgeShortPath.toneEntryInput \
    LeanCodegen.EmitC.EntryPointClight.scalarCType LeanCodegen.EndToEnd.entryProgram \
    BridgeWrapOf.WrapOfFieldRunsAt BridgeWrapOf.wrapOfInput BridgeWrapOf.wrapOfFieldMain \
    BridgeWrapOf.FieldRunsOfRules BridgeWrapOf.BoxRule BridgeWrapOf.AllocRule BridgeWrapOf.SetRule \
    BridgeWrapOf.boxUInt32External BridgeWrapOf.allocCtorExternal BridgeWrapOf.ctorSetExternal \
    $C.Runtime.ConstructorAllocationMemory; do
  [ -n "$(line $c)" ] || { echo "step.ndjson: $c is not exported"; exit 1; }
done
echo "export step: BridgeCompose.ToneIndex at line $(line BridgeCompose.ToneIndex), BridgeCompose.ToneOfReturns at line $(line BridgeCompose.ToneOfReturns), BridgeCompose.EmptyByteReachesPanic at line $(line BridgeCompose.EmptyByteReachesPanic)"
# Only the statement: the proof BridgeCompose.toneOfReturns and EndToEnd.ToneOf.returns are not exported.
for c in BridgeCompose.toneOfReturns LeanCodegen.EndToEnd.ToneOf.returns LeanCodegen.EndToEnd.ToneOf.checked \
    BridgeCompose.emptyByteReachesPanic LeanCodegen.EndToEnd.EmptyByte.reachesPanic LeanCodegen.EndToEnd.EmptyByte.checked \
    BridgeComposeEntry.entryInput LeanCodegenTest.Program.ZeroParameterMain.entryProgram \
    BridgeShortPath.toneEntryPremisesAt LeanCodegen.EndToEnd.ToneOf.entry_runs LeanCodegen.EndToEnd.ToneOf.entryChecked \
    BridgeShortPath.flipLoopEntryPremisesAt BridgeShortPath.flipLoopEntryRuns LeanCodegen.EndToEnd.FlipLoop.returns \
    BridgeShortPath.toneEntryRuns LeanCodegen.EndToEnd.CheckedProgram.eq_of_input \
    BridgeGeneralEntry.Entry.runs_at BridgeGeneralEntry.Entry.runs_of_at BridgeGeneralEntry.Entry.PremisesAt \
    LeanCodegen.EndToEnd.entryProgram_runs_atCalls \
    LeanCodegen.EndToEnd.entryProgram_runs \
    BridgeWrapOf.wrapOfFieldRuns BridgeWrapOf.wrapOf_checked_input BridgeWrapOf.wrapOf_lowered_function \
    LeanCodegen.EndToEnd.WrapOf.wrapOfEntry_runs BridgeWrapOf.fieldRunsOfRules BridgeWrapOf.fieldRunsOfRulesOn \
    BridgeWrapOf.includesOn_of_externalRules \
    LeanCodegen.EndToEnd.WrapOf.CalledExternal LeanCodegen.EndToEnd.WrapOf.checked \
    LeanCodegen.EmitC.LP64ClightContext.context String.toList; do
  [ -z "$(line $c)" ] || { echo "step.ndjson: $c is exported (only the statement should be)"; exit 1; }
done
# The imported statement BridgeWrapOf.FieldRunsOfRules is bound to its Lean proof.
# The proof is not imported: its closure has 21788 constants (audit/bridge/scripts/Closure.lean,
# constructors and recursors included), its export below 18928 declarations in
# 3386411 lines (log/bind-digests.txt), and the closure reaches String.toList, Lean
# core's UTF-8 decoding and LP64ClightContext.context through the certificate WrapOf.checked
# (9049 constants) and the run fact WrapOf.wrapOfEntry_runs (21175) on their own.  The
# export of the theorem fieldRunsOfRules alone, from the BridgeWrapOf whose axioms the loop above
# checks, must have the type FieldRunsOfRules (the constant, no universe argument), declare no
# axiom but Lean's three and no unsafe declaration, and give the closure of FieldRunsOfRules,
# declaration for declaration (up to the file's numbering and binder names), as in step.ndjson.
# The pairs are a list, out/bind.txt, one line
# "THEOREM STATEMENT MODULE" each (certify's rocq/bind.txt format): this script's pair, then the
# lines of the file BIND_PAIRS names, if set (certify --bridge's pairs); each THEOREM is exported
# alone from its MODULE and bind_statement.py --list checks every pair against step.ndjson and
# writes log/bind-digests.txt, one line per pair: the sha256, line and declaration counts of the
# proof export and the closure digest.
echo "BridgeWrapOf.fieldRunsOfRules BridgeWrapOf.FieldRunsOfRules BridgeWrapOf" > "$work/out/bind.txt"
[ -z "${BIND_PAIRS:-}" ] || cat "$BIND_PAIRS" >> "$work/out/bind.txt"
while read -r b_thm b_stmt b_mod; do
  [ -n "$b_mod" ] || { echo "bind: no module for $b_thm in $work/out/bind.txt"; exit 1; }
  LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" "$b_mod" -- "$b_thm" \
    > "$work/out/proof-$b_thm.ndjson" 2> "$work/log/export-proof-$b_thm.log" ||
    { echo "export proof $b_thm: FAILED"; tail -5 "$work/log/export-proof-$b_thm.log"; exit 1; }
  echo "export proof ${b_thm##*.}: $(wc -l < "$work/out/proof-$b_thm.ndjson") lines, $(tail -1 "$work/log/export-proof-$b_thm.log")"
done < "$work/out/bind.txt"
python3 audit/bridge/scripts/bind_statement.py --list "$work/out/bind.txt" "$work/out" "$work/out/step.ndjson" \
  --digests "$work/log/bind-digests.txt" > "$work/log/bind.log" 2>&1 ||
  { echo "bind: FAILED"; cat "$work/log/bind.log"; exit 1; }
cat "$work/log/bind.log"
while read -r b_thm b_stmt b_mod; do rm -f "$work/out/proof-$b_thm.ndjson"; done < "$work/out/bind.txt"
sed -i "s/@CHAR_LINE@/$char/g; s/@NORM_LINE@/$norm/g; s/@MAD_LINE@/$mad/g; s/@SPARSE_LINE@/$sparse/g" \
  "$work/ImportStep.v"
sed -i "s/@SPARSE_END@/$sparse_end/g; s/@LIMITS_LINE@/$limits/g" "$work/ImportStep.v"
# ROOTS_AUTO, if set, names Lean constants of the step export (comma-separated;
# the programs of certify --bridge rows whose `==` at a UInt type is BEq.beq of
# Std.PreorderPackage.toBEq, so that their closure reaches the Std order classes, which the import
# declares with the unsafe-hierarchy flag outside compose/trusted-assumptions.txt).  lerefl.py --auto
# writes into $work the checked replacement of each theorem or definition of their closure that needs
# one (rule reduce: Lean's body with each closed term that reaches a flag printed as its weak-head
# reduct, the first that reaches none), the other lists of ../roots/lists.sh counted as replaced, and
# its pairs to log/auto-pairs.txt; roots_pairs appends them (ROOTS_AUTO_PAIRS), so import_tail
# loads each file before its constant's line and the ImportStep log must show each one used.  The
# import's assumption checks below decide; the per-root lines of log/auto.txt only predict them.
# An entry that the rules refuse (exit 3) leaves its constant imported as it is (log/auto.txt names it).
if [ -n "${ROOTS_AUTO:-}" ]; then
  au_rc=0
  (set -f; . audit/bridge/roots/lists.sh
   # the _sparseCasesOn replacements over CType read from the step export (lists.sh poly_export)
   poly_export "$work/out/step.ndjson" "$work" || exit 1
   au_with=""
   for a in $bridge $uint $plain $lerefl $nat $enc $u32 $utf8 $dec $int $poly; do au_with="$au_with --with $a"; done
   # shellcheck disable=SC2086
   python3 audit/bridge/roots/lerefl.py "$work/out/step.ndjson" --auto "$ROOTS_AUTO" --pairs "$work/log/auto-pairs.txt" \
     --out "$work" --trusted audit/bridge/compose/trusted-assumptions.txt --lean-v "$plugin/src/Lean.v" $au_with) \
    > "$work/log/auto.txt" 2>&1 || au_rc=$?
  case $au_rc in 0|3) [ -f "$work/log/auto-pairs.txt" ] || au_rc=1 ;; esac
  case $au_rc in 0|3) ;; *)
    echo "lerefl.py --auto: FAILED, exit $au_rc (log: $work/log/auto.txt)"; grep -v ': not an entry, ' "$work/log/auto.txt" | tail -20; exit 1 ;;
  esac
  ROOTS_AUTO_PAIRS=$work/log/auto-pairs.txt
  echo "lerefl.py --auto: exit $au_rc, $(wc -l < "$ROOTS_AUTO_PAIRS") files for $ROOTS_AUTO; $(grep -c ': reaches no import flag outside the list' "$work/log/auto.txt") of $(echo "$ROOTS_AUTO" | tr ',' ' ' | wc -w) roots predicted flag-free"
  grep ': still reaches \|: refused, ' "$work/log/auto.txt" | cut -c1-300 || true
fi
# The last import of ImportStep.v split at the checked replacements of
# ../roots/lists.sh whose constants the export declares after line $limits (compose/import_tail.sh).
. audit/bridge/compose/import_tail.sh
import_tail "$work/out/step.ndjson" "$work/ImportStep.v" || exit 1
tail_n=$(echo $tail_checked | wc -w)
echo "ImportStep tail: $tail_n checked replacements of roots/lists.sh declared after line $limits$([ -n "$tail_at" ] && echo ": $(echo "$tail_at" | tr '\n' ' ')")"

includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge"
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"

cd "$work"
files="ImportStep Types Cop ClightEq LeanIdent Expr Stmt Function Program Value Memory Scalar EvalExpr Offsets Access Statement Call Layout External Emitted KeepOpt Initial ToneOfCompose EmptyByteCompose
  ClightBackendSemantics BackendCertificateSemantics LeanClightRepresentation Mirror
  ClightExec LeanHeaderConstants LeanRuntimeContracts EntryCompose Compose DeterminateTermination
  FragmentCheck BridgeCheck EntryCheck ShortPath ToneEntry"
for f in $files; do
  # shellcheck disable=SC2086
  if ! $time_cmd rocq compile -test-mode -w -register-all $includes "$f.v" > "log/$f.log" 2>&1; then
    echo "rocq $f: FAILED (log: $work/log/$f.log)"; tail -20 "log/$f.log"; exit 1
  fi
  if [ "$f" = ImportStep ]; then
    n=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' "log/$f.log" | tail -1)
    s=$(grep -c '^Skipping' "log/$f.log" || true)
    [ -n "$n" ] && [ "$s" -eq 0 ] || { echo "rocq ImportStep: FAILED, $s skipped entries (log: $work/log/$f.log)"; exit 1; }
    for c in Char_ofNatAux_checked denote_toNormPoly_checked mul_add_div_f_checked lean64_proof_1_checked $tail_checked; do
      grep -q "is replaced by $c (type and body convertible)" "log/$f.log" ||
        { echo "rocq ImportStep: the replacement $c was not used"; exit 1; }
    done
    echo "rocq ImportStep: ok (Error Mode Fail), $n entries imported, 0 skipped, $((4 + tail_n)) checked replacements used, $(tail -1 "log/$f.log")"
  else
    echo "rocq $f: ok, $(tail -1 "log/$f.log")"
  fi
done
grep -q 'BridgeCompose_ToneOfReturns' log/ToneOfCompose.log ||
  { echo "ToneOfCompose.v: the Print of the imported statement is missing"; exit 1; }
grep -q 'BridgeCompose_EmptyByteReachesPanic' log/EmptyByteCompose.log ||
  { echo "EmptyByteCompose.v: the Print of the imported statement is missing"; exit 1; }
grep -q '^run_contracts_asm_terminates' log/EntryCompose.log ||
  { echo "EntryCompose.v: the Check of run_contracts_asm_terminates is missing"; exit 1; }
grep -q '^entry_end_to_end' log/EntryCompose.log ||
  { echo "EntryCompose.v: the Check of entry_end_to_end is missing"; exit 1; }
grep -q '^lean_asm_behaves_unique_of_calls' log/ShortPath.log ||
  { echo "ShortPath.v: the Check of lean_asm_behaves_unique_of_calls is missing"; exit 1; }
grep -q '^lean_asm_behaves_unique_of_check' log/ShortPath.log ||
  { echo "ShortPath.v: the Check of lean_asm_behaves_unique_of_check is missing"; exit 1; }
for t in lean_runs_to_return_of_final entry_runs_behaves entry_runs_instance entry_runs_arguments \
    terminates_behaves_unique asm_behaves_of_terminates lean_clight_terminates_of_check \
    entry_behaves_of_terminates main_runs_terminates entry_runs_terminates; do
  grep -q "^$t" log/ShortPath.log || { echo "ShortPath.v: the Check of $t is missing"; exit 1; }
done
for t in entry_bridge_check entry_check_at_erase entry_check_arguments; do
  grep -q "^$t" log/EntryCheck.log || { echo "EntryCheck.v: the Check of $t is missing"; exit 1; }
done
grep -q '^reach_from_closed' log/BridgeCheck.log ||
  { echo "BridgeCheck.v: the Check of reach_from_closed is missing"; exit 1; }
grep -q '^bridge_check_sound' log/BridgeCheck.log ||
  { echo "BridgeCheck.v: the Check of bridge_check_sound is missing"; exit 1; }
for t in tone_entry_runs_asm_behaves_unique flip_loop_entry_runs_asm_behaves_unique; do
  grep -q "^$t" log/ToneEntry.log || { echo "ToneEntry.v: the Check of $t is missing"; exit 1; }
done
# The assumption check of one theorem: pa_check MODE MODULE NAME KEY CHECK [LIST] writes
# PA_KEY.v, the Print Assumptions of Bridge.MODULE.NAME (after its Check when CHECK
# is 1), compiles it to log/PA_KEY.log, writes LOC_KEY.v (one Rocq Locate per import
# flag of the log that the list does not name) and compiles it to log/LOC_KEY.log,
# and runs ../scripts/check_assumptions.py in MODE (fail at every call here) to
# log/assumptions-KEY.txt.  It returns 1, after printing the log, when a step
# fails; in fail mode that includes an assumption outside the list.  The list is
# LIST, by default compose/trusted-assumptions.txt; a theorem that applies CompCert's
# proofs is checked against log/trusted-compiled.txt (that list and
# frontend/compiler-statement.txt together, written before compiled_checks below).
pa_check() {
  if [ "${pa_jobs:-1}" != 1 ] && [ -z "${pa_bg:-}" ]; then pa_spawn "$@"; return; fi
  pc_mode=$1 pc_mod=$2 pc_name=$3 pc_key=$4 pc_list=${6:-../../audit/bridge/compose/trusted-assumptions.txt}
  if [ "$5" = 1 ]; then
    printf 'Require Bridge.%s.\nCheck Bridge.%s.%s.\nPrint Assumptions Bridge.%s.%s.\n' \
      "$pc_mod" "$pc_mod" "$pc_name" "$pc_mod" "$pc_name" > "PA_$pc_key.v" || return 1
  else
    printf 'Require Bridge.%s.\nPrint Assumptions Bridge.%s.%s.\n' "$pc_mod" "$pc_mod" "$pc_name" > "PA_$pc_key.v" ||
      return 1
  fi
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "PA_$pc_key.v" > "log/PA_$pc_key.log" 2>&1 ||
    { echo "rocq PA_$pc_key: FAILED"; cat "log/PA_$pc_key.log"; return 1; }
  python3 ../../audit/bridge/scripts/check_assumptions.py --locate-queries "$pc_list" \
    "log/PA_$pc_key.log" "$pc_mod" > "LOC_$pc_key.v" ||
    { echo "check_assumptions.py --locate-queries: FAILED at $pc_mod.$pc_name"; return 1; }
  : > "log/LOC_$pc_key.log"
  if grep -q '^Locate ' "LOC_$pc_key.v"; then
    # shellcheck disable=SC2086
    rocq compile -test-mode -w -register-all $includes "LOC_$pc_key.v" > "log/LOC_$pc_key.log" 2>&1 ||
      { echo "rocq LOC_$pc_key: FAILED"; cat "log/LOC_$pc_key.log"; return 1; }
  fi
  python3 ../../audit/bridge/scripts/check_assumptions.py "$pc_list" \
      "log/PA_$pc_key.log" "$pc_mode" "log/LOC_$pc_key.log" > "log/assumptions-$pc_key.txt" ||
    { cat "log/assumptions-$pc_key.txt"; echo "assumption check: FAILED at $pc_mod.$pc_name"; return 1; }
}
# The assumption checks' pool: with PA_JOBS=N (1 to 8, default 1) up
# to N pa_check calls run at once; compose/pa_pool.sh (the PA_JOBS check, pa_spawn, pa_wait) says how.
. "$root/audit/bridge/compose/pa_pool.sh"
# The script's own regression cases: a flag
# whose long name Rocq wraps onto the next line is one flag, not an unparsed line
# (../scripts/tests/check_assumptions_test.sh).
bash ../../audit/bridge/scripts/tests/check_assumptions_test.sh > log/check-assumptions-tests.txt 2>&1 ||
  { cat log/check-assumptions-tests.txt; echo "assumption check tests: FAILED"; exit 1; }
echo "assumption check tests: ok, $(tail -1 log/check-assumptions-tests.txt)"
# mode:Module:theorem, all in fail mode against compose/trusted-assumptions.txt (the
# theorems checked against log/trusted-compiled.txt are those of compiled_checks below).
checks="fail:ShortPath:box_squash fail:ShortPath:lean_asm_behaves_unique_of_calls
  fail:ShortPath:lean_asm_behaves_unique_of_premises fail:ShortPath:lean_asm_behaves_unique_of_check
  fail:ShortPath:lean_runs_to_return_of_final fail:ShortPath:entry_runs_behaves
  fail:ShortPath:entry_runs_instance fail:ShortPath:entry_runs_arguments
  fail:ShortPath:terminates_behaves_unique fail:ShortPath:asm_behaves_of_terminates
  fail:ShortPath:lean_clight_terminates_of_calls fail:ShortPath:lean_clight_terminates_of_check
  fail:ShortPath:entry_behaves_of_terminates fail:ShortPath:main_runs_terminates
  fail:ShortPath:entry_runs_terminates
  fail:External:step1_lean_matched_no_runtime
  fail:ToneEntry:tone_entry_runs_asm_behaves_unique fail:ToneEntry:flip_loop_entry_runs_asm_behaves_unique
  fail:BridgeCheck:checked_of_build fail:BridgeCheck:program_of_lean_of_check fail:BridgeCheck:ids_check_sound
  fail:BridgeCheck:bridge_check_sound fail:BridgeCheck:reach_from_closed
  fail:EntryCheck:entry_program_of_lean
  fail:EntryCheck:entry_bridge_check fail:EntryCheck:entry_check_at_erase fail:EntryCheck:entry_check_arguments
  fail:FragmentCheck:stmt_fragment_b_sound fail:FragmentCheck:fundef_fragment_b_sound fail:Layout:sizes_agree_of_program fail:Layout:state_fragment_step
  fail:ToneOfCompose:tone_of_returns_of_lean fail:EmptyByteCompose:empty_byte_reaches_panic_of_lean
  fail:EmptyByteCompose:empty_byte_reaches_panic_compcert fail:EntryCompose:entry_program fail:EntryCompose:entry_prog_main
  fail:Access:binary_compare_pointer_match fail:Access:s5_fragment_agree fail:Access:s5_fragment_agree_lean
  fail:Access:malloc_match fail:Access:malloc_sem_match fail:EvalExpr:binary_agree_of_eq fail:FragmentCheck:s5_binop_b_sound
  fail:Access:mallocFree_match fail:Access:free_sem_match"
nfail=0
for t in $checks; do
  mode=${t%%:*} rest=${t#*:} mod=${rest%%:*} name=${rest#*:}
  [ "$mode" = fail ] || { echo "assumption check: $t is not in fail mode (every check of this file is)"; exit 1; }
  pa_check fail "$mod" "$name" "$name" 0 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for t in $checks; do
  mode=${t%%:*} rest=${t#*:} mod=${rest%%:*} name=${rest#*:}
  nfail=$((nfail + 1)); echo "assumption check (fail) $mod.$name: $(head -1 "log/assumptions-$name.txt")"
done
[ "$nfail" -eq 45 ] || { echo "assumption check: $nfail theorems in fail mode, expected 45"; exit 1; }
echo "short path: ok, $nfail theorems in fail mode with 0 assumptions not in compose/trusted-assumptions.txt but import flags Located as module aliases of listed flags (box_squash, terminates_behaves_unique (every determinate semantics), asm_behaves_of_terminates (the assembly step, at lean_forward_simulation), lean_clight_terminates_of_calls and lean_clight_terminates_of_check (the Clight-level termination), entry_behaves_of_terminates, main_runs_terminates (every imported input, zero-parameter main, word and runtime family, from MainRunsAt and bridge_check at the program), entry_runs_terminates (every imported Entry and runtime family, from Entry.RunsAt and bridge_check at the entry program, main_runs_terminates at the C0 wrapper), lean_asm_behaves_unique_of_calls, lean_asm_behaves_unique_of_premises, lean_asm_behaves_unique_of_check, lean_runs_to_return_of_final, entry_runs_behaves (every imported Entry, from Entry.Runs and bridge_check at the entry program, entry_runs_terminates at the empty runtime), entry_runs_instance (every imported Entry, from Entry.Runs and entry_check at its input), entry_runs_arguments (a family: from entry_check at one Entry to every Entry with the same input, callee, temp and fn and arguments of the same scalarCType, with Entry.Runs at each), step1_lean_matched_no_runtime (every external function at the empty runtime), tone_entry_runs_asm_behaves_unique (the statement of the short path at the imported statement BridgeShortPath.ToneEntryRuns, one entry_runs_instance) and flip_loop_entry_runs_asm_behaves_unique (the worked instance at the imported statement Entry.Runs flipLoopEntry, one entry_runs_instance, entry_check by computation), checked_of_build, program_of_lean_of_check, ids_check_sound, bridge_check_sound, reach_from_closed (the fixpoint of reach_from, every program), entry_program_of_lean, entry_bridge_check (every checked program and entry function), entry_check_at_erase (every function), entry_check_arguments (a family over the argument lists of the C0 wrapper callEntry), stmt_fragment_b_sound, fundef_fragment_b_sound, sizes_agree_of_program, state_fragment_step, tone_of_returns_of_lean, empty_byte_reaches_panic_of_lean, empty_byte_reaches_panic_compcert, entry_program, entry_prog_main, binary_compare_pointer_match, s5_fragment_agree, s5_fragment_agree_lean, malloc_match, malloc_sem_match, binary_agree_of_eq, s5_binop_b_sound, mallocFree_match, free_sem_match)"
echo "compose: ok, tone_of_returns_of_lean, empty_byte_reaches_panic_of_lean and empty_byte_reaches_panic_compcert over the imported statements BridgeCompose.ToneOfReturns and BridgeCompose.EmptyByteReachesPanic, entry_program, entry_prog_main, entry_asm_terminates and entry_end_to_end (premises open: the two runtime contracts) at the imported program BridgeComposeEntry.entryInputWith BridgeComposeEntry.entryLong, run_contracts_asm_terminates, the short-path theorems of ShortPath.v (Lean premise open) with the assumption check; ImportStep (Error Mode Fail): $n entries imported, 0 skipped"
trap 'st=$?; trap - EXIT
if [ "$st" -eq 0 ]; then echo "must-pass part: ok (exit status 0; every check of this file is in fail mode)"
else echo "must-pass part: FAILED (exit status $st)"; fi
exit "$st"' EXIT
# The theorems that apply CompCert's correctness proof or its proof axioms, Axioms.proof_irr or
# Eq_rect_eq.eq_rect_eq, and entry_end_to_end, in fail
# mode against log/trusted-compiled.txt: compose/trusted-assumptions.txt and
# frontend/compiler-statement.txt together (the CompCert Parameters transf_clight_program reads,
# Axioms.proof_irr and the three CompCert proof axioms Eqdep.Eq_rect_eq.eq_rect_eq,
# Events.external_functions_properties and Events.inline_assembly_properties, each with its class
# there).  entry_cp_nf_eq and entry_run_shape list Axioms.proof_irr alone outside
# compose/trusted-assumptions.txt (EntryCompose.program_eq_fields); the other five list CompCert's
# Parameters and proof axioms.  The front-end, admitted-call and WrapOf blocks below read the same
# file.
cat ../../audit/bridge/compose/trusted-assumptions.txt ../../audit/bridge/frontend/compiler-statement.txt > log/trusted-compiled.txt
compiled_checks="EntryCompose:run_contracts_asm_terminates EntryCompose:entry_cp_nf_eq EntryCompose:entry_run_shape
  EntryCompose:entry_end_to_end Compose:lean_asm_terminates_of_calls Compose:lean_asm_terminates
  Compose:return_zero_asm_terminates"
ncompiled=0 compiled_counts=""
for t in $compiled_checks; do
  mod=${t%%:*} name=${t#*:}
  pa_check fail "$mod" "$name" "$name" 0 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for t in $compiled_checks; do
  mod=${t%%:*} name=${t#*:}
  ncompiled=$((ncompiled + 1)); echo "assumption check (fail, log/trusted-compiled.txt) $mod.$name: $(head -1 "log/assumptions-$name.txt")"
  compiled_counts="$compiled_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$name.txt" | head -1)"
done
[ "$ncompiled" -eq 7 ] || { echo "assumption check: $ncompiled theorems against log/trusted-compiled.txt, expected 7"; exit 1; }
echo "compiled list: ok, $ncompiled theorems (run_contracts_asm_terminates, entry_cp_nf_eq, entry_run_shape, entry_end_to_end, lean_asm_terminates_of_calls, lean_asm_terminates, return_zero_asm_terminates) in fail mode with 0 assumptions not in compose/trusted-assumptions.txt and frontend/compiler-statement.txt (log/trusted-compiled.txt) but import flags Located as module aliases of listed flags (assumptions:$compiled_counts)"

# The runtime contracts enter the theorems only as premises.
# For each theorem below, PS_<name>.v holds its Check and its Print
# Assumptions; audit/bridge/scripts/check_premises.py fails if a runtime
# contract (a record or field of LeanRuntimeContracts.v or
# LeanRuntimeHelpers.v, a lean_ external, a second extcall semantics) is an
# Axiom or Parameter, or if a contract record of the statement is in a
# position it cannot read, and lists the premises.
# Then audit/bridge/scripts/tests/run_tests.sh checks the script on its
# passing and failing logs.  The helper contracts (LeanRuntimeHelpers.v)
# are compiled here, after LeanRuntimeContracts.v, with the same edit of
# their CompCert Require Import lines, and then EntryHelpers.v, their
# disjointness premise at EntryCompose.entry_inits.  Last,
# audit/compcert/ccomp_helpers.sh fails if ccomp's x86_64 code of an
# emitted C file calls one of CompCert's __compcert_ runtime helpers, or if
# the helper calls of lean.h's inline functions differ from the recorded 8.
cp ../../audit/compcert/LeanRuntimeHelpers.v .
sed -i 's/^Require Import Coqlib /From compcert Require Import Coqlib /; s/^Require Import Events /From compcert Require Import Events /' LeanRuntimeHelpers.v
[ "$(grep -c '^From compcert Require Import \(Coqlib\|Events\) ' LeanRuntimeHelpers.v)" -eq 2 ] ||
  { echo "LeanRuntimeHelpers.v: the CompCert Require Import lines were not found"; exit 1; }
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes LeanRuntimeHelpers.v > log/LeanRuntimeHelpers.log 2>&1 ||
  { echo "rocq LeanRuntimeHelpers: FAILED (log: $work/log/LeanRuntimeHelpers.log)"; tail -20 log/LeanRuntimeHelpers.log; exit 1; }
echo "rocq LeanRuntimeHelpers: ok, $(tail -1 log/LeanRuntimeHelpers.log)"
cp ../../audit/compcert/EntryHelpers.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes EntryHelpers.v > log/EntryHelpers.log 2>&1 ||
  { echo "rocq EntryHelpers: FAILED (log: $work/log/EntryHelpers.log)"; tail -20 log/EntryHelpers.log; exit 1; }
echo "rocq EntryHelpers: ok, $(tail -1 log/EntryHelpers.log)"
printf '%s\n' "$includes" > .includes
ps_logs=""
for t in ShortPath.box_squash ShortPath.lean_asm_behaves_unique_of_calls \
    EntryCompose.run_contracts_asm_terminates EntryCompose.entry_end_to_end \
    LeanRuntimeContracts.run_contracts_terminates \
    LeanRuntimeContracts.initializers_disjoint_initializers \
    LeanRuntimeHelpers.helper_contracts_satisfiable \
    LeanRuntimeHelpers.helpers_disjoint_initializers \
    LeanRuntimeHelpers.helper_contracts_satisfiable_initializers \
    EntryHelpers.entry_helpers_disjoint EntryHelpers.entry_helper_contracts_satisfiable; do
  m=${t%%.*} name=${t#*.}
  printf 'Require Bridge.%s.\nCheck Bridge.%s.\nPrint Assumptions Bridge.%s.\n' "$m" "$t" "$t" > "PS_$name.v"
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "PS_$name.v" > "log/PS_$name.log" 2>&1 ||
    { echo "rocq PS_$name: FAILED"; cat "log/PS_$name.log"; exit 1; }
  ps_logs="$ps_logs log/PS_$name.log"
done
# shellcheck disable=SC2086
if ! python3 ../../audit/bridge/scripts/check_premises.py $ps_logs > log/premises.txt; then
  cat log/premises.txt; echo "premise check: FAILED"; exit 1
fi
cat log/premises.txt
bash ../../audit/bridge/scripts/tests/run_tests.sh > log/premises-tests.txt 2>&1 ||
  { cat log/premises-tests.txt; echo "premise check tests: FAILED"; exit 1; }
echo "premise check: ok, $(grep -c '^  premise:' log/premises.txt) contract premises and no runtime-contract assumption in $(echo $ps_logs | wc -w) theorems; $(tail -1 log/premises-tests.txt)"
sh ../../audit/compcert/ccomp_helpers.sh > log/ccomp-helpers.txt 2>&1 ||
  { cat log/ccomp-helpers.txt; echo "ccomp helper check: FAILED"; exit 1; }
echo "ccomp helper check: ok, $(tail -1 log/ccomp-helpers.txt)"
# audit/compcert/Internalize.v, a program that calls a runtime
# helper as an external function and one that contains the helper's body as an
# internal function (ccomp's export): the forward simulation over every program
# pair and every set of replaced helpers, its join at semantics2, and the
# instance annot_internalized.  audit/compcert/HelperBodies.v or HelperAlloc.v: the
# bodies of lean.h helpers in ccomp's export (after SimplLocals) meet their contracts
# (each helper with a body there, of those that ccomp compiles as internal
# functions in helper_exports.sh's eight exports; audit/compcert/README.md lists them, and
# audit/compcert/helper_exports.py pins the counts, EXPECTED).
# audit/compcert/AllocCtorMatch.v: premise P of ContractEntry.v's
# contract_alloc_ctor_includes at Runtime.ConstructorAllocationMemory (an export
# root above).  audit/compcert/InternalizeOn.v: Internalize.internalize
# with ext_meets at the arguments a predicate admits, given calls_admitted (HelperCtor.v,
# in its block below, requires it).  Every theorem of Internalize.v,
# InternalizeOn.v, HelperBodies.v, HelperAlloc.v, HelperHeader.v, HelperAccess.v and
# AllocCtorMatch.v is checked here in fail mode
# against compose/trusted-assumptions.txt.  audit/compcert/HelperArith.v:
# lean.h's unsigned arithmetic helpers (lean_uint{8,16,32,64}_* and lean_usize_*), one
# family over widths and operations: arith_fn, the body ccomp exports for each, and
# arith_meets: for every helper of the family with a contract
# (LeanRuntimeContracts.uint_functions, 79 helpers), arith_fn meets the contract; its
# theorems are checked here in fail mode too (helper_exports.sh checks arith_fn against the
# exports).
for f in Internalize InternalizeOn HelperBodies HelperAlloc HelperArith HelperHeader HelperAccess AllocCtorMatch; do
  cp "../../audit/compcert/$f.v" .
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes "$f.v" > "log/$f.log" 2>&1 ||
    { echo "rocq $f: FAILED (log: $work/log/$f.log)"; tail -20 "log/$f.log"; exit 1; }
  echo "rocq $f: ok, $(tail -1 "log/$f.log")"
done
# Every Theorem, Lemma and Corollary of InternalizeOn.v, HelperBodies.v, HelperAlloc.v,
# HelperArith.v, HelperHeader.v, HelperAccess.v and AllocCtorMatch.v, read from the files.
d1_names="Internalize:sem_clight Internalize:senv_ext Internalize:internalize Internalize:entry1_cenv
  Internalize:entry2_cenv Internalize:internalize_simpl Internalize:internalized_refl Internalize:annot_body
  Internalize:annot_internalized Internalize:annot_sim
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/InternalizeOn:\2/p' ../../audit/compcert/InternalizeOn.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperBodies:\2/p' ../../audit/compcert/HelperBodies.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperAlloc:\2/p' ../../audit/compcert/HelperAlloc.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperArith:\2/p' ../../audit/compcert/HelperArith.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperHeader:\2/p' ../../audit/compcert/HelperHeader.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperAccess:\2/p' ../../audit/compcert/HelperAccess.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/AllocCtorMatch:\2/p' ../../audit/compcert/AllocCtorMatch.v)"
for fn in $d1_names; do
  file=${fn%%:*}; name=${fn#*:}
  pa_check fail "$file" "$name" "${file}_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "internalization: ok, $(echo $d1_names | wc -w) theorems of Internalize.v, InternalizeOn.v, HelperBodies.v, HelperAlloc.v, HelperArith.v, HelperHeader.v, HelperAccess.v and AllocCtorMatch.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $d1_names))"
# The export equality.  audit/compcert/helper_exports.sh exports the
# C4 modules ToneOf, ExitSeven, EmptyByte and WrapOf and the wrappers ToneOfWrap,
# ExitSevenWrap, WrapOfWrap (WrapOf.c with a main at the word 7) and CallChainWrap (CallChain.c with a main at the byte 7) with
# ccomp-cert at the pinned flags and checks by vm_compute
# that SimplLocals.transf_function of each lean.h helper in them is its body in
# HelperBodies.v (at SimplLocals.add_debug_params, with and without -g, which
# audit/compcert/HelperExports.v's debug_ok_simpl covers), and that the
# composites satisfy obj_layout and ctor_layout.  It fails on a mismatch, on a
# helper that has no body and is not one the README lists as left, and unless
# the counts of helpers, occurrences and those with a body are the ones that
# helper_exports.py pins (EXPECTED).
COMPCERT_TREE=$tree sh ../../audit/compcert/helper_exports.sh . > log/helper-exports.txt 2>&1 ||
  { cat log/helper-exports.txt; echo "helper export equality: FAILED"; exit 1; }
echo "helper export equality: ok, $(tail -1 log/helper-exports.txt | sed 's/^helper_exports.sh: ok, //')"
# The one copies of the boolean decisions on Clight syntax (ClightEq.v)
# and of Lean's identifiers (LeanIdent.v) (compose/clight-eq.sh; it ends in $root/$work).
cd "$root" || exit 1
. audit/bridge/compose/clight-eq.sh
# audit/compcert/HelperSetters.v, the nine store setters of
# lean.h that the generated runtime calls besides lean_ctor_set (the six scalar setters,
# lean_ctor_set_usize, lean_ctor_set_tag and lean_closure_set: its lean_setters, at which
# ContractEntry.v below states setter_table).  ONE theorem for every setter s of
# lean_setters, setter_meets: s's body, in the form SimplLocals gives it, meets setter_out s
# under function_entry2 (no event, Vundef, and exactly the memory of the Clight assignment of
# the value at s's type, bit field and offset); setters_meet_at, the same at every program
# after SimplLocals whose functions a computable check (export_ok) pairs with lean_setters,
# given the program's composites and callees.  The instances: Setters.c, one call of each of
# the nine, is exported with ccomp-cert at helper_exports.sh's pinned flags against the
# patched lean.h of the export equality above, and the generated CheckSetters.v proves the premises of
# setters_meet_at at the export by evaluation (vm_compute, with and without -g), so
# setters_export_meet states that the nine exported bodies after SimplLocals meet their
# outcomes, with no premise (one program, whose bodies are lean.h's).
# setters_ok, the same check as one boolean at every program before SimplLocals, with
# setters_ok_sound (the premises of setters_meet_at wherever it is true), setters_ok_meet and
# setters_ok_includes (each of the nine runs through its body at every Clight assignment of a
# cast value, setter_body_includes); CheckSetters.v's setters_export_ok evaluates it to true at
# the export and setters_export_runs states the nine runs there; setter_name_inj (the nine
# names are distinct, ContractEntry.setter_table_meets picks the setter by it).  Every Theorem, Lemma and
# Corollary of HelperSetters.v, and setters_export_meet, setters_export_ok and
# setters_export_runs, is checked in fail mode against compose/trusted-assumptions.txt.
cp ../../audit/compcert/HelperSetters.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes HelperSetters.v > log/HelperSetters.log 2>&1 ||
  { echo "rocq HelperSetters: FAILED (log: $work/log/HelperSetters.log)"; tail -20 log/HelperSetters.log; exit 1; }
echo "rocq HelperSetters: ok, $(tail -1 log/HelperSetters.log)"
cat > Setters.c <<'EOF'
#include <lean/lean.h>
void setters(lean_object * o, unsigned i, double d, float f, uint8_t a, uint16_t b, uint32_t c, uint64_t e, size_t s, lean_object * v) {
  lean_ctor_set_float(o, i, d);
  lean_ctor_set_float32(o, i, f);
  lean_ctor_set_uint8(o, i, a);
  lean_ctor_set_uint16(o, i, b);
  lean_ctor_set_uint32(o, i, c);
  lean_ctor_set_uint64(o, i, e);
  lean_ctor_set_usize(o, i, s);
  lean_ctor_set_tag(o, a);
  lean_closure_set(o, i, v);
}
EOF
rm -f ExportSetters.v
"${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of the certified CompCert 3.18 tree}" -S -fno-cse -fno-redundancy -DNDEBUG \
  -DLEAN_COMPCERT -I "$root/audit/fixtures/compcert-include" -I "$root/build/helper-exports/include" \
  -export-clight ExportSetters.v Setters.c -o Setters.s > log/export-Setters.log 2>&1 && [ -f ExportSetters.v ] ||
  { cat log/export-Setters.log; echo "ccomp-cert -export-clight Setters.c: FAILED"; exit 1; }
cat > CheckSetters.v <<'EOF'
(* Generated by compose/run.sh (the HelperSetters block) from ExportSetters.v: do not edit. *)
From compcert Require Import Coqlib Maps Errors AST Globalenvs Ctypes Clight Clightdefs.
From compcert Require SimplLocals.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperSetters.
Require Import HelperExports.HelperExports Bridge.ExportSetters.

Ltac export_eq := vm_compute; destruct (Compopts.debug tt); reflexivity.
Ltac ids_ne := let H := fresh in intro H; vm_compute in H; discriminate H.
Ltac at_src := match goal with |- at_sym ?ge ?id _ =>
  let b := eval vm_compute in (Genv.find_symbol ge id) in
  match b with Some ?b' => exists b'; split; vm_compute; reflexivity end end.

(** The nine setters of the export of Setters.c, in the order of [lean_setters], with their
    index and value parameters. *)
Definition exported : list (ident * function * ident * ident) :=
  (_lean_ctor_set_float, f_lean_ctor_set_float, _offset, _v) ::
  (_lean_ctor_set_float32, f_lean_ctor_set_float32, _offset, _v) ::
  (_lean_ctor_set_uint8, f_lean_ctor_set_uint8, _offset, _v) ::
  (_lean_ctor_set_uint16, f_lean_ctor_set_uint16, _offset, _v) ::
  (_lean_ctor_set_uint32, f_lean_ctor_set_uint32, _offset, _v) ::
  (_lean_ctor_set_uint64, f_lean_ctor_set_uint64, _offset, _v) ::
  (_lean_ctor_set_usize, f_lean_ctor_set_usize, _i, _v) ::
  (_lean_ctor_set_tag, f_lean_ctor_set_tag, _i, _new_tag) ::
  (_lean_closure_set, f_lean_closure_set, _i, _a) :: nil.

(** By evaluation, in both cases of SimplLocals' debug flag: [export_ok] at each of the nine. *)
Lemma export_setters: Forall2 (export_ok prog SimplLocals.add_debug_params _o _t'1 __884
  _lean_ctor_obj_cptr _lean_to_closure __899 _m_objs _m_tag) lean_setters exported.
Proof.
  unfold lean_setters, exported.
  repeat (apply Forall2_cons;
    [cbv beta iota delta [export_ok]; split; [at_src|]; split; [export_eq|]; repeat split; ids_ne|]).
  apply Forall2_nil.
Qed.

Lemma export_obj_layout: obj_layout (globalenv prog) __884 _m_rc _m_cs_sz _m_other _m_tag.
Proof.
  unfold obj_layout. change (genv_cenv (globalenv prog)) with (prog_comp_env prog).
  assert (M: option_map co_members ((prog_comp_env prog) ! __884) =
    Some (obj_members _m_rc _m_cs_sz _m_other _m_tag)) by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog) ! __884) as [co|]; [|discriminate M].
  injection M as M. exists co. split; [reflexivity | exact M].
Qed.

Lemma export_ctor_layout: ctor_layout (globalenv prog) __884 __891 _m_header _m_objs.
Proof.
  unfold ctor_layout. change (genv_cenv (globalenv prog)) with (prog_comp_env prog).
  assert (S: option_map co_sizeof ((prog_comp_env prog) ! __884) = Some lean_object_size)
    by (vm_compute; reflexivity).
  assert (M: option_map co_members ((prog_comp_env prog) ! __891) =
    Some (Member_plain _m_header (Tstruct __884 noattr) ::
          Member_plain _m_objs (tarray (tobj __884) 0) :: nil)) by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog) ! __884) as [co|]; [|discriminate S].
  destruct ((prog_comp_env prog) ! __891) as [cco|]; [|discriminate M].
  injection S as S. injection M as M. exists co, cco. auto.
Qed.

Lemma export_closure_layout:
  closure_layout (globalenv prog) __884 __899 _m_header _m_fun _m_arity _m_num_fixed _m_objs.
Proof.
  unfold closure_layout. change (genv_cenv (globalenv prog)) with (prog_comp_env prog).
  assert (S: option_map co_sizeof ((prog_comp_env prog) ! __884) = Some lean_object_size)
    by (vm_compute; reflexivity).
  assert (M: option_map co_members ((prog_comp_env prog) ! __899) =
    Some (clo_members __884 _m_header _m_fun _m_arity _m_num_fixed _m_objs)) by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog) ! __884) as [co|]; [|discriminate S].
  destruct ((prog_comp_env prog) ! __899) as [cco|]; [|discriminate M].
  injection S as S. injection M as M. exists co, cco. auto.
Qed.

(** THE NINE INSTANCES: at ccomp-cert's export of Setters.c after SimplLocals
    ([tp]), each of the nine setters of [lean_setters] is, at its symbol, a function that meets
    [setter_out] of its record under [function_entry2] in [globalenv tp].
    [HelperSetters.setters_meet_at] at this program, its premises by evaluation.  No premise
    is left; one program, whose bodies are lean.h's. *)
Theorem setters_export_meet: forall tp, SimplLocals.transf_program prog = OK tp ->
  Forall2 (fun s e => let '(id, f, _, _) := e in exists f',
      at_sym (globalenv tp) id f' /\ SimplLocals.transf_function f = OK f' /\
      body_meets function_entry2 (setter_out (globalenv tp) s) f' (globalenv tp))
    lean_setters exported.
Proof.
  intros tp T.
  apply (setters_meet_at prog tp T _ (debug_ok_simpl _) _o _t'1 __884 __891 __899 _m_rc _m_cs_sz
    _m_other _m_tag _m_header _m_header _m_fun _m_arity _m_num_fixed _m_objs _lean_ctor_obj_cptr
    _lean_to_closure _lean_to_ctor _o _t'1 f_lean_to_ctor f_lean_to_closure f_lean_ctor_obj_cptr);
    match goal with
    | |- _ <> _ => ids_ne
    | |- obj_layout _ _ _ _ _ _ => exact export_obj_layout
    | |- ctor_layout _ _ _ _ _ => exact export_ctor_layout
    | |- closure_layout _ _ _ _ _ _ _ _ => exact export_closure_layout
    | |- at_sym _ _ _ => at_src
    | |- SimplLocals.transf_function _ = _ => export_eq
    | |- Forall2 _ _ _ => exact export_setters
    end.
Qed.

(** THE CHECK AT THE EXPORT: [HelperSetters.setters_ok] is [true] at ccomp-cert's
    export of Setters.c, at the identifiers above and the entries of [exported], by evaluation
    in both cases of SimplLocals' debug flag (unfolded first, so that no evaluation is stuck at
    [Compopts.debug tt]). *)
Lemma setters_export_ok: setters_ok prog _o _t'1 __884 __891 __899 _m_rc _m_cs_sz _m_other _m_tag
  _m_header _m_header _m_fun _m_arity _m_num_fixed _m_objs _lean_ctor_obj_cptr _lean_to_closure
  _lean_to_ctor _o _t'1 (map entry_ids exported) = true.
Proof.
  cbv delta [setters_ok simpl_is entries_ok SimplLocals.transf_function SimplLocals.simpl_stmt
    SimplLocals.Sset_debug SimplLocals.add_debug_vars SimplLocals.add_debug_params].
  destruct (Compopts.debug tt); vm_compute; reflexivity.
Qed.

(** THE NINE RUNS AT THE EXPORT: at ccomp-cert's export of Setters.c after
    SimplLocals ([tp]), each of the nine setters of [lean_setters] is, at its symbol, a function
    that runs from its call to its return through its body, with no event and the result
    [Vundef], to the memory of every Clight assignment of a cast value at its l-value
    ([setter_runs]).  [HelperSetters.setters_ok_includes] at [setters_export_ok]; no premise
    is left; one program, whose bodies are lean.h's. *)
Theorem setters_export_runs: forall tp, SimplLocals.transf_program prog = OK tp ->
  Forall2 (fun s e => let '(id, _, _) := e in exists f',
      at_sym (globalenv tp) id f' /\ setter_runs (globalenv tp) s f') lean_setters (map entry_ids exported).
Proof.
  intros tp T.
  exact (setters_ok_includes prog tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ setters_export_ok T (debug_ok_simpl _)).
Qed.
EOF
hs_includes=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
for v in ExportSetters CheckSetters; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes "$v.v" > "log/$v.log" 2>&1 ||
    { echo "rocq $v: FAILED (log: $work/log/$v.log)"; tail -20 "log/$v.log"; exit 1; }
done
hs_names="$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperSetters:\2/p' ../../audit/compcert/HelperSetters.v) CheckSetters:setters_export_meet CheckSetters:setters_export_ok CheckSetters:setters_export_runs"
[ "$(echo $hs_names | wc -w)" -eq 28 ] || { echo "store setters: expected 28 theorems, found: $hs_names"; exit 1; }
hs_counts=""
for fn in $hs_names; do
  file=${fn%%:*}; name=${fn#*:}
  pa_check fail "$file" "$name" "${file}_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for fn in $hs_names; do
  file=${fn%%:*}; name=${fn#*:}
  hs_counts="$hs_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-${file}_$name.txt" | tail -1)"
done
includes=$hs_includes
echo "store setters: ok, setter_meets for every setter of lean_setters, setters_ok_sound, setters_ok_meet and setters_ok_includes at every program that passes setters_ok, and setters_export_meet, setters_export_ok and setters_export_runs at ccomp-cert's export of the nine; $(echo $hs_names | wc -w) theorems of HelperSetters.v and CheckSetters.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$hs_counts)"
# audit/compcert/HelperSetters1.v, the nine store setters under function_entry1 (ccomp's
# semantics before SimplLocals, Clight.step1: the entry puts each parameter in a fresh block of
# memory, the body reads it there, the return frees it).  ONE theorem for every setter s of
# lean_setters, setter1_runs: s's body before SimplLocals (setter1_fn s, the bodies of the
# export with the parameters as variables) runs from the call on set_args s (Vptr b o) i x, at
# every value x of the parameter type, to Returnstate Vundef with no event, into a memory m2
# that agrees with the memory m1 of the Clight assignment of x at s's l-value on every block of
# the memory at the call (Mem.unchanged_on; the parameter blocks are the new blocks of m2,
# freed); setter1_inject: every injection j of a memory m0 into m1 is one into m2 (at j the
# identity on the blocks of the memory at the call and m0 = m1, the injection of m1 into m2
# when m1 injects into itself that way); setters_run1: setter1_runs with the
# callees lean_ctor_obj_cptr, lean_to_ctor and lean_to_closure at their symbols, no premise
# about their runs.  The proof is direct (SimplLocalsproof relates the two entries in the
# other direction).  Every Theorem, Lemma and Corollary of HelperSetters1.v is checked in fail
# mode against compose/trusted-assumptions.txt.
# The bodies that setters_run1 assumes are checked at the export.
# setters1_ok of HelperSetters1.v is one boolean at a program before SimplLocals: the function
# at each of the nine symbols is setter1_fn s, the functions at the callees' symbols are
# to_ctor1_fn and obj_cptr1_fn, the composites are lean.h's and the identifiers are distinct
# as setters_run1 asks; setters1_ok_runs is setters_run1 in the program's global environment
# wherever it is true.  The generated CheckSetters1.v evaluates it to true at ExportSetters.v
# above (setters_export1_ok): ccomp-cert's Clight export of Setters.c, which is the program
# before SimplLocals, at helper_exports.sh's pinned flags (without -g; with -g ccomp-cert adds
# __builtin_debug annotations to the bodies, which setter1_fn does not have).
# setters_export_run1 is setters_run1 in that program's global environment, no premise left
# (one program, whose bodies are lean.h's).  Both are checked in fail mode as well.
cp ../../audit/compcert/HelperSetters1.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes HelperSetters1.v > log/HelperSetters1.log 2>&1 ||
  { echo "rocq HelperSetters1: FAILED (log: $work/log/HelperSetters1.log)"; tail -20 log/HelperSetters1.log; exit 1; }
echo "rocq HelperSetters1: ok, $(tail -1 log/HelperSetters1.log)"
cat > CheckSetters1.v <<'EOF'
(* Generated by compose/run.sh (the HelperSetters1 block) from ExportSetters.v: do not edit. *)
From compcert Require Import Coqlib AST Globalenvs Ctypes Clight.
Require Import Bridge.HelperBodies Bridge.HelperSetters Bridge.HelperSetters1.
Require Import Bridge.ExportSetters Bridge.CheckSetters.

(** THE CHECK AT THE RAW EXPORT: [HelperSetters1.setters1_ok] is [true]
    at ccomp-cert's Clight export of Setters.c ([prog], the program before SimplLocals, at
    helper_exports.sh's pinned flags, without [-g]), at the identifiers of
    [CheckSetters.setters_export_ok] and the entries of [exported], by evaluation: the functions
    at the nine setters' symbols are their bodies [setter1_fn s] of HelperSetters1.v, and the
    functions at [lean_to_ctor], [lean_to_closure] and [lean_ctor_obj_cptr] are the callees'
    bodies there. *)
Lemma setters_export1_ok: setters1_ok prog _o _t'1 __884 __891 __899 _m_rc _m_cs_sz _m_other _m_tag
  _m_header _m_header _m_fun _m_arity _m_num_fixed _m_objs _lean_ctor_obj_cptr _lean_to_closure
  _lean_to_ctor _o _t'1 (map entry_ids exported) = true.
Proof. vm_compute. reflexivity. Qed.

(** THE NINE RUNS AT THE RAW EXPORT: at ccomp-cert's Clight export of
    Setters.c ([prog], before SimplLocals), each of the nine setters of [lean_setters] is, at its
    symbol, its body [setter1_fn s], and that body runs under [function_entry1] in
    [globalenv prog] as [setter_runs1] states ([HelperSetters1.setters_run1] in the export's
    global environment: [setters1_ok_runs] at [setters_export1_ok]).  No premise is left; one
    program, whose bodies are lean.h's. *)
Theorem setters_export_run1: Forall2 (fun s e => let '(id, i, v) := e in
    at_sym (globalenv prog) id
      (setter1_fn s _o i v _t'1 __884 _lean_ctor_obj_cptr _lean_to_closure __899 _m_objs _m_tag) /\
    setter_runs1 (globalenv prog) s
      (setter1_fn s _o i v _t'1 __884 _lean_ctor_obj_cptr _lean_to_closure __899 _m_objs _m_tag))
  lean_setters (map entry_ids exported).
Proof.
  pose proof (setters1_ok_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ setters_export1_ok) as R.
  exact R.
Qed.
EOF
hs1_includes=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes CheckSetters1.v > log/CheckSetters1.log 2>&1 ||
  { echo "rocq CheckSetters1: FAILED (log: $work/log/CheckSetters1.log)"; tail -20 log/CheckSetters1.log; exit 1; }
echo "rocq CheckSetters1: ok, $(tail -1 log/CheckSetters1.log)"
hs1_names="$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/HelperSetters1:\2/p' ../../audit/compcert/HelperSetters1.v) CheckSetters1:setters_export1_ok CheckSetters1:setters_export_run1"
[ "$(echo $hs1_names | wc -w)" -eq 43 ] ||
  { echo "store setters under function_entry1: expected 43 theorems, found: $hs1_names"; exit 1; }
hs1_counts=""
for fn in $hs1_names; do
  file=${fn%%:*}; name=${fn#*:}
  pa_check fail "$file" "$name" "${file}_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for fn in $hs1_names; do
  file=${fn%%:*}; name=${fn#*:}
  hs1_counts="$hs1_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-${file}_$name.txt" | tail -1)"
done
includes=$hs1_includes
echo "store setters under function_entry1 (at the export): ok, setter1_runs for every setter of lean_setters, setter1_inject and setters_run1, setters1_ok_runs at every program that passes setters1_ok, and setters_export1_ok and setters_export_run1 at ccomp-cert's export of the nine before SimplLocals; $(echo $hs1_names | wc -w) theorems of HelperSetters1.v and CheckSetters1.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$hs1_counts)"
# compose/ContractEntry.v,
# the entry theorem at a runtime that calls runtime functions: the contract
# runtime of a table of CompCert contracts, its step1_lean_matched from
# table_allows (allows, HelperBodies.v, at the table's name and signature of
# the external), entry_runs_behaves_at at every table from table_allows at
# the externals that the check admits and the imported statement Entry.RunsAt
# at its runtime, and entry_runs_behaves_records, its instance at record_table (HelperAlloc.v,
# every field of the three contract records, lean_alloc_ctor among them) from
# the three records at external_functions_sem;
# main_runs_behaves_at and main_runs_behaves_records, the same two at every
# zero-parameter main from the imported MainRunsAt (entry_runs_behaves_at and
# entry_runs_behaves_records are their corollaries at the C0 wrapper); at
# lean_alloc_ctor, record_table_alloc_ctor_bounds and
# contract_alloc_ctor_bounds (upper bounds: outcomes only within lean.h's
# bounds); store_list_writable, answer_alloc_ctor_some, contract_runtime_step
# (a step of contract_runtime T se at one CompCert argument list, every table)
# and the lower bounds contract_alloc_ctor_includes, contract_box_uint32_includes and
# contract_ctor_set_includes (steps of contract_runtime (record_table ...) se
# at the three externals of WrapOf.wrapOf);
# contract_box_rule, contract_alloc_rule (premise P of
# contract_alloc_ctor_includes at the two fields of the Lean transition from
# AllocCtorMatch.alloc_ctor_fields_match, above) and contract_set_rule
# (where no block is volatile), BridgeWrapOf's BoxRule, AllocRule and SetRule at
# that runtime, with lean_nat_le_N and uint32_ofNat_unsigned;
# program_of_lean_not_volatile (no block of a converted program is volatile when
# its converted definitions are all globdef_not_volatile, every program); and
# wrapof_field_behaves, main_runs_behaves_records at WrapOf.wrapOf's field entry
# (BridgeWrapOf.wrapOfInput with wrapOfFieldMain x as main, every x, every
# external admitted) under the three record premises and the bound statement
# FieldRunsOfRules only (bind_statement.py above), not an imported proof: Lean's
# kernel proves it as fieldRunsOfRules (axioms checked above), and the three rules
# it assumes (BoxRule, AllocRule, SetRule: RulesOn at wrapOf's externals) are a
# requirement on the runtime, not its implementation.
# contract_assign_includes (a step of contract_runtime T se at every Lean
# assignment whose CompCert assignment T grants, every table; contract_ctor_set_includes is
# its instance), runtime_table_allows (record_table with the nine store setters of lean.h,
# lean_setters; see below) and
# contract_setter_includes (a step of contract_runtime (runtime_table ...) se at every Lean
# assignment of every setter of lean_setters on a non-volatile block).
# lean_setters is HelperSetters.v's (above), and contract_setter_includes takes
# a value of the parameter type (val_casted), the domain of the proved bodies.
# setter_table_meets (every function that runs through a setter's body, setter_runs, has
# every outcome of setter_table at the setter's name and signature under function_entry2,
# the Access.assign_value form, by Access.assign_value_sound), setters_ok_table (the same at
# every program after SimplLocals that passes setters_ok) and the generated
# CheckSetterTable.v's setters_export_table (at ccomp-cert's export of the nine, no premise).
# runtime_table_allows says every outcome of runtime_table is a setter's Clight assignment
# or, at a name that is no setter's, an outcome of sem, from the three records and no setter
# name in inits (setter_not_runtime, helper_record_table_setter, contract_answer_setter,
# record_table_setter; setter_not_init: true at every list of initializer names), every
# semantics; SetterMain.v (below) runs the setters as bodies.  Every Theorem, Lemma and Corollary of the file,
# and setters_export_table, is checked in fail mode against compose/trusted-assumptions.txt.
# no_volatile_sound, no block is volatile at every Clight
# program whose definitions are all globdef_not_volatile (every program);
# program_of_lean_not_volatile is its corollary at a converted program.
cp ../../audit/bridge/compose/ContractEntry.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes ContractEntry.v > log/ContractEntry.log 2>&1 ||
  { echo "rocq ContractEntry: FAILED (log: $work/log/ContractEntry.log)"; tail -20 log/ContractEntry.log; exit 1; }
echo "rocq ContractEntry: ok, $(tail -1 log/ContractEntry.log)"
cat > CheckSetterTable.v <<'EOF'
(* Generated by compose/run.sh (the ContractEntry block): do not edit. *)
From compcert Require Import Coqlib Errors Clight.
From compcert Require SimplLocals.
Require Import Bridge.HelperSetters Bridge.ExportSetters Bridge.CheckSetters Bridge.ContractEntry.
Require HelperExports.HelperExports.

(** THE NINE BODIES OF THE EXPORT HAVE THE OUTCOMES OF [setter_table]: at
    ccomp-cert's export of Setters.c after SimplLocals ([tp]) and every symbol environment
    [se], each of the nine setters of [lean_setters] is, at its symbol, a function whose body
    has every outcome of [ContractEntry.setter_table] at the setter's name and signature, under
    [function_entry2].  [ContractEntry.setters_ok_table] at [CheckSetters.setters_export_ok]; no
    premise is left; one program, whose bodies are lean.h's. *)
Theorem setters_export_table: forall tp se, SimplLocals.transf_program prog = OK tp ->
  Forall2 (fun s e => let '(id, _, _) := e in exists f', at_sym (Clight.globalenv tp) id f' /\
      Bridge.Internalize.body_meets Clight.function_entry2 (setter_table (set_name s) (set_sig s) se) f'
        (Clight.globalenv tp))
    lean_setters (map entry_ids exported).
Proof.
  intros tp se T.
  exact (setters_ok_table prog tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ se setters_export_ok T
    (HelperExports.HelperExports.debug_ok_simpl _)).
Qed.
EOF
ce_includes=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes CheckSetterTable.v > log/CheckSetterTable.log 2>&1 ||
  { echo "rocq CheckSetterTable: FAILED (log: $work/log/CheckSetterTable.log)"; tail -20 log/CheckSetterTable.log; exit 1; }
ce_names="$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/ContractEntry:\2/p' ../../audit/bridge/compose/ContractEntry.v) CheckSetterTable:setters_export_table"
[ "$(echo $ce_names | wc -w)" -eq 32 ] || { echo "contract entry: expected 32 theorems in ContractEntry.v and CheckSetterTable.v, found: $ce_names"; exit 1; }
ce_counts=""
for fn in $ce_names; do
  file=${fn%%:*}; name=${fn#*:}
  pa_check fail "$file" "$name" "${file}_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for fn in $ce_names; do
  file=${fn%%:*}; name=${fn#*:}
  ce_counts="$ce_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-${file}_$name.txt" | tail -1)"
done
includes=$ce_includes
echo "contract entry: ok, $(echo $ce_names | wc -w) theorems of ContractEntry.v and CheckSetterTable.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$ce_counts)"
# compose/ProofIrr.v proves the statement of CompCert's
# Axioms.proof_irr (lib/Axioms.v:49, an Axiom that frontend/compiler-statement.txt lists) from
# Classical_Prop.classic. Its Print Assumptions, in fail mode, must be classic alone (one
# assumption).
cp ../../audit/bridge/compose/ProofIrr.v .
# shellcheck disable=SC2086
rocq compile -test-mode -w -register-all $includes ProofIrr.v > log/ProofIrr.log 2>&1 ||
  { echo "rocq ProofIrr: FAILED (log: $work/log/ProofIrr.log)"; tail -20 log/ProofIrr.log; exit 1; }
pa_check fail ProofIrr proof_irr_of_classic ProofIrr_proof_irr_of_classic 1 || exit 1
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
pi_count=$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-ProofIrr_proof_irr_of_classic.txt | tail -1)
grep -q '^Classical_Prop.classic : ' log/PA_ProofIrr_proof_irr_of_classic.log && [ "$pi_count" = 1 ] ||
  { cat log/PA_ProofIrr_proof_irr_of_classic.log; echo "proof_irr: FAILED, the assumptions are not classic alone"; exit 1; }
echo "proof_irr: ok, proof_irr_of_classic has the statement of Axioms.proof_irr and the one assumption Classical_Prop.classic"
# compose/ProofIrr.v also proves the
# statement of Stdlib's Eqdep.Eq_rect_eq.eq_rect_eq (Logic/Eqdep.v:28, an Axiom that CompCert's
# Cminorgen proof brings in; frontend/compiler-statement.txt lists it as a CompCert proof axiom)
# from Classical_Prop.classic. Its Print Assumptions, in fail mode, must be classic alone (one
# assumption).
pa_check fail ProofIrr eq_rect_eq_of_classic ProofIrr_eq_rect_eq_of_classic 1 || exit 1
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
er_count=$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-ProofIrr_eq_rect_eq_of_classic.txt | tail -1)
grep -q '^Classical_Prop.classic : ' log/PA_ProofIrr_eq_rect_eq_of_classic.log && [ "$er_count" = 1 ] ||
  { cat log/PA_ProofIrr_eq_rect_eq_of_classic.log; echo "eq_rect_eq: FAILED, the assumptions are not classic alone"; exit 1; }
echo "eq_rect_eq: ok, eq_rect_eq_of_classic has the statement of Eqdep.Eq_rect_eq.eq_rect_eq and the one assumption Classical_Prop.classic"
# The bridge fragment at lean.h's float getters, six theorems of EvalExpr.v,
# FragmentCheck.v and Layout.v in fail mode (compose/bridge-fragment.sh; it ends in $root/$work).
cd "$root" || exit 1
. audit/bridge/compose/bridge-fragment.sh
# The front end.  The Rocq files of audit/bridge/frontend/rocq/ (the
# renaming classes, their checkers, LeanSim, the T3 parts with T3's run transport (Transport.v,
# TransportCheck.v), C5.v, Main.v) and
# audit/compcert/Internalize.v, which Temps.v uses, are compiled in build/compose-frontend as
# Frontend.* against this bridge (-R ../compose Bridge), and each file's Print Assumptions is
# checked in fail mode against compose/trusted-assumptions.txt (Globals.v, InjectCall.v and
# InjectCounter.v print theirs in GlobalsAssumptions.v and InjectAssumptions.v).  Then
# compose/FrontendEntry.v (the front-end theorem entry_export_behaves for
# every tier-1 imported entry (an entry whose run calls no external and no builtin)
# and every three Clight programs; its corollary entry_compiled at every
# assembly tp with transf_clight_program E = OK tp, by CompCert's own proofs, which c5.sh applies
# once per row of the entry table in the last block; entry_export_behaves and
# entry_compiled_adm at a table A of admitted externals, entry_compiled their corollary at the
# empty table; every theorem also at the bridge check entry_check_adm_b A and a family
# rt of Lean runtimes that meets A, entry_compiled at the empty table and no_runtime;
# the four steps at every C0 main, main_check_terminates, main_export_terminates,
# main_export_behaves and main_compiled_adm, the entry theorems their instances;
# entry_compiled_at, entry_compiled_adm at no_runtime at every table A, the theorem of c5.sh's
# table rows, entry_compiled its corollary at the empty table; the
# either-main check main_any_b at its head, main_any_b_terminates and main_sound_at_false, the
# chain's main check main_any_b at a second check fb with main_sound_at a premise of the main_*
# theorems, the entry theorems at fb false; ONE table of rows T,
# table_ok T and the checks entry_table_b T as one boolean, entry_table_compiled (entry_compiled_at at
# A := map fst T, rows := T), table_ok_nil and entry_table_b_nil) is compiled here, and every
# Theorem, Lemma and Corollary of it (17) is checked in fail mode with the import flags Located
# as above, entry_compiled, entry_compiled_at, entry_compiled_adm and main_compiled_adm against compose/trusted-assumptions.txt and audit/bridge/frontend/compiler-statement.txt together
# (log/trusted-compiled.txt, written before compiled_checks: the CompCert Parameters
# transf_clight_program reads, its proofs' axioms).
fe_dir=../compose-frontend
rm -rf "$fe_dir"
mkdir -p "$fe_dir/log"
fe_includes=$(echo "$includes" | sed 's| -R \. Bridge | -R ../compose Bridge -R . Frontend |')
fe_files="FrontendCompare Internalize Temps TempsAssumptions Skip Tags Locals Globals GlobalsAssumptions Cenv Kinds Public
  LeanSim InjectCall InjectCounter InjectAssumptions C5 Inject Transport TransportCheck Main"
fe_checked=""
for f in $fe_files; do
  if [ "$f" = Internalize ]; then cp ../../audit/compcert/Internalize.v "$fe_dir/"; else cp "../../audit/bridge/frontend/rocq/$f.v" "$fe_dir/"; fi
  # shellcheck disable=SC2086
  (cd "$fe_dir" && $time_cmd rocq compile -test-mode -w -register-all $fe_includes "$f.v") > "$fe_dir/log/$f.log" 2>&1 ||
    { echo "rocq Frontend.$f: FAILED (log: build/compose-frontend/log/$f.log)"; tail -20 "$fe_dir/log/$f.log"; exit 1; }
  grep -q '^Print Assumptions' "$fe_dir/$f.v" || continue
  if ! python3 ../../audit/bridge/scripts/check_assumptions.py ../../audit/bridge/compose/trusted-assumptions.txt \
      "$fe_dir/log/$f.log" fail > "$fe_dir/log/assumptions-$f.txt"; then
    cat "$fe_dir/log/assumptions-$f.txt"; echo "assumption check: FAILED at Frontend.$f"; exit 1
  fi
  fe_checked="$fe_checked $f"
done
# Print Assumptions of three front-end theorems that no other log of the compose covers:
# step_match (under run_transport's chain and row K52), ext_sim_rows (row T1), MainCheck.args_b_sound (row P3);
# each in fail mode against compose/trusted-assumptions.txt, its log and summary in build/compose-frontend/log.
for fn in Transport:step_match Transport:ext_sim_rows TransportCheck:MainCheck.args_b_sound; do
  file=${fn%%:*}; name=${fn#*:}; pa="PA_${file}_${name##*.}"
  printf 'Require Frontend.%s.\nCheck Frontend.%s.%s.\nPrint Assumptions Frontend.%s.%s.\n' \
    "$file" "$file" "$name" "$file" "$name" > "$fe_dir/$pa.v"
  # shellcheck disable=SC2086
  (cd "$fe_dir" && rocq compile -test-mode -w -register-all $fe_includes "$pa.v") > "$fe_dir/log/$pa.log" 2>&1 ||
    { echo "rocq $pa: FAILED"; cat "$fe_dir/log/$pa.log"; exit 1; }
  if ! python3 ../../audit/bridge/scripts/check_assumptions.py ../../audit/bridge/compose/trusted-assumptions.txt \
      "$fe_dir/log/$pa.log" fail > "$fe_dir/log/assumptions-$pa.txt"; then
    cat "$fe_dir/log/assumptions-$pa.txt"; echo "assumption check: FAILED at Frontend.$file.$name"; exit 1
  fi
  fe_checked="$fe_checked $pa"
done
fe_includes_here="$includes -R $fe_dir Frontend"
cp ../../audit/bridge/compose/FrontendEntry.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here FrontendEntry.v > log/FrontendEntry.log 2>&1 ||
  { echo "rocq FrontendEntry: FAILED (log: $work/log/FrontendEntry.log)"; tail -20 log/FrontendEntry.log; exit 1; }
fe_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/FrontendEntry:\2/p' ../../audit/bridge/compose/FrontendEntry.v)
[ "$(echo $fe_names | wc -w)" -eq 17 ] || { echo "front end: expected 17 theorems in FrontendEntry.v, found: $fe_names"; exit 1; }
fe_counts=""
for fn in $fe_names; do
  file=${fn%%:*}; name=${fn#*:}; pa="PA_${file}_$name"
  fe_list=../../audit/bridge/compose/trusted-assumptions.txt
  case $name in entry_compiled|entry_compiled_at|entry_compiled_adm|main_compiled_adm|entry_table_compiled) fe_list=log/trusted-compiled.txt ;; esac
  printf 'Require Bridge.%s.\nCheck Bridge.%s.%s.\nPrint Assumptions Bridge.%s.%s.\n' "$file" "$file" "$name" "$file" "$name" > "$pa.v"
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $fe_includes_here "$pa.v" > "log/$pa.log" 2>&1 ||
    { echo "rocq $pa: FAILED"; cat "log/$pa.log"; exit 1; }
  python3 ../../audit/bridge/scripts/check_assumptions.py --locate-queries "$fe_list" \
    "log/$pa.log" "$file" > "LOC_${file}_$name.v"
  : > "log/LOC_${file}_$name.log"
  if grep -q '^Locate ' "LOC_${file}_$name.v"; then
    # shellcheck disable=SC2086
    rocq compile -test-mode -w -register-all $fe_includes_here "LOC_${file}_$name.v" > "log/LOC_${file}_$name.log" 2>&1 ||
      { echo "rocq LOC_${file}_$name: FAILED"; cat "log/LOC_${file}_$name.log"; exit 1; }
  fi
  if ! python3 ../../audit/bridge/scripts/check_assumptions.py "$fe_list" \
      "log/$pa.log" fail "log/LOC_${file}_$name.log" > "log/assumptions-${file}_$name.txt"; then
    cat "log/assumptions-${file}_$name.txt"; echo "assumption check: FAILED at $file.$name"; exit 1
  fi
  fe_counts="$fe_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-${file}_$name.txt" | tail -1)"
done
echo "front end: ok, $(echo $fe_files | wc -w) Frontend files compiled, $(echo $fe_checked | wc -w) Print Assumptions ($(echo $fe_checked)) and $(echo $fe_names | wc -w) theorems of FrontendEntry.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (entry_compiled, entry_compiled_at, entry_compiled_adm, main_compiled_adm: and frontend/compiler-statement.txt) (assumptions:$fe_counts)"

# The setter injection, setter run and setter start blocks
# (compose/SetterInject.v, SetterRun.v and SetterStart.v; compose/setter-steps.sh,
# it ends in $root/$work).
cd "$root" || exit 1
. audit/bridge/compose/setter-steps.sh

# certify --bridge (audit/bridge/certify/README.md), last, in fail
# mode: the default instances end to end and the bridge regressions.  certify/run.sh all
# certifies its default requests with --bridge (among them tone, Examples.classify, answer,
# addOne and identity, six UriEscape constants, FilePath.extSeparator and TimeZone.convertUt and
# convertWall; the list at the top of certify/run.sh), generates their instances of the joined theorem and compiles them in build/bridge/certify/compose (its own copy
# of this script, which stops before this block), and checks the Print Assumptions of each
# end_to_end with check_assumptions.py in fail mode; certify/tests/run.sh runs the regressions
# (stale, environment, forged, rejected, axiom, unit).  Either failing fails the gate.
cd "$root"
mkdir -p build/bridge
certify_start=$(date +%s)
# CERTIFY_JOBS from the environment (default 1): the certify calls of up to that many modules at
# once (certify/run.sh; the same lines, exit status and files as one at a time).
certify_jobs=${CERTIFY_JOBS:-1}
CERTIFY_JOBS=$certify_jobs sh audit/bridge/certify/run.sh all > build/bridge/certify-gate.log 2>&1 ||
  { tail -40 build/bridge/certify-gate.log; echo "certify --bridge (certify/run.sh all): FAILED (log: build/bridge/certify-gate.log)"; exit 1; }
grep -q '^certify bridge: ok' build/bridge/certify-gate.log ||
  { tail -40 build/bridge/certify-gate.log; echo "certify --bridge (certify/run.sh all): no ok line (log: build/bridge/certify-gate.log)"; exit 1; }
grep '^certify bridge: ok\|^assumption check (fail)' build/bridge/certify-gate.log
sh audit/bridge/certify/tests/run.sh > build/bridge/certify-tests.log 2>&1 ||
  { cat build/bridge/certify-tests.log; echo "certify --bridge regressions: FAILED (log: build/bridge/certify-tests.log)"; exit 1; }
grep '^PASS ' build/bridge/certify-tests.log || true
# params/AccIter.v: the computing copies of CompCert's
# iterations and their equations with CompCert's own, compiled against $tree in
# build/bridge/certify/params-gate, each lemma's Print Assumptions in fail mode against
# compose/trusted-assumptions.txt (params/check-acciter.sh).
sh audit/bridge/certify/params/check-acciter.sh "$tree" "$root/build/bridge/certify/params-gate" > build/bridge/certify-acciter.log 2>&1 ||
  { tail -40 build/bridge/certify-acciter.log; echo "certify params/AccIter.v: FAILED (log: build/bridge/certify-acciter.log)"; exit 1; }
tail -1 build/bridge/certify-acciter.log
echo "certify --bridge: ok, run.sh all, the regressions and params/AccIter.v in fail mode, in $(( $(date +%s) - certify_start )) s (CERTIFY_JOBS=$certify_jobs)"

# After the gate above, audit/compcert/HelperCtor.v: the
# body of lean_alloc_ctor has an outcome at every argument ctor_spec accepts and every memory
# (alloc_ctor_exists), and its outcomes there are exactly those of the field
# contract_alloc_ctor, final memory included (alloc_ctor_field_iff, from HelperAlloc.v's
# alloc_ctor_out_exact and the field's determinism), so the body meets the field
# (alloc_ctor_field_meets); lean_io_result_mk_ok's body has an outcome over the field
# (mk_ok_exists); the field meets InternalizeOn.ext_meets_on at the arguments
# ctor_spec accepts (alloc_ctor_ext_meets_on).  It needs HelperBodies.v,
# HelperAlloc.v and InternalizeOn.v, compiled above.  Every Theorem, Lemma and Corollary of it is checked in fail mode against
# compose/trusted-assumptions.txt.  Then helper_exports.sh --ctor proves, for each
# of the eight exports, that the lean_alloc_ctor of the export after SimplLocals meets that
# field given the three true externals of its body with mi_malloc only at the sizes
# mi_malloc_size_ok accepts (Ctor<X>.alloc_ctor_export_on at K48, from HelperCtor.v's
# alloc_ctor_chain_on), given the unrestricted three (Ctor<X>.alloc_ctor_export_ext at
# K38, its corollary) and given the helper record (Ctor<X>.alloc_ctor_export, a
# corollary of that), and checks each in fail mode; it needs the .vo files of the helper export
# equality step above.  Then audit/compcert/helper_exports_trust_test.sh tests the
# trust step of helper_exports.sh: an assumption outside that list fails it, with the name.
cd "$root/$work"
cp ../../audit/compcert/HelperCtor.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes HelperCtor.v > log/HelperCtor.log 2>&1 ||
  { echo "rocq HelperCtor: FAILED (log: $work/log/HelperCtor.log)"; tail -20 log/HelperCtor.log; exit 1; }
echo "rocq HelperCtor: ok, $(tail -1 log/HelperCtor.log)"
ctor_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/HelperCtor.v)
for name in $ctor_names; do
  pa_check fail HelperCtor "$name" "HelperCtor_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "allocation outcome: ok, $(echo $ctor_names | wc -w) theorems of HelperCtor.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $ctor_names))"
COMPCERT_TREE=$tree sh ../../audit/compcert/helper_exports.sh --ctor . > log/helper-exports-ctor.txt 2>&1 ||
  { cat log/helper-exports-ctor.txt; echo "allocation at the export: FAILED"; exit 1; }
echo "allocation at the export: ok, $(tail -1 log/helper-exports-ctor.txt | sed 's/^helper_exports.sh --ctor: ok, //')"
sh ../../audit/compcert/helper_exports_trust_test.sh > log/helper-exports-trust.txt 2>&1 ||
  { cat log/helper-exports-trust.txt; echo "helper export trust test (A2): FAILED"; exit 1; }
echo "helper export trust test (A2): ok, $(tail -1 log/helper-exports-trust.txt)"
# audit/compcert/CallsAdmitted.v, a boolean check of a
# Clight program (prog_ok: every call is direct, to a global name, and the arguments of each
# call of an external with a test in the table are constants that pass the test) and its
# soundness, InternalizeOn.calls_admitted at the predicate of the table, for every Clight
# program, every table and both of Clight's function entries (prog_ok_calls_admitted,
# prog_ok_calls_admitted1/2); the instance at lean_alloc_ctor with ctor_spec's bounds, the
# predicate of HelperCtor.alloc_ctor_ext_meets_on (ctor_calls_admitted); ion_body at
# lean_alloc_ctor (ctor_internalizes_on); internalize_on at Clight's
# semantics2 at a program whose bodies at a table of helpers internalize the table's functions,
# against the same program with the table's functions there (ext_internalized_on,
# ext_internalize_on; every program and table), SimplLocals commuting with that replacement at a
# table of externals (simpl_ext_prog), the route from semantics1 of the program with the
# externals to the assembly of every compilation of the program (ext_route), and its instance at
# lean_alloc_ctor (ctor_bodies, ctor_route; every program).  The route applies CompCert's own proofs: ClightBackendSemantics.v's proof is split
# into simpl_correct (SimplLocals, every program pair) and back_correct (the passes from Cshmgen
# on, every compiled program), and lean_transf_clight_program_correct is their composition;
# back_correct is the instance of back_program_correct (back_program_match,
# then match_back_correct: the passes from Cshmgen on at every Clight program, no SimplLocals
# preimage) at back_of_clight; those seven, ext_route and ctor_route are checked in fail mode
# against log/trusted-compiled.txt
# (compose/trusted-assumptions.txt and frontend/compiler-statement.txt together).  It needs
# InternalizeOn.v, LeanRuntimeContracts.v, HelperCtor.v and ClightBackendSemantics.v.  Every
# other Theorem, Lemma and Corollary of CallsAdmitted.v is checked in fail mode against
# compose/trusted-assumptions.txt.  Then helper_exports.sh --adm
# proves, for each of the eight exports after SimplLocals, the check (export_check, by
# evaluation), internalize_on there (export_internalize_on) and the route from the export
# with the external lean_alloc_ctor to the assembly of every compilation of the export
# (export_route): one program each, in fail mode against the same lists (export_route against
# both).
cd "$root/$work"
[ -s log/trusted-compiled.txt ] ||
  { echo "admitted calls: no log/trusted-compiled.txt (written before compiled_checks)"; exit 1; }
cbs_names="simpl_correct back_of_clight back_program_match match_back_correct back_program_correct back_correct lean_transf_clight_program_correct"
for name in $cbs_names; do
  pa_check fail ClightBackendSemantics "$name" "ClightBackendSemantics_$name" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "CompCert's proofs (the CompCert corollary): ok, $(echo $cbs_names | wc -w) theorems of ClightBackendSemantics.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt and frontend/compiler-statement.txt (assumptions:$(for name in $cbs_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-ClightBackendSemantics_$name.txt" | tail -1)"; done))"
cp ../../audit/compcert/CallsAdmitted.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes CallsAdmitted.v > log/CallsAdmitted.log 2>&1 ||
  { echo "rocq CallsAdmitted: FAILED (log: $work/log/CallsAdmitted.log)"; tail -20 log/CallsAdmitted.log; exit 1; }
echo "rocq CallsAdmitted: ok, $(tail -1 log/CallsAdmitted.log)"
adm_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/CallsAdmitted.v)
adm_compiled="ext_route ctor_route"
for name in $adm_compiled; do
  echo " $adm_names " | tr '\n' ' ' | grep -q " $name " ||
    { echo "admitted calls: no theorem $name in CallsAdmitted.v (found: $(echo $adm_names))"; exit 1; }
done
for name in $adm_names; do
  case " $adm_compiled " in
    *" $name "*) pa_check fail CallsAdmitted "$name" "CallsAdmitted_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail CallsAdmitted "$name" "CallsAdmitted_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "admitted calls: ok, $(echo $adm_names | wc -w) theorems of CallsAdmitted.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $adm_names); $(echo $adm_compiled): and frontend/compiler-statement.txt; assumptions:$(for name in $adm_compiled; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-CallsAdmitted_$name.txt" | tail -1)"; done))"
COMPCERT_TREE=$tree sh ../../audit/compcert/helper_exports.sh --adm . > log/helper-exports-adm.txt 2>&1 ||
  { echo "admitted calls at the exports: FAILED (log: $work/log/helper-exports-adm.txt)"; tail -20 log/helper-exports-adm.txt; exit 1; }
echo "admitted calls at the exports: ok, $(tail -1 log/helper-exports-adm.txt | sed 's/^helper_exports.sh --adm: ok, //')"
# audit/compcert/SemK.v.  sem_K KT fe p is
# Clight's semantics of p with entry fe, except that a call of an external with a contract K in the
# table KT returns by K (no external_call there).  internalize_K: the forward simulation from
# sem_K KT fe p to Clight at a program p' that replaces those externals by bodies that meet their
# contracts (every program pair, table and entry with fe_cenv; no calls_admitted, ext_meets_on,
# extcall_properties or runtime record).  route_K: internalize_K at function_entry2 with CompCert's
# own proofs of the passes from Cshmgen on (ClightBackendSemantics.back_correct), to the assembly of
# every compilation of a program p that SimplLocals translates to p'.  It needs Internalize.v and
# InternalizeOn.v and ClightBackendSemantics.v.  Every Theorem, Lemma and Corollary of SemK.v
# is checked in fail mode against compose/trusted-assumptions.txt, route_K against
# log/trusted-compiled.txt.  SemK.v's table lemmas
# (ext_internalized_K, table_internalized_K: a program with the bodies of a table of named
# contracts replaced by externals is internalized into it; every program and table; SemK.v now
# needs CallsAdmitted.v, above) and audit/compcert/SemKWrapOf.v, their instance at ccomp's export
# of WrapOfWrap.c after SimplLocals with the five helpers that its main calls
# (wrapof_internalized_K, a nonempty table; one program; build/helper-exports is on the load
# path for ExportWrapOfWrap, CheckWrapOfWrap and helper_exports.sh --ctor's CtorWrapOfWrap) and
# route_K there (wrapof_route_K, checked against log/trusted-compiled.txt); every Theorem, Lemma
# and Corollary of SemKWrapOf.v in fail mode.  wrapof_simpl_K,
# SemKSimpl.simpl_K at that table (wrapof_inject: its five contracts inject; one program's table),
# checked against log/trusted-compiled.txt.
# route_back, internalize_K at function_entry2 composed with any
# simulation of p' by the assembly (forward_simulation (Clight.semantics2 p') (Asm.semantics tp),
# from any compiler; no compilation equation; every program pair, table and assembly program),
# checked against compose/trusted-assumptions.txt; route_K is its corollary at
# ClightBackendSemantics.back_correct.
cd "$root/$work"
cp ../../audit/compcert/SemK.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemK.v > log/SemK.log 2>&1 ||
  { echo "rocq SemK: FAILED (log: $work/log/SemK.log)"; tail -20 log/SemK.log; exit 1; }
sk_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/SemK.v)
for name in internalize_K route_back route_K; do
  case " $(echo $sk_names) " in *" $name "*) ;; *) echo "contracts in the step: no theorem $name in SemK.v (found: $(echo $sk_names))"; exit 1 ;; esac
done
for name in $sk_names; do
  case $name in
    route_K) pa_check fail SemK "$name" "SemK_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail SemK "$name" "SemK_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "contracts in the step: ok, $(echo $sk_names | wc -w) theorems of SemK.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $sk_names); route_K: and frontend/compiler-statement.txt; assumptions:$(for name in internalize_K route_back route_K; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemK_$name.txt" | tail -1)"; done))"
# This block runs after the SemK block: SetterK.v requires SemK.v.
# compose/SetterK.v, the run of SemK.stepK KT at cq (Clight, a call
# of an external with a contract in KT returning by the contract) is a real run of cq', the
# program with the setters selected by P internal.  setter_kv P tge cb: each selected setter's
# contract is a run of the body cb s (P selects the setters a run calls, along an
# invariant Inv of the run, INV_call); SemK.internalized_K at it says cq' has
# bodies that run as cb s does, and
# kv_runs (Frontend.TransportCheck.Plug.starN_plug) makes them run as the setters
# (HelperSetters1.setter_runs1).  stepK_lean_step: a stepK KT step is a plus of
# SetterRun.lean_step at SemK.k_match of the setter table (SemK.k_sim for Clight steps, no copy
# of a step lemma), for every KT with a contract at each setter whose outcomes there are the
# setter's assignment and elsewhere external calls; stepK_run_terminates: from an initial state
# to a final state with word r, through SetterStart.lean_run_terminates_inject.  Every program
# pair, selection, invariant, body family and such table; the instance (SemKLean.kt_lean of
# ContractEntry.runtime_table, SemKFront.run_inv, cq' with the setters internal) is the SetterMain block (after the SemKLean block).  stepK_run_terminates takes
# the premises es_inject external_functions_sem and es_inject inline_assembly_sem
# (through SetterStart.lean_run_terminates_inject and SetterInject.ext_sim_self, in place of
# Events.external_functions_properties); all seven are checked in fail mode against
# compose/trusted-assumptions.txt.
cp ../../audit/bridge/compose/SetterK.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $fe_includes_here SetterK.v > log/SetterK.log 2>&1 ||
  { echo "rocq SetterK: FAILED (log: $work/log/SetterK.log)"; tail -20 log/SetterK.log; exit 1; }
echo "rocq SetterK: ok, $(tail -1 log/SetterK.log)"
stk_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SetterK.v)
[ "$(echo $stk_names | wc -w)" -eq 7 ] ||
  { echo "setter stepK: expected 7 theorems, found: $stk_names"; exit 1; }
stk_includes0=$includes
includes=$fe_includes_here
stk_counts=""
for name in $stk_names; do
  stk_list=../../audit/bridge/compose/trusted-assumptions.txt
  pa_check fail SetterK "$name" "SetterK_$name" 1 "$stk_list" || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $stk_names; do
  stk_counts="$stk_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SetterK_$name.txt" | tail -1)"
done
includes=$stk_includes0
echo "setter stepK (selection): ok, stepK_lean_step and stepK_run_terminates (a run of SemK.stepK KT at cq to a final state is a step1 run of cq' to a final state with the same word, every program pair, selection of the setters the run calls, body family and table with the selected setters' assignments); $(echo $stk_names | wc -w) theorems of SetterK.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$stk_counts)"
# audit/compcert/SemKSimpl.v, SimplLocals in
# the table's contracts.  simpl_K_inject proves simpl_K KT (every SimplLocals output tp of every
# Clight program p simulates it, from sem_K KT function_entry1 p to sem_K KT function_entry2 tp) at
# every table KT whose contracts inject (k_inject: the clause ec_mem_inject of CompCert's
# extcall_properties), with CompCert's SimplLocalsproof lemmas (Required, not copied) between p and
# tp with the table's externals frozen.  Before SemKWrapOf.v, which proves it at its table.  Every Theorem,
# Lemma and Corollary is checked in fail mode against log/trusted-compiled.txt (CompCert's proof
# prints Events.external_functions_properties and inline_assembly_properties).
cp ../../audit/compcert/SemKSimpl.v .
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKSimpl.v > log/SemKSimpl.log 2>&1 ||
  { echo "rocq SemKSimpl: FAILED (log: $work/log/SemKSimpl.log)"; tail -20 log/SemKSimpl.log; exit 1; }
sks_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/SemKSimpl.v)
case " $(echo $sks_names) " in *" simpl_K_inject "*) ;; *) echo "SimplLocals in the contracts: no theorem simpl_K_inject in SemKSimpl.v (found: $(echo $sks_names))"; exit 1 ;; esac
for name in $sks_names; do
  pa_check fail SemKSimpl "$name" "SemKSimpl_$name" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "SimplLocals in the contracts: ok, $(echo $sks_names | wc -w) theorems of SemKSimpl.v in fail mode with 0 assumptions not in log/trusted-compiled.txt (simpl_K_inject: $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' log/assumptions-SemKSimpl_simpl_K_inject.txt | tail -1) assumptions)"
# SemKWrapOf.v (the SemK block's comment above), after SemKSimpl.v, which it requires.
cp ../../audit/compcert/SemKWrapOf.v .
skw_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKWrapOf.v > log/SemKWrapOf.log 2>&1 ||
  { echo "rocq SemKWrapOf: FAILED (log: $work/log/SemKWrapOf.log)"; tail -20 log/SemKWrapOf.log; exit 1; }
skw_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/compcert/SemKWrapOf.v)
for name in wrapof_internalized_on wrapof_internalized_ext wrapof_internalized_K wrapof_route_K wrapof_simpl_K kt_of_forall kt_of_inject kt_of_app_some wrapof_inject wrapof_hb_inject; do
  case " $(echo $skw_names) " in *" $name "*) ;; *) echo "contracts in the step at a real program: no theorem $name in SemKWrapOf.v (found: $(echo $skw_names))"; exit 1 ;; esac
done
for name in $skw_names; do
  case $name in
    wrapof_route_K|wrapof_simpl_K) pa_check fail SemKWrapOf "$name" "SemKWrapOf_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail SemKWrapOf "$name" "SemKWrapOf_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$skw_includes0
echo "contracts in the step at a real program: ok, $(echo $skw_names | wc -w) theorems of SemKWrapOf.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $skw_names); wrapof_route_K wrapof_simpl_K: and frontend/compiler-statement.txt; assumptions:$(for name in $skw_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKWrapOf_$name.txt" | tail -1)"; done))"
cd "$root" || exit 1
. audit/bridge/compose/semk-callchain.sh
# audit/bridge/compose/WrapOfComparison.v, the front-end comparison
# premise in CompCert's form.  comparison_public
# (every cq, t and E): CompCert's forward_simulation from Clight.semantics1 cq to Clight.semantics1
# (ext_prog t E) makes the two programs agree on Genv.public_symbol (fsim_public_preserved).
# wrapof_export_comparison_false: at ccomp's export of WrapOfWrap.c (helper_exports.sh's
# ExportWrapOfWrap, so build/helper-exports is on the load path) and the translation of wrapOf's
# field entry at the word 7, that simulation is false: the export's main is public and names no
# definition of the translation (computed).  (WrapOfInternalize.v's routes compose the record with CompCert's
# forward_simulation by LeanSim.lean_compose_fsim, frontend/rocq/LeanSim.v.)  The
# file also puts the export's five externals into the front-end transport
# (frontend/rocq/Transport.v, compiled in $fe_dir above, so it is on the load path as Frontend):
# wrapof_rows_ok, every row of the table wrapof_rows passes Transport.row_ok from its contract
# kind (empty_inj, answer_readonly_inj, selected_inj, core_inj); wrapof_ext_sim, Transport.ext_sim
# at each of the five; wrapof_silent, every row is silent; wrapof_adm, the external-coverage
# check (the export passes TransportCheck.adm_ext_b at the table, computed); rename_rows and
# wrapof_rename, Globals.ext_rename_at at a table of rows and at the five.
# mi_malloc's premise is the allocator contract mi_malloc_selects (one outcome per
# call, the header word chosen by the size), and wrapof_premises_satisfiable is the non-vacuity
# check: the helper model LeanRuntimeHelpers.helper_model nil has CompCert's extcall_properties
# at every name and signature and meets every premise of wrapof_rows_ok and wrapof_rename about
# the semantics (the helper record, mi_malloc_selects, the four upper bounds up_ok).  Every
# theorem and lemma of the file is checked in fail mode against compose/trusted-assumptions.txt.
cd "$root/$work"
cp ../../audit/bridge/compose/WrapOfComparison.v .
wc_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes WrapOfComparison.v > log/WrapOfComparison.log 2>&1 ||
  { echo "rocq WrapOfComparison: FAILED (log: $work/log/WrapOfComparison.log)"; tail -20 log/WrapOfComparison.log; exit 1; }
echo "rocq WrapOfComparison: ok, $(tail -1 log/WrapOfComparison.log)"
wc_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/WrapOfComparison.v)
for name in comparison_public wrapof_export_comparison_false wrapof_rows_ok wrapof_ext_sim wrapof_silent wrapof_adm \
    rename_rows wrapof_rename selected_inj wrapof_premises_satisfiable; do
  echo " $wc_names " | tr '\n' ' ' | grep -q " $name " ||
    { echo "front-end comparison: no theorem $name in WrapOfComparison.v (found: $(echo $wc_names))"; exit 1; }
done
for name in $wc_names; do
  pa_check fail WrapOfComparison "$name" "WrapOfComparison_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$wc_includes0
echo "front-end comparison: ok, $(echo $wc_names | wc -w) theorems of WrapOfComparison.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $wc_names); assumptions:$(for name in comparison_public wrapof_export_comparison_false wrapof_rows_ok wrapof_ext_sim wrapof_adm wrapof_rename wrapof_premises_satisfiable; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-WrapOfComparison_$name.txt" | tail -1)"; done))"
# audit/bridge/compose/WrapOfInternalize.v,
# ContractEntry.wrapof_field_behaves at WrapOf.wrapOf's field entry (one program, every word)
# compiled as a program with the real body of lean_alloc_ctor, along CallsAdmitted.ctor_route
# (wrapof_field_route; the front-end comparison with the helpers' bodies replaced by externals
# and the facts at the program after SimplLocals are premises there) and its instance at
# ccomp's export of WrapOfWrap.c at the word 7 (wrapof_export_route; those facts are
# helper_exports.sh's CtorWrapOfWrap.alloc_ctor_export and AdmWrapOfWrap.export_check, so
# build/helper-exports is on the load path here).  It needs ContractEntry.v, CallsAdmitted.v
# and helper_exports.sh --adm (above).  Both are stated at the compilation
# of the program (Compiler.transf_clight_program E = OK tp) and apply CompCert's proofs along
# ctor_route, with the determinacy Asm.semantics_determinate; their two theorems are checked in
# fail mode against log/trusted-compiled.txt (compose/trusted-assumptions.txt and
# frontend/compiler-statement.txt together).  The front-end comparison premise is the
# project's record BackendCertificateSemantics.lean_forward_simulation, composed with ctor_route
# by LeanSim.lean_compose_fsim (frontend/rocq/LeanSim.v, compiled in $fe_dir above).
cd "$root/$work"
cp ../../audit/bridge/compose/WrapOfInternalize.v .
wi_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes WrapOfInternalize.v > log/WrapOfInternalize.log 2>&1 ||
  { echo "rocq WrapOfInternalize: FAILED (log: $work/log/WrapOfInternalize.log)"; tail -20 log/WrapOfInternalize.log; exit 1; }
echo "rocq WrapOfInternalize: ok, $(tail -1 log/WrapOfInternalize.log)"
wi_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/WrapOfInternalize.v)
[ "$(echo $wi_names)" = "wrapof_field_route wrapof_export_route" ] ||
  { echo "wrapOf internalization: expected the theorems wrapof_field_route wrapof_export_route in WrapOfInternalize.v, found: $(echo $wi_names)"; exit 1; }
for name in $wi_names; do
  pa_check fail WrapOfInternalize "$name" "WrapOfInternalize_$name" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$wi_includes0
echo "wrapOf internalization: ok, $(echo $wi_names | wc -w) theorems of WrapOfInternalize.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt and frontend/compiler-statement.txt ($(echo $wi_names); assumptions:$(for name in $wi_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-WrapOfInternalize_$name.txt" | tail -1)"; done))"

# audit/bridge/compose/Satisfiable.v, a witness for
# the contract premises of the release route at one external semantics.  ES inits is
# LeanRuntimeHelpers.helper_model inits.  es_table states it as one table of rows over the
# empty semantics, and es_properties proves CompCert's extcall_properties at every name and
# signature, one lemma per row (table_ok).  At ES: es_helper_contracts (every field of
# LeanRuntimeHelperContracts at once, every io_error), es_runtime_contracts,
# es_initializer_contracts (every list of initialize_ names), es_table_allows (ContractEntry's
# table_allows at HelperAlloc.record_table, restated over the semantics) and es_helper_rows
# (Transport.row_ok at both rows of Transport.alloc_box_rows, restated, every pair of programs)
# and es_rename (Globals.ext_rename_at at their two functions, restated, every renaming).
# The *_use lemmas prove each restated premise equivalent to the original at
# external_functions_sem.  satisfiable gives every witness at once under one exists.
# The file is the one copy of the external-semantics rows, ext_sem, meets_at,
# allows_at, row_at, rename_at and table_ok_at (FrontendEntry.table_ok over a semantics,
# with table_ok_at_use) and their _use lemmas; FrontendTable.v and
# FrontendApproved.v use it, and frontend/c5.sh compiles it in its own world (C5_APPROVED=1).  The
# file Requires LeanRuntimeContracts, LeanRuntimeHelpers, HelperBodies, HelperAlloc, Internalize,
# ContractEntry and FrontendEntry (all compiled above) and the front end's Internalize, Globals and
# Transport ($fe_dir above).  Every theorem and lemma of the file is checked in fail mode against
# compose/trusted-assumptions.txt.
cd "$root/$work"
cp ../../audit/bridge/compose/Satisfiable.v .
sat_includes0=$includes
includes="$includes -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes Satisfiable.v > log/Satisfiable.log 2>&1 ||
  { echo "rocq Satisfiable: FAILED (log: $work/log/Satisfiable.log)"; tail -20 log/Satisfiable.log; exit 1; }
echo "rocq Satisfiable: ok, $(tail -1 log/Satisfiable.log)"
sat_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/Satisfiable.v)
for name in es_table es_properties es_helper_contracts es_runtime_contracts es_initializer_contracts \
    ext_sem_use meets_at_use allows_at_use row_at_use table_allows_at_use rename_at_use table_ok_at_use \
    es_table_allows es_helper_rows es_rename satisfiable; do
  echo " $sat_names " | tr '\n' ' ' | grep -q " $name " ||
    { echo "satisfiable premises: no theorem $name in Satisfiable.v (found: $(echo $sat_names))"; exit 1; }
done
for name in $sat_names; do
  pa_check fail Satisfiable "$name" "Satisfiable_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$sat_includes0
echo "satisfiable premises: ok, $(echo $sat_names | wc -w) theorems of Satisfiable.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $sat_names); assumptions:$(for name in es_properties es_helper_contracts es_runtime_contracts es_initializer_contracts es_table_allows es_helper_rows es_rename satisfiable; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-Satisfiable_$name.txt" | tail -1)"; done))"
# The approved-externals block (compose/frontend-approved.sh: CtorStore.v and FrontendApproved.v)
# runs here, after the Satisfiable block: FrontendApproved.v loads Bridge.Satisfiable,
# the one copy of the external-semantics rows (ext_sem, row_at, rename_at, table_ok_at and their
# _use lemmas).  It runs at $root and returns there.
cd "$root"
. audit/bridge/compose/frontend-approved.sh
cd "$root/$work"
# audit/bridge/compose/SatisfiableK.v, the premise
# SemK.internalized_K (PREMISES.md row K8) at ccomp's export of WrapOfWrap.c with no premise:
# pure_internalized_K at the table SemK.kt_of pure_h of the four helpers of main whose bodies
# call no external function (lean_box_uint32, lean_ctor_set, lean_ctor_get, lean_unbox; the
# cases of SemKWrapOf.wrapof_internalized_K without lean_alloc_ctor), pure_table (the four
# replaced definitions), pure_inject and pure_simpl_K (step (b) at that table), and
# semk_premises_satisfiable (rows K5, K7, K8 and K22 at once, at one instance).  The file
# Requires SemK, SemKSimpl, SemKWrapOf and CallsAdmitted (compiled above) and helper_exports.sh's
# HelperExports.  pure_simpl_K and semk_premises_satisfiable apply SemKSimpl.simpl_K_inject
# (CompCert's SimplLocalsproof) and are checked in fail mode against log/trusted-compiled.txt,
# every other theorem and lemma against compose/trusted-assumptions.txt.
cp ../../audit/bridge/compose/SatisfiableK.v .
satk_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SatisfiableK.v > log/SatisfiableK.log 2>&1 ||
  { echo "rocq SatisfiableK: FAILED (log: $work/log/SatisfiableK.log)"; tail -20 log/SatisfiableK.log; exit 1; }
echo "rocq SatisfiableK: ok, $(tail -1 log/SatisfiableK.log)"
satk_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SatisfiableK.v)
for name in pure_table pure_internalized_K pure_inject pure_simpl_K semk_premises_satisfiable; do
  echo " $satk_names " | tr '\n' ' ' | grep -q " $name " ||
    { echo "satisfiable premises K: no theorem $name in SatisfiableK.v (found: $(echo $satk_names))"; exit 1; }
done
for name in $satk_names; do
  case $name in
    pure_simpl_K|semk_premises_satisfiable) pa_check fail SatisfiableK "$name" "SatisfiableK_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail SatisfiableK "$name" "SatisfiableK_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$satk_includes0
echo "satisfiable premises K: ok, $(echo $satk_names | wc -w) theorems of SatisfiableK.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (pure_simpl_K semk_premises_satisfiable: and frontend/compiler-statement.txt; assumptions:$(for name in $satk_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SatisfiableK_$name.txt" | tail -1)"; done))"
# compose/kinds-at.sh, KindsAt.v (Kinds.contracts over a semantics and its instance at one
# program, lean_box_uint32 at the WrapOfWrap export), after SatisfiableK; it returns at $root/$work.
. "$root/audit/bridge/compose/kinds-at.sh"
# PREMISES.md is generated from PREMISES.md.in by premises.py, with the line refs of the tree it ran in.
# A stale file is reported here and does not fail the compose (regenerate it with premises.py).
python3 ../../audit/bridge/compose/premises.py --check ||
  echo "premises.py --check: PREMISES.md is stale at this tree (reported, not a compose failure)"

# audit/bridge/compose/FrontendTable.v, the front end at the
# contract runtime of a table of contracts.  FrontendEntry.v (the front-end block above) states
# entry_compiled_adm at every table A of admitted externals (entry_check_adm_b A, the bridge
# check with the externals of A admitted) and every family rt of Lean runtimes that meets A
# (runtime_meets A rt).  table_runtime_meets: ContractEntry's contract_runtime T meets A when
# table_allows T holds at each external of A (ContractEntry.step1_lean_matched_table);
# entry_compiled_table: entry_compiled_adm there, every entry, T, A, rows and tp;
# entry_compiled_records: the same at HelperAlloc's record_table of the three contract records
# (table_allows at every external); table_premises_satisfiable: the non-vacuity of the new
# premise over a semantics (Satisfiable.table_allows_at at the record table at each external of
# the nonempty A0, the externals of Transport.alloc_box_rows, with extcall_properties and the
# rows and renaming premises at the same semantics; Satisfiable.satisfiable at no initializer).
# helper_rows_satisfiable, Transport.row_ok at the three rows of
# Transport.helper_rows (alloc_box_rows and lean_ctor_set at Transport.ctor_store_sem) and
# rename_at at their functions, at es_store (Satisfiable's ES with lean_ctor_set at
# ctor_store_sem, CtorStore.ctor_store_ok); main_compiled_ext, FrontendEntry.main_export_behaves at
# CallsAdmitted.ext_prog t E and the assembly of E (the internalize stage,
# CallsAdmitted.ext_route), and ext_stage_satisfiable, its new premises at the empty table.  It
# Requires ContractEntry, HelperAlloc, Satisfiable, CallsAdmitted (above) and FrontendEntry (the
# front-end block), so this block is after the Satisfiable block.  wrapof_check_adm,
# FrontendEntry.main_check_adm_b at WrapOf's field main and the table wrapof_A of its three
# externals (lean_box_uint32, lean_alloc_ctor, lean_ctor_set), at every word, by lazy and
# vm_compute; wrapof_table_terminates, FrontendEntry.main_check_terminates there at the contract
# runtime of the record table (the three records and BridgeWrapOf.FieldRunsOfRules premises).
# The chain to ccomp's export of WrapOfWrap.c is to the
# export renamed by its name table (export_all, export_rn and export_pairs, at every export and
# table, as c4.sh builds E_all and E_rn): the export names its globals by ccomp's sequential
# positives and the translation by lean_source_ident, so at the export itself Inject.side_b
# refuses every global the field main reaches.  wrapof_chain_adm: chain_adm_b wrapof_A from the
# field main at the word 7 to wrapof_all (the export with SemKWrapOf.wrapof_h's five helpers
# external, renamed), by lazy; wrapof_rename_checks: check_tags, check_rn and side_b at the
# renamed export, by vm_compute; wrapof_swap_terminates: chain_terminates_adm there.  The name
# table NamesWrapOfWrap.v is generated here: frontend/typedef_names.py of helper_exports.sh's
# ExportWrapOfWrap.v and its lean.h, c4.py's table with the composites that ccomp numbers
# (lean_object and lean_ctor_object, which lean.h declares without a tag: __884 and __891) named
# by their typedefs, as the translation names them (at c4.py's table the chain is refused).  The
# file also Requires SemK and SemKWrapOf (above).
# wrapof_ext_stage, main_compiled_ext's internalize premises at the export and the
# nonempty table wrapof_t1 (lean_alloc_ctor external), from HelperExports.AdmWrapOfWrap's
# export_internalize_on (helper_exports.sh --adm, above); wrapof_export_behaves, every
# compilation of the export behaves as Terminates E0 7, from wrapof_swap_terminates, the stated
# obligation wrapof_export_step (OPEN, PREMISES.md E17: the main, the renaming back and the four
# other helpers) and AdmWrapOfWrap.export_route (the export with lean_alloc_ctor external to
# its assembly).  It also Requires ShortPath (above).
# Every theorem and lemma of the file is checked in fail mode, entry_compiled_table,
# entry_compiled_records, main_compiled_ext, ext_stage_satisfiable, wrapof_ext_stage (CompCert's
# axiom external_functions_properties at lean_alloc_ctor) and wrapof_export_behaves against
# log/trusted-compiled.txt (compose/trusted-assumptions.txt and frontend/compiler-statement.txt).
# audit/bridge/compose/FieldMain.v, compiled here
# before FrontendTable.v (it Requires HelperSetters1 and TransportCheck): the main-level
# comparison at every program pair, field_call_adm_b_terminates (a main that reads a field of a
# constructor inline transports to a main that calls a ctor_get helper and an unbox helper with
# internal bodies, from the runs of those bodies, ctor_get1_runs and unbox1_runs); every
# theorem and lemma of FieldMain.v in fail mode.  FrontendTable.v's wrapof_main3_check,
# wrapof_get3 and wrapof_unbox3: its premises at the export with the three externals of
# wrapof_A only (lean_ctor_get and lean_unbox internal, wrapof_all3), used by WrapOfExport.v.
# FrontendTable.v's big_nat_satisfiable, the non-vacuity of the premises
# of entry_compiled_at and main_compiled_ext over the external semantics at the nonempty table
# of lean_big_usize_to_nat.
# FieldMain.v's main_call_adm_b_xmain (MainCheck.main_call_adm_b refuses
# every main whose body is xmain_fn's, as the translation's main of WrapOf is: c0_parts is None) and
# main_any_adm_b_terminates (main_call_adm_b or field_call_adm_b, one check); FrontendTable.v's
# big_main_check (a main that calls the admitted external lean_big_usize_to_nat is accepted at
# big_A and refused at nil), wrapof_main_refused and wrapof_main_any (WrapOf's export main accepted
# by main_any_adm_b at wrapof_A, with the helper premises of its field branch).
# main_any_adm_b is FrontendEntry.main_any_b at field_call_adm_b (the
# either-main check), main_any_adm_b_terminates its corollary;
# FieldMain.v's field_main_sound (field_call_adm_b is sound where the helpers run as lean.h's,
# FrontendEntry.main_sound_at) and FrontendTable.v's wrapof_main_sound (that premise of
# main_compiled_ext at every second main check, at WrapOf's export, from wrapof_get3 and
# wrapof_unbox3).
# audit/bridge/compose/ExportStage.v, compiled after FieldMain.v and
# before FrontendTable.v: calls_casted (every program admits its typed calls), row_internalizes
# (the stage of one helper whose body is in the program, every program pair), casted_route, and
# at ccomp's export of WrapOfWrap.c the table wrapof_t3 (lean_box_uint32, lean_alloc_ctor and
# lean_ctor_set) with wrapof_t3_bodies, which WrapOfExport.v's wrapof_export_compiled uses; every
# theorem and lemma in fail mode, casted_route also against frontend/compiler-statement.txt.
# table_bodies (the linked bodies meet a table of rows),
# table_ext_bodies (rows and linked bodies give ext_bodies, every table) and table_route (casted_route
# at it; against frontend/compiler-statement.txt too), wrapof_t3_table (the WrapOf instance:
# the three linked bodies meet Transport.helper_rows), wrapof_t3_bodies its corollary.
cd "$root/$work"
cp ../../audit/bridge/compose/FrontendTable.v ../../audit/bridge/compose/FieldMain.v \
  ../../audit/bridge/compose/ExportStage.v ../../audit/bridge/compose/WrapOfExport.v .
python3 ../../audit/bridge/frontend/typedef_names.py "$root/build/helper-exports/ExportWrapOfWrap.v" \
    "$root/build/helper-exports/include/lean/lean.h" > NamesWrapOfWrap.v 2> log/typedef-names.txt ||
  { cat log/typedef-names.txt; echo "typedef_names.py ExportWrapOfWrap.v: FAILED"; exit 1; }
ft_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes NamesWrapOfWrap.v > log/NamesWrapOfWrap.log 2>&1 ||
  { echo "rocq NamesWrapOfWrap: FAILED (log: $work/log/NamesWrapOfWrap.log)"; tail -20 log/NamesWrapOfWrap.log; exit 1; }
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes FieldMain.v > log/FieldMain.log 2>&1 ||
  { echo "rocq FieldMain: FAILED (log: $work/log/FieldMain.log)"; tail -20 log/FieldMain.log; exit 1; }
fm_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/FieldMain.v)
for name in ctor_get1_runs unbox1_runs field_main_terminates field_call_adm_b_terminates \
main_call_adm_b_xmain main_any_adm_b_terminates field_main_sound; do
  case " $(echo $fm_names) " in *" $name "*) ;; *) echo "field main: no theorem $name in FieldMain.v (found: $(echo $fm_names))"; exit 1 ;; esac
done
for name in $fm_names; do
  pa_check fail FieldMain "$name" "FieldMain_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "field main (M): ok, $(echo $fm_names | wc -w) theorems of FieldMain.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $fm_names))"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes ExportStage.v > log/ExportStage.log 2>&1 ||
  { echo "rocq ExportStage: FAILED (log: $work/log/ExportStage.log)"; tail -20 log/ExportStage.log; exit 1; }
es_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/ExportStage.v)
for name in step_casted calls_casted row_internalizes casted_internalize casted_route ext_ptr3 \
    ext_table_strip wrapof_t3_eq wrapof_t3_check wrapof_t3_bodies wrapof_t3_names \
    table_ext_bodies table_route wrapof_t3_table export_entry export_table_bodies export_table2_bodies table_bodies_entries box_uint32_entry alloc_ctor_entry ctor_set_entry; do
  case " $(echo $es_names) " in *" $name "*) ;; *) echo "export stage: no theorem $name in ExportStage.v (found: $(echo $es_names))"; exit 1 ;; esac
done
for name in $es_names; do
  case $name in
    casted_route|table_route) pa_check fail ExportStage "$name" "ExportStage_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail ExportStage "$name" "ExportStage_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "export stage (U'): ok, $(echo $es_names | wc -w) theorems of ExportStage.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $es_names); casted_route, table_route: and frontend/compiler-statement.txt)"
# FrontendTable.v adds main_chain_adm_b_second
# (main_chain_adm_b from the chain and the second check, every check and program), wrapof_main_chain and
# wrapof_main_compiled (E11, main_compiled_ext at WrapOf's field main through FrontendEntry.v's
# either-main check at fb := FieldMain.field_call_adm_b; against frontend/compiler-statement.txt
# too) and contract_rows_allow and contract_rows_meet_at (what LeanRuntimeContracts gives of
# Transport.row_ok at helper_rows: at non-volatile blocks and at the contract's own arguments only).
# table_ok_satisfiable (FrontendEntry.table_ok at the nonempty
# helper_rows at es_store inits, with extcall_properties, stated over Satisfiable.table_ok_at;
# the base-commit text of table_ok_satisfiable is checked in fail mode below), entry_linked_table (the front end
# at one table down to the assembly of the linked program with the runtime's Clight bodies,
# ExportStage.table_route) and wrapof_linked_route (its route at WrapOf's export); both against
# frontend/compiler-statement.txt too; the Example entry_table_nil_rows is compiled.
# main_linked_fsim (runtime inclusion at a field main: main_compiled_fsim with the runtime's
# linked bodies meeting the rows, ExportStage.table_bodies), against frontend/compiler-statement.txt
# too; entry_linked_table and wrapof_main_fsim are its corollaries.
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes FrontendTable.v > log/FrontendTable.log 2>&1 ||
  { echo "rocq FrontendTable: FAILED (log: $work/log/FrontendTable.log)"; tail -20 log/FrontendTable.log; exit 1; }
echo "rocq FrontendTable: ok, $(tail -1 log/FrontendTable.log)"
ft_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/FrontendTable.v)
for name in table_runtime_meets entry_compiled_table entry_compiled_records table_premises_satisfiable \
    es_store_rows helper_rows_satisfiable uint_not_ctor_set es_store_runtime_contracts \
    es_store_initializer_contracts es_store_helper_contracts main_compiled_fsim main_compiled_ext ext_stage_satisfiable big_nat_spec_args \
    big_nat_spec_stores es_big_hit big_nat_satisfiable \
    rules_table_terminates wrapof_check_adm wrapof_table_terminates wrapof_chain_adm wrapof_rename_checks wrapof_swap_terminates \
    wrapof_ext_stage wrapof_export_behaves wrapof_A_rows wrapof_swap_at wrapof_chain_adm3 wrapof_main3_check \
    wrapof_helpers3_ok wrapof_get3 wrapof_unbox3 big_main_check big_main_any wrapof_main_refused wrapof_main_any \
    wrapof_main_sound main_chain_adm_b_second wrapof_main_chain wrapof_main_fsim wrapof_main_compiled contract_rows_allow \
    contract_rows_meet_at table_ok_satisfiable entry_linked_table wrapof_linked_route main_linked_fsim; do
  case " $(echo $ft_names) " in *" $name "*) ;; *) echo "front end at a table: no theorem $name in FrontendTable.v (found: $(echo $ft_names))"; exit 1 ;; esac
done
for name in $ft_names; do
  case $name in
    entry_compiled_table|entry_compiled_records|main_compiled_fsim|main_compiled_ext|ext_stage_satisfiable|wrapof_ext_stage|wrapof_export_behaves|wrapof_main_fsim|wrapof_main_compiled|entry_linked_table|wrapof_linked_route|main_linked_fsim) pa_check fail FrontendTable "$name" "FrontendTable_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail FrontendTable "$name" "FrontendTable_$name" 1 || exit 1 ;;
  esac
done
# the statement gate's record: the base-commit text of table_ok_satisfiable
pa_check fail FrontendTable Twin.table_ok_satisfiable FrontendTable_Twin_table_ok_satisfiable 1 || exit 1
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "front end at a table (L5): ok, $(echo $ft_names | wc -w) theorems of FrontendTable.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $ft_names); entry_compiled_table entry_compiled_records main_compiled_fsim main_compiled_ext ext_stage_satisfiable wrapof_ext_stage wrapof_export_behaves wrapof_main_fsim wrapof_main_compiled entry_linked_table wrapof_linked_route main_linked_fsim: and frontend/compiler-statement.txt; assumptions:$(for name in $ft_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-FrontendTable_$name.txt" | tail -1)"; done))"
# audit/bridge/compose/WrapOfExport.v,
# compiled after FrontendTable.v.  The instance (ccomp's export of WrapOfWrap.c, the word 7):
# wrapof_rename_satisfiable (the non-vacuity of
# wrapof_export_compiled's rows and Globals.ext_rename_at at wrapof_A at one semantics with
# extcall_properties; its three contract records at the same
# semantics too, FrontendTable.es_store inits: es_store_rows, es_store_runtime_contracts,
# es_store_initializer_contracts, es_store_helper_contracts) and wrapof_export_compiled (every
# compilation of the export behaves as
# Terminates E0 7, from FrontendTable.wrapof_main_compiled, E11 through
# FrontendEntry.v's either-main check).  Every theorem and lemma in fail mode,
# wrapof_export_compiled also against frontend/compiler-statement.txt.
# wrapof_route_independent (one semantics with extcall_properties meets the
# bundle wrapof_route_premises, es_store; another, empty_sem at every name, does not:
# wrapof_route_refused_empty; so CompCert's axiom neither gives nor refutes it at
# external_functions_sem, and the bundle stays a premise there).
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes WrapOfExport.v > log/WrapOfExport.log 2>&1 ||
  { echo "rocq WrapOfExport: FAILED (log: $work/log/WrapOfExport.log)"; tail -20 log/WrapOfExport.log; exit 1; }
echo "rocq WrapOfExport: ok, $(tail -1 log/WrapOfExport.log)"
we_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/WrapOfExport.v)
for name in wrapof_rename_satisfiable wrapof_route_independent wrapof_export_fsim wrapof_export_compiled; do
  case " $(echo $we_names) " in *" $name "*) ;; *) echo "WrapOf export: no theorem $name in WrapOfExport.v (found: $(echo $we_names))"; exit 1 ;; esac
done
for name in $we_names; do
  case $name in
    wrapof_export_fsim|wrapof_export_compiled) pa_check fail WrapOfExport "$name" "WrapOfExport_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail WrapOfExport "$name" "WrapOfExport_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "WrapOf export (R): ok, $(echo $we_names | wc -w) theorems of WrapOfExport.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $we_names); wrapof_export_fsim wrapof_export_compiled: and frontend/compiler-statement.txt; assumptions:$(for name in $we_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-WrapOfExport_$name.txt" | tail -1)"; done))"

# audit/bridge/compose/SemKLean.v, the Lean run in the table's
# contracts (SemK.sem_K) and what stands between it and SemK.route_K.  (a) the star lifting at every
# step relation (star_lean_of_calls_at, lean_terminates_of_calls_at, main_runs_terminates_at: Layout.v's
# star_step1_lean_of_calls and ShortPath.v's two theorems at a step relation in place of step1);
# stepK_lean_matched_table (no premise at the externals) and main_runs_terminates_lean (every
# zero-parameter main and table, no runtime record); (b) SemKSimpl.simpl_K (proved above at every
# table whose contracts inject, and at WrapOfWrap's table by SemKWrapOf.wrapof_simpl_K) and (c)
# lean_ccomp_K stated as a definition (OPEN), with the check lean_ccomp_K_self, and its run form
# lean_ccomp_runs_K (OPEN; lean_ccomp_runs_of_K, the check lean_ccomp_runs_K_self); and
# asm_behaves_of_runs_K (the assembly behaviour from a run of q1 in the contracts, (b) and route_K's
# premises), asm_behaves_of_terminates_K (after (c)), lean_asm_behaves_K (after the Lean run and (c)
# in the run form, (b) discharged by SemKSimpl.simpl_K_inject) and wrapof_export_behaves_ext_K (its
# instance at the export: (c) only, in the run form, under HelperCtor.alloc_ctor_externals,
# with wrapof_export_behaves_K its corollary under the helper record).  route_K gives a complete route only with
# SemKWrapOf.wrapof_internalized_K, (b) (SemKSimpl.v and SemKWrapOf.v) and (c) (OPEN, here).  It needs ContractEntry.v, ShortPath.v, SemK.v, SemKSimpl.v and
# SemKWrapOf.v (above) and helper-exports.  Every Theorem, Lemma and Corollary is checked in fail
# mode against compose/trusted-assumptions.txt, the five that apply CompCert's proofs
# (asm_behaves_of_runs_K, asm_behaves_of_terminates_K, lean_asm_behaves_K, wrapof_export_behaves_ext_K,
# wrapof_export_behaves_K: Compiler's result and SimplLocals) against log/trusted-compiled.txt.
# asm_behaves_of_runs_back, lean_asm_behaves_back and
# wrapof_export_behaves_ext_back, the same with the simulation of p2 by the assembly
# (SemK.route_back) in place of the compilation equation; asm_behaves_of_runs_K, lean_asm_behaves_K
# and wrapof_export_behaves_ext_K are their corollaries.  The three are checked against
# log/trusted-compiled.txt (Asm.semantics_determinate, for the uniqueness of the behaviour).
# wrapof_export_behaves_on_back, wrapof_export_behaves_ext_back
# under K48 (HelperCtor.alloc_ctor_externals_on, SemKWrapOf.wrapof_internalized_on), with
# wrapof_export_behaves_ext_back its corollary; checked against log/trusted-compiled.txt too.
cd "$root/$work"
cp ../../audit/bridge/compose/SemKLean.v .
skl_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKLean.v > log/SemKLean.log 2>&1 ||
  { echo "rocq SemKLean: FAILED (log: $work/log/SemKLean.log)"; tail -30 log/SemKLean.log; exit 1; }
echo "rocq SemKLean: ok, $(tail -1 log/SemKLean.log)"
skl_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKLean.v)
for name in star_lean_of_calls_at stepK_lean_matched_table main_runs_terminates_lean wrapof_field_terminates_K asm_behaves_of_runs_K lean_asm_behaves_K wrapof_export_behaves_ext_K wrapof_export_behaves_K asm_behaves_of_runs_back lean_asm_behaves_back wrapof_export_behaves_on_back wrapof_export_behaves_ext_back field_terminates_K field_export_behaves_back; do
  case " $(echo $skl_names) " in *" $name "*) ;; *) echo "the Lean run in the contracts: no theorem $name in SemKLean.v (found: $(echo $skl_names))"; exit 1 ;; esac
done
for name in $skl_names; do
  case $name in
    asm_behaves_of_runs_K|asm_behaves_of_terminates_K|lean_asm_behaves_K|wrapof_export_behaves_ext_K|wrapof_export_behaves_K|asm_behaves_of_runs_back|lean_asm_behaves_back|wrapof_export_behaves_on_back|wrapof_export_behaves_ext_back|field_export_behaves_back) pa_check fail SemKLean "$name" "SemKLean_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail SemKLean "$name" "SemKLean_$name" 1 || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$skl_includes0
echo "the Lean run in the contracts: ok, $(echo $skl_names | wc -w) theorems of SemKLean.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $skl_names); asm_behaves_of_runs_K asm_behaves_of_terminates_K lean_asm_behaves_K wrapof_export_behaves_ext_K wrapof_export_behaves_K asm_behaves_of_runs_back lean_asm_behaves_back wrapof_export_behaves_on_back wrapof_export_behaves_ext_back field_export_behaves_back: and frontend/compiler-statement.txt; assumptions:$(for name in $skl_names; do printf ' %s %s' "$name" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKLean_$name.txt" | tail -1)"; done))"

# Step (c) of the sem_K route: compose/SemKFront.v.  (c1)
# wrapof_record_incl: at the externals that wrapof_field_adm admits (lean_box_uint32, lean_alloc_ctor,
# lean_ctor_set with a pointer third parameter) and arguments cast to their types, every
# outcome of ContractEntry's record_table (every record parameter set and symbol environment)
# is an outcome of SemKWrapOf.wrapof_h's contract; run_inv (BridgeCheck's state_allowed at the
# translation's admission and cast arguments at external calls) holds initially and after every
# stepK step of every table (run_inv_initial, run_inv_step) and gives the admission and the casts
# at an external call (run_inv_call).  (c2), first link: run_transport_K and
# terminates_transport_K lift the front end's Transport (Frontend.Transport, T3) to SemK.sem_K
# for every p, q, S, admission flags, two tables KT1 KT2 and invariant meeting the premises
# (KN, KINJ, KINC, ADB, ADX, Inv_init, Inv_step and T3's own); wrapof_runs_h is the concrete
# instance (non-vacuity of those premises): every terminating run of the translation of WrapOf's
# field main in sem_K at kt_lean (record_table ..) is a run in sem_K at wrapof_h's table with the
# same trace and word, and wrapof_field_terminates_h (its corollary) gives the translation's
# termination there with the word.  lean_ccomp_runs_K stays OPEN (SemKChain.v, SemKLinks.v and SemKRename.v lift
# Cenv, T3, Temps, Skip, check_norm, Tags and Globals check_rn; not the main call).  It needs SemKLean.v (above), SetterInject.v and
# SetterStart.v (the setter blocks), helper-exports and the front end.  Every Theorem, Lemma and
# Corollary is checked in fail mode against compose/trusted-assumptions.txt:
# SetterInject.ext_sim_self takes es_inject external_functions_sem and es_inject
# inline_assembly_sem as premises in place of CompCert's axioms, and wrapof_runs_h and
# wrapof_field_terminates_h take the two premises.
# K4 at the translation itself: sim_transport_K, the first link in the simulation
# form lean_forward_simulation (lock step, index unit, empty order) at the section's premises and
# an initial memory of q at every initial state of p (initial_init_mem at p = q); field_sim_K, the
# simulation from cq at kt_lean (record_table ..) to cq at every table meeting kt_external,
# kt_inject and field_contracts, at every program passing bridge_check at wrapof_field_adm with no
# volatile global, under the two es_inject premises; field_ccomp_K, SemKLean.lean_ccomp_K at
# q1 = cq from it (not K4 at ccomp's export).
cd "$root/$work"
cp ../../audit/bridge/compose/SemKFront.v .
skf_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKFront.v > log/SemKFront.log 2>&1 ||
  { echo "rocq SemKFront: FAILED (log: $work/log/SemKFront.log)"; tail -30 log/SemKFront.log; exit 1; }
echo "rocq SemKFront: ok, $(tail -1 log/SemKFront.log)"
skf_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKFront.v)
for name in record_incl_K wrapof_record_incl kt_of_external kt_lean_none_K field_contracts_incl field_h_field_contracts wrapof_field_contracts wrapof_hb_field_contracts callchain_field_contracts run_inv_initial run_inv_step run_inv_call run_transport_K terminates_transport_K sim_transport_K wrapof_runs_h wrapof_field_terminates_h initial_init_mem field_sim_K field_ccomp_K; do
  case " $(echo $skf_names) " in *" $name "*) ;; *) echo "front end at sem_K: no theorem $name in SemKFront.v (found: $(echo $skf_names))"; exit 1 ;; esac
done
skf_counts=""
for name in $skf_names; do
  pa_check fail SemKFront "$name" "SemKFront_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skf_names; do
  skf_counts="$skf_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKFront_$name.txt" | tail -1)"
done
includes=$skf_includes0
echo "front end at sem_K (first link): ok, record_incl_K (every table meeting field_contracts; wrapof_record_incl its corollary at kt_of wrapof_h; wrapof_field_contracts and wrapof_hb_field_contracts two tables; field_h_field_contracts every table of SemKCallChain.field_h, callchain_field_contracts at CallChainWrap's), wrapof_record_incl, run_inv_step, run_transport_K and wrapof_runs_h, sim_transport_K, field_sim_K and field_ccomp_K (K4 at q1 = cq, every program passing the two checks and every table meeting kt_external, kt_inject and field_contracts); $(echo $skf_names | wc -w) theorems of SemKFront.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skf_counts)"
# CallChain's field main at its table (compose/callchain-table.sh).
# It runs here, after SemKFront.v: SemKChain.v and SemKRename.v read
# Bridge.CallChainImport, SemKMain.v and SemKExport.v CallChainTable.v (callchain_q1_K at SemKCallChain.callchain_h).
cd "$root" || exit 1
. audit/bridge/compose/callchain-table.sh

# Step (c2) of the sem_K route: compose/SemKChain.v, the front
# end's chain at SemK.sem_K.  runs_K KT p q: every terminating run of p in sem_K KT function_entry1
# is one of q with the same trace and word (runs_K_refl, runs_K_trans).  cenv_runs_K: the Cenv link
# (Frontend.Cenv.cenv_sim) at sem_K, at every two programs meeting Cenv.match_cenv and every table
# (cenv_defs_ok_same: match_cenv p p).  checked_runs_K: T3 at the checker
# (TransportCheck.checked_run_transport_adm) at sem_K, at every pair passing side_b and
# common_reach_b, every table A of admitted externals, every rows meeting Transport.row_ok that
# lists the externals of A with no contract, and every table KT whose contracts inject with no
# contract at a reachable builtin; chain_head_runs_K: the two under chain_head_b (the conjuncts of
# TransportCheck.chain_adm_b before its Skip.check_norm), from p to mid (with_types p e) e.  At wrapOf's field entry and WrapOfWrap's table
# (kt_of wrapof_h, the five helpers with lean_alloc_ctor): wrapof_ccomp_runs_K reduces
# SemKLean.lean_ccomp_runs_K to a runs_K from each translation to q1, and wrapof_ccomp_runs_chain
# states what remains (the links after T3: Skip, the main call, Tags and the rename to the export)
# as one premise; wrapof_chain_self and wrapof_ccomp_runs_chain_nv are its non-vacuity check (at
# the word 7 and the table FrontendTable.wrapof_A the translation passes chain_head_b against
# itself: wrapof7_adm, wrapof7_side, wrapof7_reach and wrapof7_init compute the conjuncts at the
# translation's fields; that is not ccomp's export); wrapof_ccomp_runs_K_nv: wrapof_ccomp_runs_K's
# run premise holds at that q1.  lean_ccomp_runs_K at ccomp's export stays OPEN.
# It needs SemKFront.v and FrontendTable.v (above), helper-exports and the front end.  Every
# Theorem, Lemma and Corollary is checked in fail mode against compose/trusted-assumptions.txt.
# The three links as lean_forward_simulation (BackendCertificateSemantics'
# forward simulation diagram): cenv_sim_K (lock step, each step by cenv_step_K), checked_sim_K
# (SemKFront.sim_transport_K) and chain_head_sim_K (the two composed by the front end's
# LeanSim.lean_compose); cenv_runs_K, checked_runs_K and chain_head_runs_K are their corollaries by
# lean_forward_simulation_preserves_termination.  Every program pair and table meeting the premises.
cd "$root/$work"
cp ../../audit/bridge/compose/SemKChain.v .
skc_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKChain.v > log/SemKChain.log 2>&1 ||
  { echo "rocq SemKChain: FAILED (log: $work/log/SemKChain.log)"; tail -30 log/SemKChain.log; exit 1; }
echo "rocq SemKChain: ok, $(tail -1 log/SemKChain.log)"
skc_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKChain.v)
for name in runs_K_trans cenv_step_K cenv_sim_K cenv_runs_K checked_sim_K checked_runs_K chain_head_sim_K chain_head_runs_K wrapof_ccomp_runs_K wrapof_ccomp_runs_chain wrapof_chain_self wrapof_ccomp_runs_chain_nv wrapof7_names callchain_reach_builtins; do
  case " $(echo $skc_names) " in *" $name "*) ;; *) echo "front-end chain at sem_K: no theorem $name in SemKChain.v (found: $(echo $skc_names))"; exit 1 ;; esac
done
skc_counts=""
for name in $skc_names; do
  pa_check fail SemKChain "$name" "SemKChain_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skc_names; do
  skc_counts="$skc_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKChain_$name.txt" | tail -1)"
done
includes=$skc_includes0
echo "front-end chain at sem_K (simulations): ok, cenv_sim_K, checked_sim_K and chain_head_sim_K (lean_forward_simulation, every program pair and table meeting the premises), their corollaries cenv_runs_K, checked_runs_K and chain_head_runs_K, and wrapof_ccomp_runs_chain (lean_ccomp_runs_K at wrapOf's field entry from one premise; non-vacuity wrapof_ccomp_runs_chain_nv), callchain_reach_builtins (no builtin reachable in CallChain's field entry, every byte); $(echo $skc_names | wc -w) theorems of SemKChain.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skc_counts)"
# Step (c2) of the sem_K route: compose/SemKLinks.v, the
# Skip.check_norm link of the front end's chain at SemK.sem_K.  Scope: every program and
# table.  sim_runs_K: a star-form simulation of the steps of
# stepK KT function_entry1 gives runs_K KT p tp; temps_runs_K (Frontend.Temps, lockstep) and
# skip_runs_K (Frontend.Skip, stuttering: skip_step_K is Skip.step_sim with the target's steps in
# stepK, every one a statement step) at every match_prog p tp and table; norm_runs_K: runs_K from
# Skip.check_norm p tp (the last conjunct of TransportCheck.chain_adm_b).
# check_norm_refl (Skip.check_norm p p at every program, by one proof, not by evaluation),
# mid_swap_self (mid and main_swap of a program with distinct names against itself are equal);
# tags_runs_K (Frontend.Tags, lockstep, every injective tg and Tags.match_tags) and
# check_tags_runs_K (Tags.check_tags at sem_K); wrapof_ccomp_runs_swap: wrapof_ccomp_runs_chain at
# the full chain_adm_b with the run premise from main_swap (with_types cq e) e, non-vacuity
# wrapof_ccomp_runs_swap_nv at the word 7 against itself (wrapof7_norm: mid_swap_self at
# SemKChain's wrapof7_names, then check_norm_refl; not ccomp's export).  The main call is
# lifted to sem_K in SemKMain.v and Globals check_rn in SemKRename.v (below).  It needs SemKChain.v (above), helper-exports and the front end.  Every Theorem,
# Lemma and Corollary is checked in fail mode against compose/trusted-assumptions.txt.
# lock_sim_K (a lock-step lean_forward_simulation at sem_K from a one-step
# match), temps_sim_K and tags_sim_K (lock step; temps_step_K is one step), norm_sim_K (skip_sim_K,
# temps_sim_K, skip_sim_K composed by LeanSim.lean_compose) and check_tags_sim_K (tags_sim_K, then
# norm_sim_K); temps_runs_K, norm_runs_K, tags_runs_K and check_tags_runs_K are their corollaries.
# Every program pair and table.
cd "$root/$work"
cp ../../audit/bridge/compose/SemKLinks.v .
skl_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKLinks.v > log/SemKLinks.log 2>&1 ||
  { echo "rocq SemKLinks: FAILED (log: $work/log/SemKLinks.log)"; tail -30 log/SemKLinks.log; exit 1; }
echo "rocq SemKLinks: ok, $(tail -1 log/SemKLinks.log)"
skl_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKLinks.v)
for name in sim_runs_K lock_sim_K temps_sim_K temps_runs_K skip_sim_K skip_runs_K norm_sim_K norm_runs_K check_norm_refl mid_swap_self tags_sim_K tags_runs_K check_tags_sim_K check_tags_runs_K wrapof7_norm wrapof_ccomp_runs_swap wrapof_ccomp_runs_swap_nv; do
  case " $(echo $skl_names) " in *" $name "*) ;; *) echo "front-end links at sem_K: no theorem $name in SemKLinks.v (found: $(echo $skl_names))"; exit 1 ;; esac
done
skl_counts=""
for name in $skl_names; do
  pa_check fail SemKLinks "$name" "SemKLinks_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skl_names; do
  skl_counts="$skl_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKLinks_$name.txt" | tail -1)"
done
includes=$skl_includes0
echo "front-end links at sem_K (skip_sim_K, simulations): ok, sim_runs_K, lock_sim_K, temps_sim_K, skip_sim_K (the Skip link as a lean_forward_simulation, index nat with Skip.measure), norm_sim_K, tags_sim_K and check_tags_sim_K (lean_forward_simulation, every program pair and table), their corollaries temps_runs_K, skip_runs_K, norm_runs_K, tags_runs_K and check_tags_runs_K, check_norm_refl and wrapof_ccomp_runs_swap (non-vacuity wrapof_ccomp_runs_swap_nv); $(echo $skl_names | wc -w) theorems of SemKLinks.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skl_counts)"
# Step (c2) of the sem_K route: compose/SemKRename.v, Globals' renaming
# (Globals.check_rn) of the entry chain at SemK.sem_K.  Scope: every two programs, renaming and
# table (word 7 only in the non-vacuity lemmas).  rn_terminates_K: a run of p at sem_K KT is a run
# of tp at the renamed trace under Globals.match_rn, ext_rename_at P at the external functions
# the Clight steps call, contracts that keep the renamed trace and a step invariant giving ax P;
# check_rn_runs_K: the same from Globals.check_rn m p tp = true; check_rn_runs_wrapof (and _E0):
# at the WrapOf table every premise but check_rn and bridge_check holds (wrapof_silent: every
# contract of wrapof_h has trace E0); check_rn_runs_silent (and _E0) at every table
# whose contracts have trace E0 (kt_silent), check_rn_runs_wrapof its instance; non-vacuity check_rn_self (check_rn nil p p at every
# program, by one proof), check_rn_runs_K_nv and check_rn_runs_wrapof_nv at the word 7 (the
# translation against itself; not ccomp's export).  wrapof_ccomp_runs_rn: lean_ccomp_runs_K at
# wrapOf's field entry at every q1 with Globals.check_rn m q0 q1 from a q0 that meets SemKLinks'
# wrapof_ccomp_runs_swap premises, with bridge_check q0 R at an admission check R that admits
# only externals with a contract (kt_adm KT, ax_none_adm; R = wrapof_field_adm in the
# non-vacuity lemmas); non-vacuity
# wrapof_ccomp_runs_rn_nv at the word 7 against itself (main_swap_self: main_swap (with_types p
# p) p = p at distinct names).  The main call is lifted in SemKMain.v.  It needs SemKLinks.v
# (above), helper-exports and the front end.  Every Theorem, Lemma and Corollary is checked in
# fail mode against compose/trusted-assumptions.txt.
# rn_sim_rtr_K, the rename as a simulation onto the front end's
# Globals.rn_sem (every step's trace renamed by Globals.rtr g) of tp's sem_K under the section's
# premises (every program pair and table; no silent-trace premise); check_rn_sim_K the same from
# Globals.check_rn m p tp = true; rn_terminates_K and check_rn_runs_K (the renamed trace) are their
# one-line corollaries.
cd "$root/$work"
cp ../../audit/bridge/compose/SemKRename.v .
skr_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKRename.v > log/SemKRename.log 2>&1 ||
  { echo "rocq SemKRename: FAILED (log: $work/log/SemKRename.log)"; tail -30 log/SemKRename.log; exit 1; }
echo "rocq SemKRename: ok, $(tail -1 log/SemKRename.log)"
skr_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKRename.v)
for name in rn_terminates_K check_rn_runs_K rn_sim_rtr_K check_rn_sim_K kt_of_silent field_h_silent_entries field_h_silent wrapof_silent wrapof_hb_silent callchain_silent callchain_bridge kt_krn kt_adm_kt ax_none_adm rn_sim_K check_rn_step_K silent_step_E0 check_rn_sim_silent check_rn_runs_silent check_rn_runs_silent_E0 check_rn_runs_wrapof check_rn_runs_wrapof_E0 check_rn_self check_rn_runs_K_nv check_rn_runs_wrapof_nv main_swap_self wrapof_ccomp_runs_rn wrapof_ccomp_runs_rn_nv; do
  case " $(echo $skr_names) " in *" $name "*) ;; *) echo "Globals renaming at sem_K: no theorem $name in SemKRename.v (found: $(echo $skr_names))"; exit 1 ;; esac
done
skr_counts=""
for name in $skr_names; do
  pa_check fail SemKRename "$name" "SemKRename_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skr_names; do
  skr_counts="$skr_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKRename_$name.txt" | tail -1)"
done
includes=$skr_includes0
echo "Globals renaming at sem_K: ok, rn_terminates_K, check_rn_runs_K, check_rn_runs_silent (every table with silent contracts, kt_silent; wrapof_silent and wrapof_hb_silent two tables; rn_sim_K, check_rn_step_K and check_rn_sim_silent, the rename in step and simulation form, check_rn_runs_silent_E0 its corollary; rn_sim_rtr_K and check_rn_sim_K, the rename as a simulation at the renamed trace (Globals.rn_sem), rn_terminates_K and check_rn_runs_K their corollaries), check_rn_runs_wrapof and wrapof_ccomp_runs_rn (non-vacuity check_rn_self, check_rn_runs_K_nv, check_rn_runs_wrapof_nv, wrapof_ccomp_runs_rn_nv), field_h_silent (every table of SemKCallChain.field_h; wrapof_silent and callchain_silent its instances) and callchain_bridge (every translation of CallChain's field entry passes bridge_check at wrapof_field_adm); $(echo $skr_names | wc -w) theorems of SemKRename.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skr_counts)"
# K33: compose/SemKMain.v, the main call at sem_K.  starN_plug_K and
# starN_unplug_K: Plug's continuation lemmas at SemK.stepK (every table, environment and
# continuation without a call); field_main_sim_K and field_call_sim_K (simulation form, index nat; field_main_runs_K and field_call_runs_K their corollaries):
# FieldMain.field_call_adm_b lifted to sem_K, the runs of q's functions with p's main (the
# field read inline) are runs of q (main calls the get and unbox externals), at every program
# pair, table and external whose contract in the table is a get/unbox contract;
# wrapof_main_runs_K: at the translation cq of wrapOf's field main at 7, the runs of
# FrontendTable.wrapof_swap cq at sem_K (kt_of wrapof_h) are runs of wrapof_all (K33).  It needs
# FieldMain.v, FrontendTable.v and SemKFront.v (above).  Every Theorem, Lemma and Corollary is
# checked in fail mode against compose/trusted-assumptions.txt.
cd "$root/$work"
cp ../../audit/bridge/compose/SemKMain.v .
skm_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKMain.v > log/SemKMain.log 2>&1 ||
  { echo "rocq SemKMain: FAILED (log: $work/log/SemKMain.log)"; tail -30 log/SemKMain.log; exit 1; }
echo "rocq SemKMain: ok, $(tail -1 log/SemKMain.log)"
skm_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKMain.v)
for name in starN_plug_K starN_unplug_K field_main_sim_K field_main_runs_K field_call_sim_K field_call_runs_K wrapof_main_runs_K get_ext_K_incl unbox_ext_K_incl kt_none_b_no_ext wrapof_swap_builtins field_get_K field_unbox_K callchain_ext_helpers callchain_get_K callchain_unbox_K callchain_main_check; do
  case " $(echo $skm_names) " in *" $name "*) ;; *) echo "main call at sem_K: no theorem $name in SemKMain.v (found: $(echo $skm_names))"; exit 1 ;; esac
done
skm_counts=""
for name in $skm_names; do
  pa_check fail SemKMain "$name" "SemKMain_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $skm_names; do
  skm_counts="$skm_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKMain_$name.txt" | tail -1)"
done
includes=$skm_includes0
echo "main call at sem_K (simulation form): ok, field_main_sim_K and field_call_sim_K (lean_forward_simulation, step by step, every program pair and table), their corollaries field_main_runs_K and field_call_runs_K and wrapof_main_runs_K (wrapof_swap cq against wrapof_all), field_get_K and field_unbox_K (every program and every table of SemKCallChain.field_h; wrapof_get_K, wrapof_unbox_K, callchain_get_K and callchain_unbox_K their instances) and callchain_main_check (the main check at CallChainTable.callchain_all, computed); $(echo $skm_names | wc -w) theorems of SemKMain.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$skm_counts)"
# Step (c) of the sem_K route at ccomp's export: compose/SemKExport.v.
# Scope: one program pair (the translation of wrapOf's field main at the word 7 against ccomp's
# export of WrapOfWrap.c with the five helpers of wrapof_h external, FrontendTable.wrapof_q1),
# record_table .. and kt_of wrapof_h.  wrapof_rn_bridge: bridge_check wrapof_rn (kt_adm (kt_of
# wrapof_h)) by evaluation (the export's main calls lean_ctor_get and lean_unbox); wrapof_rn_back:
# the runs of wrapof_rn at sem_K are runs of wrapof_q1 at the renamed trace (check_rn_runs_wrapof
# at the computed check_rn); wrapof_export_runs_K: lean_ccomp_runs_K at wrapof_q1 under es_inject
# (the main call, the runs of wrapof_swap cq are runs of wrapof_all, is
# SemKMain.wrapof_main_runs_K).
# ext_entry_simpl and ext_table_simpl (SimplLocals keeps SemK.ext_table, every
# program and table), wrapof_q1_simpl (K13's q1 at SimplLocals' output E2 is wrapof_q1) and
# wrapof_export_behaves_main (SemKLean's wrapof_export_behaves_K, K13, with its (c) premise from
# wrapof_export_runs_K: the export's assembly terminates with 7 under es_inject, the helper
# record and Box FieldRunsOfRules).  It needs SemKRename.v, NamesWrapOfWrap.v and SemKMain.v
# (above).
# M6 (DISCHARGED): es_inject_compcert, es_inject at external_functions_sem
# and inline_assembly_sem from CompCert's own Events.external_functions_properties and
# Events.inline_assembly_properties (SetterInject.es_inject_of); wrapof_export_behaves_main uses
# it and has no es_inject premise (its premises: the helper record, Box FieldRunsOfRules and
# transf_clight_program = OK tp).
# K21 at every field entry of the same shape: field_runs_h (SemKFront's
# wrapof_runs_h at every program that passes bridge_check at wrapof_field_adm and has no volatile
# global), field_export_runs_K (lean_ccomp_runs_K at every Lean entry, export e, q0, q1, maps, A,
# rows, R and helpers, from the checks per translation (bridge_check, no volatile global, no
# builtin with a contract, chain_adm_b, row_ok, field_call_adm_b) and per export (get_ext_K,
# unbox_ext_K, check_tags, check_rn, bridge_check q0 R); one table, kt_of wrapof_h) and
# field_export_runs_K_nv (its premises at ccomp's export of WrapOfWrap.c, the word 7);
# wrapof_export_runs_K is field_export_runs_K at field_export_runs_K_nv.
# K21 at every table: field_runs_K and field_export_runs_KT, field_runs_h and
# field_export_runs_K at every table KT with no contract outside EF_external (SemKFront.kt_external),
# injecting contracts (SemKWrapOf.kt_inject), contracts with trace E0 (SemKRename.kt_silent) and
# the three contracts of SemKFront.field_contracts; field_runs_h and field_export_runs_K are
# their one-line corollaries at kt_of wrapof_h.  Non-vacuity at two tables at ccomp's export:
# wrapof_table_props (kt_of wrapof_h, with field_export_runs_K_nv) and field_export_runs_hb_nv
# (kt_of SemKWrapOf.wrapof_hb: wrapof_h and lean_box with HelperBodies.box_out, six names);
# wrapof_export_runs_hb is field_export_runs_KT there.
# K10 at the export: HelperCtor.v's alloc_ctor_externals, the three true externals
# lean_alloc_ctor's body calls (lean_alloc_small_object_core, lean_inc_heartbeat, mi_malloc: three
# of the helper record's ten fields); alloc_ctor_externals_satisfiable (non-vacuity: helper_model
# nil, Satisfiable.v's ES nil, with extcall_properties) and wrapof_export_behaves_narrow
# (wrapof_export_behaves_main's conclusion with the three fields for K10, from SemKLean's
# wrapof_export_behaves_ext_K; one program, every compilation); wrapof_export_behaves_main is its
# corollary by HelperCtor.alloc_ctor_externals_of.  wrapof_export_behaves_narrow (K39) has three
# premises: K38 (alloc_ctor_externals external_functions_sem, a runtime obligation, SATISFIABLE, OPEN
# at external_functions_sem, shown not to follow from external_functions_properties), K11 (Box
# BridgeWrapOf_FieldRunsOfRules) and K15 (Compiler.transf_clight_program ExportWrapOfWrap.prog = OK tp, OPEN).
# K4 at the translation: wrapof_field_ccomp_K, SemKFront.field_ccomp_K at wrapOf's
# field entry, every word, at kt_of wrapof_h and kt_of wrapof_hb (wrapof_table_props,
# field_export_runs_hb_nv), with es_inject_compcert for M6: lean_ccomp_K at q1 = cq, no premise
# but the translation equation (wrapof_field_ccomp_K_nv: it holds at the word 7); not K4 at
# ccomp's export, where the main call in simulation form is open.
# K4 at ccomp's export: field_export_sim_KT (lean_ccomp_K under the premises
# of field_export_runs_KT: six lean_forward_simulations, SemKFront.field_sim_K, chain_head_sim_K,
# norm_sim_K, SemKMain.field_call_sim_K, check_tags_sim_K and SemKRename.check_rn_sim_silent,
# composed by the front end's LeanSim.lean_compose; every field entry of the same shape and every
# table meeting the four properties), wrapof_export_sim_K and wrapof_export_sim_hb (its instances
# at ccomp's export at the two tables, under es_inject), wrapof_export_ccomp_K (both at
# es_inject_compcert, no premise) and wrapof_export_ccomp_K_nv (the translation at the word 7
# exists and both simulations hold from it); field_runs_K, field_export_runs_KT,
# wrapof_export_runs_K and wrapof_export_runs_hb are run-form corollaries, and
# wrapof_export_behaves_narrow's run premise is the run form of wrapof_export_sim_K.
# Every Theorem, Lemma and Corollary is checked in fail mode against
# compose/trusted-assumptions.txt, es_inject_compcert, wrapof_field_ccomp_K and
# wrapof_field_ccomp_K_nv (CompCert's two proof axioms), wrapof_export_behaves_main and wrapof_export_behaves_narrow (CompCert's
# compiler) against log/trusted-compiled.txt.
# Also wrapof_export_ccomp_K and wrapof_export_ccomp_K_nv (CompCert's two proof
# axioms, by es_inject_compcert) against log/trusted-compiled.txt.
# wrapof_export_behaves_back, wrapof_export_behaves_narrow with the
# simulation of SimplLocals' output of the export by tp (SemKLean.wrapof_export_behaves_ext_back)
# in place of K15 (one program, every assembly program meeting it), against
# log/trusted-compiled.txt (es_inject_compcert, Asm.semantics_determinate);
# wrapof_export_behaves_narrow is its corollary at ClightBackendSemantics.back_correct.
# wrapof_export_behaves_back_on, wrapof_export_behaves_back under
# K48 (HelperCtor.alloc_ctor_externals_on, SemKLean.wrapof_export_behaves_on_back), with
# wrapof_export_behaves_back its corollary; against log/trusted-compiled.txt too.
# The same K4 at a second program pair, CallChain's field
# entry at the byte 7 against ccomp's export of CallChainWrap.c (CallChainTable.callchain_q1_K) at
# kt_of SemKCallChain.callchain_h: callchain_export_sim_K (field_export_sim_KT unchanged, at
# callchain_table_props and callchain_export_runs_K_nv, with callchain_rn_bridge),
# callchain_export_runs_K (run form) and callchain_export_ccomp_K (no premise, against
# log/trusted-compiled.txt).
cd "$root/$work"
cp ../../audit/bridge/compose/SemKExport.v .
ske_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SemKExport.v > log/SemKExport.log 2>&1 ||
  { echo "rocq SemKExport: FAILED (log: $work/log/SemKExport.log)"; tail -30 log/SemKExport.log; exit 1; }
echo "rocq SemKExport: ok, $(tail -1 log/SemKExport.log)"
ske_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SemKExport.v)
for name in wrapof_rn_bridge wrapof_rn_back field_runs_K field_runs_h field_export_sim_KT field_export_runs_KT field_export_runs_K field_export_runs_K_nv wrapof_export_sim_K wrapof_export_runs_K wrapof_table_props field_export_runs_hb_nv wrapof_export_sim_hb wrapof_export_runs_hb ext_entry_simpl ext_table_simpl wrapof_q1_simpl es_inject_compcert wrapof_export_behaves_main alloc_ctor_externals_satisfiable small_core_layout_none mi_malloc_layout_none alloc_ctor_externals_fields_none alloc_ctor_externals_not_of_properties wrapof_export_behaves_narrow wrapof_export_behaves_back_on wrapof_export_behaves_back wrapof_field_ccomp_K wrapof_field_ccomp_K_nv wrapof_export_ccomp_K wrapof_export_ccomp_K_nv callchain_rn_bridge callchain_export_runs_K_nv callchain_table_props callchain_export_sim_K callchain_export_runs_K callchain_export_ccomp_K field_q1_simpl callchain_field_terminates_K callchain_q1_simpl field_export_behaves_back_on callchain_export_behaves_back_on callchain_export_behaves_back callchain_export_behaves_narrow callchain_export_behaves_main; do
  case " $(echo $ske_names) " in *" $name "*) ;; *) echo "sem_K at ccomp's export: no theorem $name in SemKExport.v (found: $(echo $ske_names))"; exit 1 ;; esac
done
ske_counts=""
for name in $ske_names; do
  case $name in
    es_inject_compcert|wrapof_export_behaves_main|wrapof_export_behaves_narrow|wrapof_export_behaves_back_on|wrapof_export_behaves_back|wrapof_field_ccomp_K|wrapof_field_ccomp_K_nv|wrapof_export_ccomp_K|wrapof_export_ccomp_K_nv|callchain_export_ccomp_K|field_export_behaves_back_on|callchain_export_behaves_back_on|callchain_export_behaves_back|callchain_export_behaves_narrow|callchain_export_behaves_main) pa_check fail SemKExport "$name" "SemKExport_$name" 1 log/trusted-compiled.txt || exit 1 ;;
    *) pa_check fail SemKExport "$name" "SemKExport_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1 ;;
  esac
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $ske_names; do
  ske_counts="$ske_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SemKExport_$name.txt" | tail -1)"
done
includes=$ske_includes0
echo "sem_K at ccomp's export: ok, wrapof_rn_bridge, wrapof_rn_back, field_runs_K and field_export_runs_KT (K21 at every field entry of the same shape and every table meeting kt_external, kt_inject, kt_silent and field_contracts), field_runs_h and field_export_runs_K (their one-line corollaries at kt_of wrapof_h, one table), non-vacuity at two tables at ccomp's export (wrapof_table_props with field_export_runs_K_nv at kt_of wrapof_h, field_export_runs_hb_nv at kt_of wrapof_hb; wrapof_export_runs_hb), wrapof_export_runs_K, ext_table_simpl, wrapof_q1_simpl, es_inject_compcert and wrapof_export_behaves_main (the main call by SemKMain.wrapof_main_runs_K, no es_inject premise), wrapof_export_behaves_narrow (premises K38 HelperCtor.alloc_ctor_externals external_functions_sem, the three true externals of lean_alloc_ctor's body, a runtime obligation, OPEN at external_functions_sem: SATISFIABLE by alloc_ctor_externals_satisfiable, and not a consequence of CompCert's external_functions_properties by alloc_ctor_externals_not_of_properties (es_none has extcall_properties and fails each field, alloc_ctor_externals_fields_none from small_core_layout_none and mi_malloc_layout_none); K11 Box FieldRunsOfRules; K15 transf_clight_program ExportWrapOfWrap.prog = OK tp, OPEN, not provable in Rocq (Allocation's sealed solver) and not discharged by certify's stock_correct, which takes Make(P)'s equation; wrapof_export_behaves_main its corollary), wrapof_field_ccomp_K (K4 at q1 = cq at wrapOf's field entry, every word, two tables, no premise but the translation equation, wrapof_field_ccomp_K_nv at the word 7), field_export_sim_KT, wrapof_export_sim_K, wrapof_export_sim_hb, wrapof_export_ccomp_K and wrapof_export_ccomp_K_nv (K4 at ccomp's export, one composed lean_forward_simulation per translation at the word 7, two tables, no premise; field_export_sim_KT at every field entry of the same shape and every table meeting the four properties; field_runs_K, field_export_runs_KT, wrapof_export_runs_K and wrapof_export_runs_hb run-form corollaries), wrapof_export_behaves_back (wrapof_export_behaves_narrow with the backend simulation of SimplLocals' output in place of K15, narrow its corollary), wrapof_export_behaves_back_on (wrapof_export_behaves_back under K48 HelperCtor.alloc_ctor_externals_on external_functions_sem, mi_malloc only at the sizes mi_malloc_size_ok accepts, SATISFIABLE by AllocModel.alloc_ctor_externals_on_satisfiable; wrapof_export_behaves_back its corollary by alloc_ctor_externals_on_of), callchain_export_sim_K and callchain_export_ccomp_K (K4 at ccomp's export of CallChainWrap.c, the byte 7, kt_of SemKCallChain.callchain_h, field_export_sim_KT at callchain_table_props and callchain_export_runs_K_nv; callchain_export_runs_K the run form; callchain_export_ccomp_K no premise), field_q1_simpl, callchain_field_terminates_K, callchain_q1_simpl and callchain_export_behaves_back_on, callchain_export_behaves_back, callchain_export_behaves_narrow and callchain_export_behaves_main (K13, K11 and K15 at ccomp's export of CallChainWrap.c, the byte 7, instances of SemKLean's field_terminates_K and field_export_behaves_back and of field_q1_simpl, as the wrapof_ theorems; K48, K38, K10 and K15 as there, K15 OPEN), field_export_behaves_back_on (K13 from a backend simulation at every zero-parameter main, word, table and program, field_terminates_K, field_export_runs_KT at es_inject_compcert and field_export_behaves_back composed; callchain_export_behaves_back_on its instance, every premise but K48, K11 and the simulation discharged at CallChainWrap); $(echo $ske_names | wc -w) theorems of SemKExport.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (es_inject_compcert, wrapof_export_behaves_main, wrapof_export_behaves_narrow, wrapof_export_behaves_back_on, wrapof_export_behaves_back, wrapof_field_ccomp_K, wrapof_field_ccomp_K_nv, wrapof_export_ccomp_K, wrapof_export_ccomp_K_nv, callchain_export_ccomp_K, field_export_behaves_back_on, callchain_export_behaves_back_on, callchain_export_behaves_back, callchain_export_behaves_narrow, callchain_export_behaves_main: and frontend/compiler-statement.txt; assumptions:$ske_counts)"

# compose/SetterMain.v, the Lean run of a translation as
# a real run of the program with the setters it calls internal, with no external SetterContracts
# premise; conditional on setters_internal P cq cq' at the translation cq (P a
# selection of setters that holds at every setter the translation's bridge_check admits).
# runtime_table_out (c1): SemKLean.kt_lean of ContractEntry.runtime_table at
# external_functions_sem meets SetterK's KT_OUT (ContractEntry.runtime_table_allows there),
# from the three records and no setter name in inits; runtime_table_set: KT_SET;
# runtime_premises_es: those premises at once at Satisfiable.ES inits, with
# extcall_properties, every list of initializer names (ContractEntry.setter_not_init), so
# this block is after the Satisfiable block.  setters_internal P (c2): a
# body family that runs as the selected setters and SemK.internalized_K at SetterK.setter_kv P;
# setters_internal_export: at all nine it holds at ccomp-cert's export of Setters.c
# (ExportSetters.prog) and that program with the nine setters external; setters_internal_of
# (c2'): at all nine at setters_of k cq wherever setters_cond k cq (SatisfiableSet.v
# below: true at the export pair).  (c2'') setters_internal_none:
# every program has the empty selection internal in itself; wrapof_adm_no_setter and
# wrapof_setters_internal: at wrapOf's field entry's translation (every word) bridge_check at
# SemKFront.wrapof_field_adm, which admits no setter, setters_internal (fun _ => false) cq cq and
# no volatile global (the witness at the translation).  main_runs_terminates_setters (c3):
# SemKLean.main_runs_terminates_lean then SetterK.stepK_run_terminates at SemKFront.run_inv, a
# step1 run of every cq' with setters_internal P and no volatile global, from an initial state
# to a final state with Lean's word, at every P that holds at every setter the check R admits.
# (c4) contract_runtime_mono and runtime_table_rules: wrapOf's three rules
# at ContractEntry.runtime_table from those at HelperAlloc.record_table;
# wrapof_field_terminates_setters: (c3) at wrapOf's field entry's translation (every word) at
# the empty selection and cq' = cq, from Box FieldRunsOfRules; tone_entry_terminates_setters:
# the same at the tone entry (its check admits no external), from Box ToneEntryRuns, so this
# block is after the ToneEntry block.
# It needs SemKLean.v, SemKFront.v and SetterK.v (above: SetterK's block is after the SemK
# block, this one after the SemKFront block), ExportSetters.v, CheckSetters.v and CheckSetters1.v
# (the HelperSetters blocks), helper-exports and the front end.  Every Theorem, Lemma and
# Corollary is checked in fail mode against compose/trusted-assumptions.txt:
# main_runs_terminates_setters takes the premises es_inject
# external_functions_sem and es_inject inline_assembly_sem (SetterInject.v) in place of
# Events.external_functions_properties, and runtime_premises_es gives es_inject at
# Satisfiable.ES inits.
cd "$root/$work"
cp ../../audit/bridge/compose/SetterMain.v .
smn_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SetterMain.v > log/SetterMain.log 2>&1 ||
  { echo "rocq SetterMain: FAILED (log: $work/log/SetterMain.log)"; tail -30 log/SetterMain.log; exit 1; }
echo "rocq SetterMain: ok, $(tail -1 log/SetterMain.log)"
smn_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SetterMain.v)
for name in runtime_table_set runtime_table_out runtime_premises_es setters_internal_export export_not_volatile setters_internal_of setters_internal_none wrapof_adm_no_setter wrapof_setters_internal main_runs_terminates_setters contract_runtime_mono runtime_table_rules wrapof_field_terminates_setters tone_entry_terminates_setters; do
  case " $(echo $smn_names) " in *" $name "*) ;; *) echo "setters main: no theorem $name in SetterMain.v (found: $(echo $smn_names))"; exit 1 ;; esac
done
smn_counts=""
for name in $smn_names; do
  smn_list=../../audit/bridge/compose/trusted-assumptions.txt
  pa_check fail SetterMain "$name" "SetterMain_$name" 1 "$smn_list" || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $smn_names; do
  smn_counts="$smn_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SetterMain_$name.txt" | tail -1)"
done
includes=$smn_includes0
echo "setters main (the setters a run calls): ok, runtime_table_out, runtime_premises_es, setters_internal_export, setters_internal_of, setters_internal_none, wrapof_setters_internal and main_runs_terminates_setters (the Lean run of every zero-parameter translation at the runtime's table is a step1 run of every cq' with the setters it calls internal and no volatile global, no external SetterContracts premise, conditional on setters_internal P cq cq' at the translation; at wrapOf's field entry the premise holds at cq' = cq, its check admitting no setter; wrapof_field_terminates_setters and tone_entry_terminates_setters: the step1 run at those two translations, the premise discharged there); $(echo $smn_names | wc -w) theorems of SetterMain.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$smn_counts)"

# audit/bridge/compose/SatisfiableSet.v, a concrete instance of the condition of
# SetterMain.setters_internal_of.  k_export: the identifiers of CheckSetters1.setters_export1_ok;
# setters_cond_export: SetterMain.setters_cond k_export SetterMain.export_cq = true, by
# evaluation (export_cq is ccomp-cert's export of Setters.c with the nine setters external);
# setters_of_export_internal: setters_internal (fun _ => true) export_cq (setters_of k_export
# export_cq) (setters_internal_of there); setters_of_export_not_volatile and
# setters_of_export_defs: the constructed program has no volatile global variable and the
# definitions of the export, by evaluation; setters_cond_satisfiable: the three at one program
# and identifiers.  One program, not a translation (a translation has neither lean.h's
# composites nor the setters' callees, so setters_cond is false there).  It needs SetterMain.v
# (the block above), ExportSetters.v and CheckSetters.v (the HelperSetters block),
# helper-exports and the front end.  Every Theorem, Lemma and Corollary of the file is checked
# in fail mode against compose/trusted-assumptions.txt.
cd "$root/$work"
cp ../../audit/bridge/compose/SatisfiableSet.v .
sset_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes SatisfiableSet.v > log/SatisfiableSet.log 2>&1 ||
  { echo "rocq SatisfiableSet: FAILED (log: $work/log/SatisfiableSet.log)"; tail -20 log/SatisfiableSet.log; exit 1; }
echo "rocq SatisfiableSet: ok, $(tail -1 log/SatisfiableSet.log)"
sset_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/SatisfiableSet.v)
for name in setters_cond_export setters_of_export_internal setters_of_export_not_volatile setters_of_export_defs setters_cond_satisfiable; do
  case " $(echo $sset_names) " in *" $name "*) ;; *) echo "satisfiable setters: no theorem $name in SatisfiableSet.v (found: $(echo $sset_names))"; exit 1 ;; esac
done
sset_counts=""
for name in $sset_names; do
  pa_check fail SatisfiableSet "$name" "SatisfiableSet_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $sset_names; do
  sset_counts="$sset_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-SatisfiableSet_$name.txt" | tail -1)"
done
includes=$sset_includes0
echo "satisfiable setters: ok, setters_cond holds at the export pair (setters_cond_export) and setters_internal_of gives the nine setters internal there; $(echo $sset_names | wc -w) theorems of SatisfiableSet.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$sset_counts)"

# The composite extension (CenvExt.v) and the field
# read (FieldWord.v, AllocRead.v), in fail mode (compose/cenv-field.sh; it ends in $root/$work).
cd "$root" || exit 1
. audit/bridge/compose/cenv-field.sh

# The C0 wrappers, must-pass (this block needs nothing above it).
# audit/bridge/frontend/diff-asm.sh emits the C files of audit/bridge/frontend/EmitFiles.lean, the
# adapted lean.h and the C0 wrappers in the include form
# (the emitted file included byte for byte, its main renamed by the
# preprocessor, int main(void) added; the files c4.sh exports and c5.sh checks) into
# build/frontend (and checks the assembly of ccomp and ccomp-cert), then
# audit/bridge/frontend/wrap-run.sh builds each module's C0 wrapper in that include form (byte for
# byte diff-asm.sh's) and in the edited form (a test of wrap-main.py, not checked in), compiles
# each with the installed ccomp, links it with leanc and runs it to the expected exit code.
# The same for every row of CERT's table
# audit/bridge/certify/entries.txt, generated: diff-asm.sh runs audit/bridge/frontend/EmitRows.lean,
# which writes each row's C file build/frontend/c/<S>.c from the bridge module that the certify
# block above wrote (build/bridge/certify/lean, the row's codegen input; S the row's Lean Entry
# constant BridgeCertifyEntry.<S>) and lists it in build/frontend/c/certify-runs.txt, and the
# wrapper <S>Wrap.c is the include form at the row's ENTRY (the static _init_l_ rows are called
# from inside the included file); a row without a C file is listed with its reason in
# certify-missing.txt.  Either script failing fails the gate; the EXIT line is wrap-run.sh's
# exit code.
cd "$root"
mkdir -p build/frontend
c0_start=$(date +%s)
sh audit/bridge/frontend/diff-asm.sh > build/frontend/c0-diff-asm.log 2>&1 ||
  { tail -20 build/frontend/c0-diff-asm.log; echo "C0 wrappers: diff-asm.sh FAILED (log: build/frontend/c0-diff-asm.log)"; exit 1; }
c0_rc=0
sh audit/bridge/frontend/wrap-run.sh > build/frontend/c0-wrap-run.log 2>&1 || c0_rc=$?
grep '^# wrap-run\|: exit ' build/frontend/c0-wrap-run.log || true
echo "wrap-run EXIT $c0_rc"
[ "$c0_rc" -eq 0 ] ||
  { tail -20 build/frontend/c0-wrap-run.log; echo "C0 wrappers: wrap-run.sh FAILED (log: build/frontend/c0-wrap-run.log)"; exit 1; }
# wrap-run.sh links without --allow-multiple-definition and
# checks each link map; audit/bridge/frontend/tests/wrap-run-duplicate.sh checks that a duplicate fails.
c0_dup=$(sh audit/bridge/frontend/tests/wrap-run-duplicate.sh 2>&1) ||
  { echo "$c0_dup"; echo "C0 wrappers: tests/wrap-run-duplicate.sh FAILED"; exit 1; }
echo "$c0_dup" | tail -n 1
echo "C0 wrappers: ok, diff-asm.sh ($(tail -1 build/frontend/c0-diff-asm.log)) and wrap-run.sh ($(grep '^# wrap-run:' build/frontend/c0-wrap-run.log | sed 's/^# //')) in $(( $(date +%s) - c0_start )) s"

# The ABI bridge and the row endpoint files of
# certify's method (i), must-pass. audit/bridge/certify/params/check-asmbridge.sh generates chunks
# 1-7 (functorize.py), ClightAt.v (clightat.py) and each row's files (record-params.py and
# run-row.sh, which compares the row's compilation byte for byte with the pinned export
# build/frontend/asm/pinned/<X>/export that diff-asm.sh wrote in the C0 block above: hence this
# place, after that block, and not beside check-acciter.sh), compiles them with
# params/AsmBridge.v and params/rows/*.v (also params/IterUnfold.v,
# the row's compilation equations in rows/ and params/measure/CountedLoopC.v; one
# set of row files, at the instance Endpoint_M.RowC),
# and checks the Print Assumptions of every theorem of AsmBridge.v (at the instance StockBridge), of
# IterUnfold.v, rows/*.v and measure/*.v (and at each row's AsmBridge instance) with check_assumptions.py in fail mode against trusted-assumptions.txt and
# frontend/compiler-statement.txt, then its two negative controls.  The log starts with the
# repository's HEAD, the CompCert trees with the sha256 of driver/Compiler.v (clightat.py's PIN)
# and LEAN_IMPORT's path and git HEAD.  The rows come from
# params/rowgen.py's table (rowgen.py check), and a row whose program has no pinned export here
# (the row WrapOf: WrapOfWrap.c) takes helper_exports.sh's export from HELPER_EXPORTS.
cd "$root"
mkdir -p build/bridge
HELPER_EXPORTS="$root/build/helper-exports" bash audit/bridge/certify/params/check-asmbridge.sh "$tree" "$root/build/bridge/certify/asmbridge-gate" \
    build/frontend/asm/pinned build/frontend/include > build/bridge/certify-asmbridge.log 2>&1 ||
  { tail -60 build/bridge/certify-asmbridge.log; echo "certify params/AsmBridge.v and params/rows: FAILED (log: build/bridge/certify-asmbridge.log)"; exit 1; }
grep '^asmbridge: \(repository\|TREE\|CERT_TREE\|plugin\|rocq\):' build/bridge/certify-asmbridge.log
tail -1 build/bridge/certify-asmbridge.log
# WrapOf through Make(P), at the AsmBridge set just built
# (compose/wrapof-bridge.sh: ClightBack.v by compose/clightback.py, BackAt.v, WrapOfBridge.v).
. audit/bridge/compose/wrapof-bridge.sh
. audit/bridge/compose/export-tables.sh
# E30 at one P (audit/bridge/certify/params/
# check-at.sh: steps 1-3 at the instance WrapOfBridge(Row).M, rowgen.py at WrapOf and params/at/WrapOfRow.v;
# step 4 at the release row's instance Endpoint_WrapOf.RowC, the one SemK uses: BackRowWrapOf.v
# and params/at/WrapOfRowC.v; every theorem in fail mode against log/trusted-compiled.txt).
. audit/bridge/certify/params/check-at.sh
# SemKAt.v at one backend instance, WrapOfBridge.StockWrapOf.BA
# (compose/semk-at.sh), after check-at.sh (SemKRow.v is semk-rowc.sh's).
. audit/bridge/compose/semk-at.sh
# SemKAt's export theorem at a release row's own instance,
# Make(Row) = Endpoint_<M>.RowC, for each line of compose/semkrowc.txt (compose/semk-rowc.sh:
# BackRow<M>.v by clightback.py gen-at, SemKRowC_<M>.v by semkrowc.py; also SemKRow.v,
# after SemKRowC_WrapOf.v), after semk-at.sh, whose SemKAt.vo it loads, check-at.sh, whose
# BackRowWrapOf.vo and WrapOfRowC.vo it loads at WrapOf, and check-asmbridge.sh, whose rows
# (params/rows/*_<M>.v) it loads.
. audit/bridge/compose/semk-rowc.sh
# K38 at a C model of the runtime's allocator externals
# (compose/alloc-model.sh: clightgen of audit/runtime/alloc-model/alloc_model.c, AllocModel.v).
. audit/bridge/compose/alloc-model.sh
# K13 at ccomp's export with K38 at that model, through
# K47 model_linked_on (compose/semk-row-model.sh: SemKRowModel.v), after alloc-model.sh, whose
# AllocModel.vo it loads with semk-rowc.sh's SemKRowC_WrapOf.vo.
. audit/bridge/compose/semk-row-model.sh
. audit/bridge/compose/alloc-link.sh

# The front end at every row of the entry table, last,
# must-pass (it needs the C0 block above, which wrote build/frontend, and the
# certify block, which wrote build/bridge/certify).  audit/bridge/frontend/c4.sh exports each
# module's C with ccomp-cert (the C0 wrappers in include form, and the wrapper
# <S>Wrap of each certify row with a C file) and checks C4's classes against ours; its bridge is
# the certify block's build/bridge/certify/compose (this bridge's files and the
# certify rows' imports, so each certify row's wrapper is compared against that row's own
# bridge input <function>.codegen.bridge.input, the one certify --bridge exported).  Then
# `audit/bridge/frontend/c5.sh --table` takes the rows (module, function) of two tables, the
# generated audit/bridge/frontend/entries.txt (`c4.py entries`) and CERT's
# audit/bridge/certify/entries.txt, and proves at each row it reaches the row's theorem
# <t>_entry_compiled (one application of FrontendEntry.v's entry_compiled at the row's
# Lean Entry constant and the module's export, every boolean premise computed), in fail mode
# against compose/trusted-assumptions.txt and frontend/compiler-statement.txt; it prints
# one line per row of both tables (covered, uncovered, failed with its first failing check, or
# not reached with the reason) and "covered k of N certify rows".  MUST-PASS rows: every row of
# the generated table (one row, (ToneOfWrap, toneOf)) and every certify row that
# audit/bridge/frontend/certify-must-pass.txt lists (a certify
# row that once passed is added there and must keep passing).  Either script failing fails the
# gate, and so does a must-pass row that fails or is uncovered, a row that is reached and fails
# (must-pass or not), or two rows with one identity.
# Then for each covered row (build/frontend/c5/rows.txt, must-pass or not) this block checks that the C that
# wrap-run.sh compiled and ran (build/frontend/wrap/<S>/<S>Inc.c, wrap-main.py --include's
# output) is byte for byte the C whose export c4.sh compared and the row's theorem is about
# (build/frontend/asm/pinned/<X>/export/<X>.c), and the emitted file it includes too (sha256 of
# each printed), and copies into log/rows/ the row's generated Rocq files
# Entry<id>.v and Compiled<id>.v (the row's check lemmas and its instantiated statement), its PA_
# log (the raw statement by Check, then Print Assumptions), LOC_ file and log, assumptions- file and
# c5.sh's output for the row (a missing PA_ or LOC_ log fails), and runs check_premises.py over
# the PA_ logs.  Last, audit/bridge/frontend/tests/c5-wrong-row.sh: the first certify row at a
# wrong expected int, not must-pass, must fail `c5.sh --table`.
cd "$root"
c45_start=$(date +%s)
c45_bridge=build/bridge/certify/compose
[ -f "$c45_bridge/ShortPath.vo" ] ||
  { echo "front end at every row: no $c45_bridge/ShortPath.vo (the certify block above builds it)"; exit 1; }
c45_rc=0
BRIDGE_BUILD=$c45_bridge sh audit/bridge/frontend/c4.sh > build/frontend/c4-gate.log 2>&1 || c45_rc=$?
grep '^# c4:\|^certify rows: ' build/frontend/c4-gate.log || true
echo "c4.sh EXIT $c45_rc"
[ "$c45_rc" -eq 0 ] ||
  { tail -20 build/frontend/c4-gate.log; echo "front end at every row: c4.sh FAILED (log: build/frontend/c4-gate.log)"; exit 1; }
c45_rc=0
BRIDGE_BUILD=$c45_bridge sh audit/bridge/frontend/c5.sh --table > build/frontend/c5-table-gate.log 2>&1 || c45_rc=$?
grep '^c5 table: \|^# c5 table' build/frontend/c5-table-gate.log | cut -c1-600 || true
echo "c5.sh --table EXIT $c45_rc"
[ "$c45_rc" -eq 0 ] ||
  { tail -20 build/frontend/c5-table-gate.log; echo "front end at every row: c5.sh --table FAILED (log: build/frontend/c5-table-gate.log)"; exit 1; }
[ -s build/frontend/c5/rows.txt ] ||
  { echo "front end at every row: no covered row (build/frontend/c5/rows.txt)"; exit 1; }
c45_rows=0
c45_pa=""
rm -rf "$work/log/rows"
mkdir -p "$work/log/rows"
while read -r c45_m c45_f c45_stem c45_src c45_pa1 c45_pa2; do
  [ -n "$c45_pa1" ] && [ -z "$c45_pa2" ] ||
    { echo "front end at every row: $c45_m $c45_f: rows.txt names no PA_ log or more than one"; exit 1; }
  c45_rows=$((c45_rows + 1))
  for c45_pair in "build/frontend/wrap/$c45_src/${c45_src}Inc.c build/frontend/asm/pinned/$c45_m/export/$c45_m.c" \
      "build/frontend/wrap/$c45_src/$c45_src.c build/frontend/asm/pinned/$c45_m/export/$c45_src.c"; do
    set -- $c45_pair
    [ -f "$1" ] && [ -f "$2" ] && cmp -s "$1" "$2" ||
      { echo "front end at every row: $c45_m $c45_f: $1 is not $2 (or one is missing)"; exit 1; }
    echo "$c45_m $c45_f: sha256 $(sha256sum < "$1" | cut -c1-64) $1, $(sha256sum < "$2" | cut -c1-64) $2: identical"
  done
  for c45_g in "build/frontend/c4/Entry$c45_stem.v" "build/frontend/c4/Compiled$c45_stem.v" "build/frontend/c5/row-$c45_m-${c45_stem#"${c45_m}"_}.out"; do
    [ -s "$c45_g" ] || { echo "front end at every row: $c45_m $c45_f: no $c45_g"; exit 1; }
    cp "$c45_g" "$work/log/rows/"
  done
  for c45_key in $c45_pa1; do
    c45_k=${c45_key#PA_}
    [ -s "build/frontend/c4/PA_$c45_k.log" ] && [ -f "build/frontend/c4/LOC_$c45_k.log" ] ||
      { echo "front end at every row: $c45_m $c45_f: no build/frontend/c4/PA_$c45_k.log or LOC_$c45_k.log"; exit 1; }
    cp "build/frontend/c4/PA_$c45_k.v" "build/frontend/c4/PA_$c45_k.log" "build/frontend/c4/LOC_$c45_k.v" \
      "build/frontend/c4/LOC_$c45_k.log" "build/frontend/c4/assumptions-$c45_k.txt" "$work/log/rows/"
    c45_pa="$c45_pa $work/log/rows/PA_$c45_k.log"
  done
done < build/frontend/c5/rows.txt
# shellcheck disable=SC2086
python3 audit/bridge/scripts/check_premises.py $c45_pa > "$work/log/rows/premises-c5.txt" ||
  { cat "$work/log/rows/premises-c5.txt"; echo "front end at every row: check_premises.py FAILED"; exit 1; }
c45_rc=0
BRIDGE_BUILD=$c45_bridge sh audit/bridge/frontend/tests/c5-wrong-row.sh > build/frontend/c5-wrong-row.log 2>&1 || c45_rc=$?
grep '^c5-wrong-row: ok\|^c5-wrong-row: FAIL' build/frontend/c5-wrong-row.log | cut -c1-600 || true
[ "$c45_rc" -eq 0 ] ||
  { tail -20 build/frontend/c5-wrong-row.log; echo "front end at every row: c5-wrong-row.sh FAILED (log: build/frontend/c5-wrong-row.log)"; exit 1; }
echo "front end at every row: ok, c4.sh ($(grep '^# c4:' build/frontend/c4-gate.log | sed 's/^# //')), c5.sh --table ($(grep '^# c5 table' build/frontend/c5-table-gate.log | sed 's/^# c5 table ([^)]*): //' | cut -c1-500)), $c45_rows rows with the include form compiled by wrap-run.sh identical to the C c4.sh exported, $(echo $c45_pa | wc -w) PA_ logs and the rows' Entry/Compiled files in $work/log/rows, a wrong certify row fails the table, in $(( $(date +%s) - c45_start )) s"
. audit/bridge/certify/params/c4link-block.sh

# Every row of
# certify's table at Asm.semantics through CompCert 3.18's own passes after SimplLocals,
# compose/back-asm.sh (after c4link-block.sh, whose build/bridge/certify/c4link CompareEq_<M>.vo it
# loads): compose/EntryBack.v (entry_back_behaves, entry_back_asm_behaves), ClightBackendSemantics'
# back_iff_clight (K59 = R2 after SimplLocals) and per row BackRow<M>.v (clightback.py gen-at) and
# compose/BackAsm_<M>.v (<tag>_back_asm: the value is the only behaviour of every tp with
# SimplLocals E = OK E2 and back_program E2 = OK tp, PREMISES K59, and Box Runs; <tag>_back_nv:
# SimplLocals' E2, and at W and debug false a forward simulation from Clight.semantics2 E2 to
# asm13); the same at the rows of compose/semkrowc.txt that call the
# runtime (WrapOf, CallChain) in this script's build/compose, with K48 (K38) and the Box premises
# and their non-vacuity lemmas <tag>_k48_nv, <tag>_k38_nv; in fail mode with Print Assumptions.
. audit/bridge/compose/back-asm.sh

# Last: the release record and helper_exports.sh --rows at every row of the certify table,
# compose/certify-rows.sh.
. audit/bridge/compose/certify-rows.sh
