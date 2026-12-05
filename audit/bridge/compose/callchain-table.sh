# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# CallChain's field main at its table and at ccomp's export of CallChainWrap.c, sourced by run.sh at $root right after
# SemKFront.v's block (SemKChain.v, SemKRename.v, SemKMain.v and SemKExport.v read
# Bridge.CallChainImport and Bridge.CallChainTable), with FrontendTable.vo, ExportStage.vo and SemKCallChain.vo (Bridge,
# in $work), the step import ImportStep.vo, BridgeCallChain.olean in $work/lit (run.sh's lit loop,
# whose axioms and closure run.sh checks) and the helper export HelperExports.ExportCallChainWrap
# ($root/build/helper-exports):
#   1. lean of compose/CallChainStep.lean as BridgeCallChainStep in $work/lit: FieldRunsOfRules
#      (TopFieldRunsAt at every runtime with WrapOf's three rules), its proof fieldRunsOfRules from
#      BridgeCallChain.fieldRunsOfRulesOn, and sound : True, which names callChainInput,
#      topFieldMain and FieldRunsOfRules; both with no axiom but Lean's three;
#   2. the import on top of the step (by a delta instead of a step change: every
#      .vo of the step stays as it is): lean4export of BridgeCallChainStep.sound alone, delta.py
#      over $work/out/step.ndjson (STATEMENT True: what the step declares is named, not declared
#      again, and must be the same declaration), the checked replacements of gen_sparse.py (eqs,
#      poly) and roots/lists.sh, split.py into $work/CallChainImport.v, Error Mode Fail;
#   3. the bind: lean4export of BridgeCallChainStep.fieldRunsOfRules alone, and bind_statement.py
#      against the export of sound (the declarations the import reads: the step's, identical by 2,
#      and the delta's): its type is the constant FieldRunsOfRules, the closure of FieldRunsOfRules
#      is the same declaration for declaration, Lean's three axioms only (the imported
#      statement is then a Lean theorem, as BridgeWrapOf.FieldRunsOfRules in run.sh);
#   4. typedef_names.py of ExportCallChainWrap.v and lean.h into $work/NamesCallChainWrap.v;
#   5. rocq compile in fail mode (-test-mode) of CallChainImport.v, NamesCallChainWrap.v and
#      compose/CallChainTable.v;
#   6. Print Assumptions in fail mode against compose/trusted-assumptions.txt of every theorem of
#      CallChainTable.v.
# Uses run.sh's root, work, lean_path, export_bin, time_cmd, ft_includes0, fe_dir and pa_check;
# restores includes to ft_includes0 and the cwd to $root.
cd "$root" || exit 1
cc_out=$root/$work/callchain
mkdir -p "$cc_out/log"
[ -f "$work/lit/BridgeCallChain.olean" ] || { echo "callchain table: $work/lit/BridgeCallChain.olean is missing"; exit 1; }
cp audit/bridge/compose/CallChainStep.lean "$work/lit/BridgeCallChainStep.lean" || exit 1
LEAN_PATH="$lean_path:$work/lit" $time_cmd lean --root="$work/lit" -o "$work/lit/BridgeCallChainStep.olean" \
  "$work/lit/BridgeCallChainStep.lean" > "$work/log/lean-BridgeCallChainStep.log" 2>&1 ||
  { echo "lean BridgeCallChainStep: FAILED"; cat "$work/log/lean-BridgeCallChainStep.log"; exit 1; }
echo "lean BridgeCallChainStep: ok, $(tail -1 "$work/log/lean-BridgeCallChainStep.log")"
for cc_t in fieldRunsOfRules sound; do
  grep -A1 "'BridgeCallChainStep.$cc_t' depends on axioms" "$work/log/lean-BridgeCallChainStep.log" |
    tr -s ' \n' ' ' | grep -q 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' ||
    { echo "lean BridgeCallChainStep: unexpected axioms of $cc_t"; cat "$work/log/lean-BridgeCallChainStep.log"; exit 1; }
done
for cc_t in sound fieldRunsOfRules; do
  LEAN_PATH="$lean_path:$work/lit" $time_cmd "$export_bin" BridgeCallChainStep -- "BridgeCallChainStep.$cc_t" \
    > "$cc_out/$cc_t.ndjson" 2> "$cc_out/log/export-$cc_t.log" ||
    { tail -5 "$cc_out/log/export-$cc_t.log"; echo "callchain table: lean4export of $cc_t FAILED"; exit 1; }
  echo "export BridgeCallChainStep.$cc_t: $(wc -l < "$cc_out/$cc_t.ndjson") lines, $(tail -1 "$cc_out/log/export-$cc_t.log")"
done
python3 audit/bridge/box/delta.py "$cc_out/sound.ndjson" "$work/out/step.ndjson" BridgeCallChainStep.sound True \
  "$cc_out/delta.ndjson" > "$cc_out/log/delta.log" 2>&1 || { cat "$cc_out/log/delta.log"; exit 1; }
echo "callchain import: $(cat "$cc_out/log/delta.log")"
python3 audit/bridge/scripts/bind_statement.py "$cc_out/fieldRunsOfRules.ndjson" "$cc_out/sound.ndjson" \
  BridgeCallChainStep.fieldRunsOfRules BridgeCallChainStep.FieldRunsOfRules > "$cc_out/log/bind.log" 2>&1 ||
  { cat "$cc_out/log/bind.log"; echo "callchain bind: FAILED"; exit 1; }
sed 's/^bind: /bind (CallChain): /' "$cc_out/log/bind.log"
rm -f "$cc_out/fieldRunsOfRules.ndjson"
python3 audit/bridge/scripts/ndjson_names.py "$cc_out/delta.ndjson" | awk '{print $3}' > "$cc_out/log/declared.txt"
cc_eqp=$(python3 audit/bridge/roots/gen_sparse.py eqs "$cc_out/sound.ndjson" "$work" \
  --declared "$cc_out/log/declared.txt" 2> "$cc_out/log/eqs.txt") || { cat "$cc_out/log/eqs.txt"; exit 1; }
cc_rc=0
(set -f; declared=$(cat "$cc_out/log/declared.txt"); . audit/bridge/roots/lists.sh
 poly_export "$cc_out/sound.ndjson" "$work" "$cc_out/log/declared.txt" 2> "$cc_out/log/poly.txt" ||
   { cat "$cc_out/log/poly.txt"; exit 1; }
 has() { echo "$declared" | grep -qxF "$1"; }
 roots_pairs
 # shellcheck disable=SC2086
 python3 audit/bridge/uint/split.py "$cc_out/delta.ndjson" "$work/CallChainImport.v" Fail - $pairs $cc_eqp \
   > "$cc_out/log/at.txt") || cc_rc=$?
[ "$cc_rc" = 0 ] || { cat "$cc_out/log/at.txt"; echo "callchain import: split.py FAILED"; exit 1; }
sed -i '1a Require Import Bridge.ImportStep.' "$work/CallChainImport.v"
cd "$root/$work" || exit 1
python3 ../../audit/bridge/frontend/typedef_names.py "$root/build/helper-exports/ExportCallChainWrap.v" \
    "$root/build/helper-exports/include/lean/lean.h" > NamesCallChainWrap.v 2> log/typedef-names-callchain.txt ||
  { cat log/typedef-names-callchain.txt; echo "typedef_names.py ExportCallChainWrap.v: FAILED"; exit 1; }
cp ../../audit/bridge/compose/CallChainTable.v . || exit 1
includes="$ft_includes0 -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
for cc_f in CallChainImport NamesCallChainWrap CallChainTable; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $cc_f.v > log/$cc_f.log 2>&1 ||
    { echo "rocq $cc_f: FAILED (log: $work/log/$cc_f.log)"; grep -v '^Chars' log/$cc_f.log | tail -30; exit 1; }
  echo "rocq $cc_f: ok, $(tail -1 log/$cc_f.log)"
done
cc_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' CallChainTable.v)
for cc_n in callchain_check_adm callchain_A_rows callchain_table_terminates callchain_x7_word callchain_chain_adm \
    callchain_rename_checks callchain_swap_terminates callchain_chain_adm_K callchain_rename_checks_K; do
  case " $(echo $cc_names) " in *" $cc_n "*) ;; *) echo "callchain table: no theorem $cc_n in CallChainTable.v (found: $(echo $cc_names))"; exit 1 ;; esac
done
for cc_n in $cc_names; do
  pa_check fail CallChainTable "$cc_n" "CallChainTable_$cc_n" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$ft_includes0
echo "callchain table (C: callchain_chain_adm_K and callchain_rename_checks_K at callchain_q1_K, the export with the four helpers external at SemKCallChain.callchain_h): ok, $(echo $cc_names | wc -w) theorems of CallChainTable.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$(for cc_n in $cc_names; do printf ' %s %s' "$cc_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-CallChainTable_$cc_n.txt" | tail -1)"; done))"
cd "$root" || exit 1
