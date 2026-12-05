# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Every certify row at CompCert's own assembly semantics through CompCert 3.18's passes after
# SimplLocals, sourced by run.sh at the repository root right after
# certify/params/c4link-block.sh, with run.sh's root, tree, plugin and time_cmd.  It loads the
# certify block's bridge build/bridge/certify/compose (Bridge: ImportStep, EvalExpr, External,
# ClightBackendSemantics), the C block's build/frontend/c4 (Frontend: FrontendEntry,
# Compare<M>Wrap, Entry<rowid>), the AsmBridge set build/bridge/certify/asmbridge-gate/all
# (LeanCodegenParams: Endpoint_<M>, RowVal_<M>, RowCClight_<M>) and c4link-block.sh's
# build/bridge/certify/c4link (CertLink: CompareEq_<M>); its own files are in
# build/bridge/certify/backasm (CertBack).  BA_BRIDGE, BA_FE, BA_SET, BA_LINK and BA_WORK, when set,
# name other directories of those five (absolute paths).  Step 5 loads run.sh's own world
# instead: build/compose (Bridge), build/compose-frontend (Frontend), build/helper-exports
# (HelperExports) and the AsmBridge set (LeanCodegenParams); its own files are in
# build/bridge/certify/backasm-calls (CertBackCalls); BA_COMPOSE, BA_CFE, BA_HX, BA_KSET (default: the
# set of steps 1-4) and BA_KWORK, when set, name other directories of those five.
#   1. compose/semkrowc.py backasm-check: each compose/BackAsm_<M>.v is semkrowc.py's text for its
#      row of certify's table (audit/bridge/certify/entries.txt, rowgen.py's certify_rows, each row
#      with its recorded line of params/rowgen/rows.txt) or for its line of compose/semkrowc.txt
#      (step 5), and no other BackAsm_*.v exists; the bridge's ClightBackendSemantics.v is
#      audit/compcert/ClightBackendSemantics.v;
#   2. per row, clightback.py gen-at TREE BackRow<M>.v BackRow<M> Endpoint_<M>.Row
#      Endpoint_<M>.RowAB Endpoint_<M> (as semk-rowc.sh: BackAt.v's back_correct_at at the row's
#      AsmBridge instance, module aliases, so BackRow<M>.M is Endpoint_<M>.RowC) and check-at at
#      CERT_TREE; BackAsm_<M>.v applies no backend functor and states exactly <tag>_back_asm and
#      <tag>_back_nv, and EntryBack.v exactly entry_back_behaves and entry_back_asm_behaves;
#   3. rocq compile in fail mode (-test-mode -w -register-all) of compose/EntryBack.v
#      (entry_back_behaves: FrontendEntry.entry_export_behaves after SimplLocals, at every forward
#      simulation from Clight.semantics2 of SimplLocals' output to Asm.semantics tp;
#      entry_back_asm_behaves: at ClightBackendSemantics.back_program E2 = OK tp, PREMISES K59, by
#      ClightBackendSemantics.back_program_correct), then per row BackRow<M>.v and BackAsm_<M>.v
#      (<tag>_back_asm: entry_back_asm_behaves at the row's Entry<rowid> lemmas, every E2 and tp;
#      <tag>_back_nv: SimplLocals computes an E2 from the row's E (no premise), and under the
#      hypotheses W and debug false Make(Row)'s asm13 has a forward simulation from Clight.semantics2
#      E2, from BackRow<M>.back_correct_at, the row's clight_asm_eq and compare_eq_<M>; it gives
#      neither the row's Box nor K59);
#   4. Print Assumptions in fail mode against log/trusted-compiled.txt (compose/trusted-assumptions.txt
#      and frontend/compiler-statement.txt) of EntryBack's two theorems, of the bridge's
#      ClightBackendSemantics.back_iff_clight (at SimplLocals' output K59 is ccomp's equation
#      Compiler.transf_clight_program E = OK tp, PREMISES R2, both ways) and, per row, BackRow<M>'s simpl_locals_eq and back_correct_at and BackAsm_<M>'s two;
#   5. the rows that call the runtime, the lines M of
#      compose/semkrowc.txt (`semkrowc.py backasm-calls`: WrapOf, CallChain), in run.sh's world: its
#      build/compose/ClightBackendSemantics.v is audit/compcert/ClightBackendSemantics.v, every module
#      that a Require line of BackAsm_<M>.v names (Bridge.SemKExport, Bridge.AllocModel,
#      Bridge.BackRow<M>, E30's module, the Box's, HelperExports.<EXPORT>, Frontend's TransportCheck,
#      Endpoint_<M> and RowVal_<M>) has its .vo there, BackAsm_<M>.v applies no backend functor and
#      states exactly <tag>_calls <tag>_back_asm_on <tag>_back_asm <tag>_back_nv <tag>_k48_nv
#      <tag>_k38_nv; rocq compile in fail mode of each (<tag>_calls: the noext check fails at the
#      export; <tag>_back_asm_on: SemKExport's <tag>_export_behaves_back_on at
#      ClightBackendSemantics.back_program_correct, K48, the Box, SimplLocals' equation and K59 its
#      premises; <tag>_back_asm: the same under K38; <tag>_back_nv as at certify's rows, at E30's
#      equation; <tag>_k48_nv, <tag>_k38_nv: a concrete semantics with extcall_properties at every
#      name and signature meets K48, K38) and Print Assumptions of its six as in step 4.
# Scope: every row of certify's table (no external function, noext_b: K55-K58, K48 and K38 do not
# arise) and every line of semkrowc.txt (K48 or K38 a premise; K55-K58 do not arise: the theorems
# are at ccomp's export, not at its link with the allocator model), one Lean program per row, every
# E2 and every tp.  Leaves the cwd at $root.
cd "$root" || exit 1
ba_start=$(date +%s)
ba_bridge=${BA_BRIDGE:-$root/build/bridge/certify/compose}
ba_fe=${BA_FE:-$root/build/frontend/c4}
ba_set=${BA_SET:-$root/build/bridge/certify/asmbridge-gate/all}
ba_link=${BA_LINK:-$root/build/bridge/certify/c4link}
ba_work=${BA_WORK:-$root/build/bridge/certify/backasm}
ba_cert=${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}
ba_py=$root/audit/bridge/compose/semkrowc.py
ba_ca=$root/audit/bridge/scripts/check_assumptions.py
ba_what="certify rows at assembly through CompCert's passes after SimplLocals"
case $ba_work in /|"$root"|"$root/") echo "$ba_what: refusing BA_WORK=$ba_work"; exit 1 ;; esac
ba_plugin=$(cd "$plugin" && pwd -P) || exit 1
ba_tree=$(cd "$tree" && pwd -P) || exit 1
rm -rf "$ba_work"
mkdir -p "$ba_work/log" || exit 1
cat "$root/audit/bridge/compose/trusted-assumptions.txt" "$root/audit/bridge/frontend/compiler-statement.txt" \
  > "$ba_work/log/trusted-compiled.txt" || exit 1
python3 "$ba_py" backasm-check > "$ba_work/log/backasm-check.log" 2>&1 ||
  { cat "$ba_work/log/backasm-check.log"; echo "$ba_what: semkrowc.py backasm-check FAILED"; exit 1; }
ba_rows=$(python3 "$ba_py" backasm-rows) || exit 1
cmp -s "$root/audit/compcert/ClightBackendSemantics.v" "$ba_bridge/ClightBackendSemantics.v" ||
  { echo "$ba_what: $ba_bridge/ClightBackendSemantics.v is not audit/compcert/ClightBackendSemantics.v"; exit 1; }
for ba_v in "$ba_bridge/ImportStep.vo" "$ba_bridge/EvalExpr.vo" "$ba_bridge/External.vo" \
    "$ba_bridge/ClightBackendSemantics.vo" "$ba_fe/FrontendEntry.vo"; do
  [ -f "$ba_v" ] || { echo "$ba_what: $ba_v is missing"; exit 1; }
done
ba_inc="-Q $ba_plugin/src LeanImport -I $ba_plugin/src"
for ba_d in lib common x86_64 x86 backend cfrontend driver cparser export; do ba_inc="$ba_inc -R $ba_tree/$ba_d compcert.$ba_d"; done
ba_inc="$ba_inc -R $ba_tree/flocq Flocq -R $ba_tree/MenhirLib MenhirLib -R $ba_bridge Bridge -R $ba_set LeanCodegenParams"
ba_inc="$ba_inc -R $ba_fe Frontend -R $ba_link CertLink -R $ba_work CertBack"
ba_fun='(BackAt\.BackAt|ClightBack\.ClightBack|AsmBridge\.AsmBridge|WrapOfBridge\.WrapOfBridge|CompCertP7\.Make|SemKAt\.SemKAt) '
cp "$root/audit/bridge/compose/EntryBack.v" "$ba_work/" || exit 1
ba_have=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' "$ba_work/EntryBack.v" | tr '\n' ' ' | sed 's/ $//')
[ "$ba_have" = "entry_back_behaves entry_back_asm_behaves" ] ||
  { echo "$ba_what: the theorems of EntryBack.v ($ba_have) are not entry_back_behaves entry_back_asm_behaves"; exit 1; }
ba_files="EntryBack"
ba_names="EntryBack:entry_back_behaves EntryBack:entry_back_asm_behaves"
# ClightBackendSemantics.v's theorem (in EntryBack.v before), at the bridge's prefix Bridge
ba_bnames="ClightBackendSemantics:back_iff_clight"
for ba_m in $ba_rows; do
  for ba_v in "$ba_set/Endpoint_$ba_m.vo" "$ba_set/RowVal_$ba_m.vo" "$ba_set/RowCClight_$ba_m.vo" \
      "$ba_link/CompareEq_$ba_m.vo" "$ba_fe/Compare${ba_m}Wrap.vo"; do
    [ -f "$ba_v" ] || { echo "$ba_what: row $ba_m: $ba_v is missing"; exit 1; }
  done
  ba_src=$root/audit/bridge/compose/BackAsm_$ba_m.v
  ba_entry=$(sed -n "s/^From Frontend Require FrontendEntry Compare${ba_m}Wrap \(Entry[A-Za-z0-9_]*\)\.\$/\1/p" "$ba_src")
  [ -n "$ba_entry" ] && [ -f "$ba_fe/$ba_entry.vo" ] ||
    { echo "$ba_what: row $ba_m: BackAsm_$ba_m.v requires no Entry<rowid> of $ba_fe (${ba_entry:-none})"; exit 1; }
  ba_args="BackRow$ba_m Endpoint_$ba_m.Row Endpoint_$ba_m.RowAB Endpoint_$ba_m"
  # shellcheck disable=SC2086
  (cd "$ba_work" && python3 "$root/audit/bridge/compose/clightback.py" gen-at "$ba_tree" "BackRow$ba_m.v" $ba_args &&
    python3 "$root/audit/bridge/compose/clightback.py" check-at "$ba_cert" "BackRow$ba_m.v" $ba_args) > "$ba_work/log/clightback-at-$ba_m.log" 2>&1 ||
    { cat "$ba_work/log/clightback-at-$ba_m.log"; echo "$ba_what: row $ba_m: clightback.py gen-at BackRow$ba_m FAILED"; exit 1; }
  cp "$ba_src" "$ba_work/" || exit 1
  # (grep -c exits 1 at the expected count 0: `|| true`, or run.sh's set -e would stop run.sh here)
  ba_apps=$(grep -cE "$ba_fun" "$ba_work/BackAsm_$ba_m.v" || true)
  ba_have=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' "$ba_work/BackAsm_$ba_m.v" | tr '\n' ' ' | sed 's/ $//')
  ba_tag=${ba_have%%_back_asm *}
  [ "$ba_apps" -eq 0 ] && [ "$ba_have" = "${ba_tag}_back_asm ${ba_tag}_back_nv" ] ||
    { echo "$ba_what: row $ba_m: BackAsm_$ba_m.v has $ba_apps backend functor applications (expected 0) or theorems $ba_have (expected <tag>_back_asm <tag>_back_nv)"; exit 1; }
  ba_files="$ba_files BackRow$ba_m BackAsm_$ba_m"
  ba_names="$ba_names BackRow$ba_m:BackRow$ba_m.simpl_locals_eq BackRow$ba_m:BackRow$ba_m.back_correct_at"
  ba_names="$ba_names BackAsm_$ba_m:${ba_tag}_back_asm BackAsm_$ba_m:${ba_tag}_back_nv"
done
cd "$ba_work" || exit 1
for ba_f in $ba_files; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $ba_inc "$ba_f.v" > "log/$ba_f.log" 2>&1 ||
    { echo "rocq $ba_f: FAILED (log: $ba_work/log/$ba_f.log)"; tail -30 "log/$ba_f.log"; exit 1; }
  echo "$ba_f $(tail -1 "log/$ba_f.log")" >> log/compile-times.txt
done
# Print Assumptions of MOD:NAME ($2 ...) at the logical prefix $1, in the cwd, with $ba_inc
ba_pa() {
ba_pfx=$1; shift
for ba_k in "$@"; do
  ba_mod=${ba_k%%:*} ba_n=${ba_k#*:} ba_key=$(echo "$ba_k" | tr ':.' '__')
  printf 'Require %s.%s.\nCheck %s.%s.%s.\nPrint Assumptions %s.%s.%s.\n' \
    "$ba_pfx" "$ba_mod" "$ba_pfx" "$ba_mod" "$ba_n" "$ba_pfx" "$ba_mod" "$ba_n" > "PA_$ba_key.v" || exit 1
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $ba_inc "PA_$ba_key.v" > "log/PA_$ba_key.log" 2>&1 ||
    { echo "rocq PA_$ba_key: FAILED"; cat "log/PA_$ba_key.log"; exit 1; }
  python3 "$ba_ca" --locate-queries log/trusted-compiled.txt "log/PA_$ba_key.log" "$ba_mod" > "log/LOC_$ba_key.in" ||
    { echo "$ba_what: check_assumptions.py --locate-queries FAILED at $ba_mod.$ba_n"; exit 1; }
  sed "1s/.*/Require $ba_pfx.$ba_mod./" "log/LOC_$ba_key.in" > "LOC_$ba_key.v" || exit 1
  : > "log/LOC_$ba_key.log"
  if grep -q '^Locate ' "LOC_$ba_key.v"; then
    # shellcheck disable=SC2086
    rocq compile -test-mode -w -register-all $ba_inc "LOC_$ba_key.v" > "log/LOC_$ba_key.log" 2>&1 ||
      { echo "rocq LOC_$ba_key: FAILED"; cat "log/LOC_$ba_key.log"; exit 1; }
  fi
  python3 "$ba_ca" log/trusted-compiled.txt "log/PA_$ba_key.log" fail "log/LOC_$ba_key.log" > "log/assumptions-$ba_key.txt" ||
    { cat "log/assumptions-$ba_key.txt"; echo "$ba_what: assumption check FAILED at $ba_mod.$ba_n"; exit 1; }
done
}
# the assumption counts of MOD:NAME ($@) in the cwd's log/assumptions-*.txt
ba_counts() {
  for ba_k in "$@"; do printf ' %s %s' "${ba_k#*:}" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-$(echo "$ba_k" | tr ':.' '__').txt" | tail -1)"; done
}
# shellcheck disable=SC2086
ba_pa CertBack $ba_names
# shellcheck disable=SC2086
ba_pa Bridge $ba_bnames
ba_ok="$(echo $ba_rows | wc -w) rows of certify's table ($ba_rows): semkrowc.py backasm-check, ClightBackendSemantics.v of the tree, clightback.py gen-at BackRow<M> at Endpoint_<M>.RowAB (check-at at CERT_TREE), $(echo $ba_files | wc -w) files in fail mode (EntryBack.v, BackRow<M>.v, BackAsm_<M>.v; 0 backend functor applications in BackAsm_<M>.v; <tag>_back_asm: the row's Lean value is the only behaviour of every tp with SimplLocals E = OK E2 and ClightBackendSemantics.back_program E2 = OK tp (K59), Box Runs the row's other premise; <tag>_back_nv: SimplLocals computes an E2 from the row's E, and under the hypotheses W and debug false Make(Row)'s asm13 has a forward simulation from Clight.semantics2 E2, neither the Box nor K59), $(echo $ba_names $ba_bnames | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (EntryBack's, BackRow<M>'s, BackAsm_<M>'s and ClightBackendSemantics.back_iff_clight: at SimplLocals' output K59 is R2, Compiler.transf_clight_program E = OK tp, both ways; assumptions:$(ba_counts $ba_names $ba_bnames))"
# 5. the lines of compose/semkrowc.txt (the rows that call the runtime) in run.sh's world
cd "$root" || exit 1
ba_calls=$(python3 "$ba_py" backasm-calls) || exit 1
ba_compose=${BA_COMPOSE:-$root/build/compose}
ba_cfe=${BA_CFE:-$root/build/compose-frontend}
ba_hx=${BA_HX:-$root/build/helper-exports}
ba_kset=${BA_KSET:-$ba_set}
ba_kwork=${BA_KWORK:-$root/build/bridge/certify/backasm-calls}
case $ba_kwork in /|"$root"|"$root/"|"$ba_work"|"$ba_compose"|"$ba_kset") echo "$ba_what: refusing BA_KWORK=$ba_kwork"; exit 1 ;; esac
rm -rf "$ba_kwork"
mkdir -p "$ba_kwork/log" || exit 1
cp "$ba_work/log/trusted-compiled.txt" "$ba_kwork/log/" || exit 1
cmp -s "$root/audit/compcert/ClightBackendSemantics.v" "$ba_compose/ClightBackendSemantics.v" ||
  { echo "$ba_what: $ba_compose/ClightBackendSemantics.v is not audit/compcert/ClightBackendSemantics.v"; exit 1; }
ba_inc="-Q $ba_plugin/src LeanImport -I $ba_plugin/src"
for ba_d in lib common x86_64 x86 backend cfrontend driver cparser export; do ba_inc="$ba_inc -R $ba_tree/$ba_d compcert.$ba_d"; done
ba_inc="$ba_inc -R $ba_tree/flocq Flocq -R $ba_tree/MenhirLib MenhirLib -R $ba_compose Bridge -R $ba_cfe Frontend"
ba_inc="$ba_inc -R $ba_hx HelperExports -R $ba_kset LeanCodegenParams -R $ba_kwork CertBackCalls"
ba_kfiles=""
ba_knames=""
for ba_m in $ba_calls; do
  ba_src=$root/audit/bridge/compose/BackAsm_$ba_m.v
  cp "$ba_src" "$ba_kwork/" || exit 1
  # every module a Require line names: Bridge.X and HelperExports.X, and the words after
  # `From Frontend Require` and `From LeanCodegenParams Require`
  ba_req=$(grep -E '^(From [A-Za-z]+ )?Require ' "$ba_src" | grep -oE '(Bridge|HelperExports)\.[A-Za-z0-9_]+' | sort -u)
  ba_req="$ba_req $(sed -n 's/^From Frontend Require \(.*\)\.$/\1/p' "$ba_src" | tr ' ' '\n' | sed 's/^/Frontend./')"
  ba_req="$ba_req $(sed -n 's/^From LeanCodegenParams Require \(.*\)\.$/\1/p' "$ba_src" | tr ' ' '\n' | sed 's/^/LeanCodegenParams./')"
  for ba_q in $ba_req; do
    case $ba_q in
      Bridge.*) ba_v=$ba_compose/${ba_q#Bridge.}.vo ;;
      HelperExports.*) ba_v=$ba_hx/${ba_q#HelperExports.}.vo ;;
      Frontend.*) ba_v=$ba_cfe/${ba_q#Frontend.}.vo ;;
      *) ba_v=$ba_kset/${ba_q#LeanCodegenParams.}.vo ;;
    esac
    [ -f "$ba_v" ] || { echo "$ba_what: semkrowc.txt row $ba_m: $ba_v ($ba_q) is missing"; exit 1; }
  done
  for ba_q in Bridge.SemKExport Bridge.AllocModel "Bridge.BackRow$ba_m" Frontend.TransportCheck; do
    echo " $ba_req " | tr '\n' ' ' | grep -q " $ba_q " ||
      { echo "$ba_what: semkrowc.txt row $ba_m: BackAsm_$ba_m.v requires no $ba_q"; exit 1; }
  done
  # (grep -c exits 1 at the expected count 0: `|| true`, or run.sh's set -e would stop run.sh here)
  ba_apps=$(grep -cE "$ba_fun" "$ba_kwork/BackAsm_$ba_m.v" || true)
  ba_have=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z_][A-Za-z0-9_]*\).*/\2/p' "$ba_kwork/BackAsm_$ba_m.v" | tr '\n' ' ' | sed 's/ $//')
  ba_tag=${ba_have%%_calls *}
  ba_want="${ba_tag}_calls ${ba_tag}_back_asm_on ${ba_tag}_back_asm ${ba_tag}_back_nv ${ba_tag}_k48_nv ${ba_tag}_k38_nv"
  [ "$ba_apps" -eq 0 ] && [ "$ba_have" = "$ba_want" ] ||
    { echo "$ba_what: semkrowc.txt row $ba_m: BackAsm_$ba_m.v has $ba_apps backend functor applications (expected 0) or theorems $ba_have (expected <tag>_calls <tag>_back_asm_on <tag>_back_asm <tag>_back_nv <tag>_k48_nv <tag>_k38_nv)"; exit 1; }
  ba_kfiles="$ba_kfiles BackAsm_$ba_m"
  for ba_n in $ba_want; do ba_knames="$ba_knames BackAsm_$ba_m:$ba_n"; done
done
cd "$ba_kwork" || exit 1
for ba_f in $ba_kfiles; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $ba_inc "$ba_f.v" > "log/$ba_f.log" 2>&1 ||
    { echo "rocq $ba_f: FAILED (log: $ba_kwork/log/$ba_f.log)"; tail -30 "log/$ba_f.log"; exit 1; }
  echo "$ba_f $(tail -1 "log/$ba_f.log")" >> log/compile-times.txt
done
# shellcheck disable=SC2086
ba_pa CertBackCalls $ba_knames
echo "$ba_what: ok, $ba_ok; and $(echo $ba_calls | wc -w) rows of compose/semkrowc.txt that call the runtime ($ba_calls) in run.sh's world ($ba_compose: its ClightBackendSemantics.v the tree's), $(echo $ba_kfiles | wc -w) files BackAsm_<M>.v in fail mode (0 backend functor applications; <tag>_calls: the noext check fails at the export; <tag>_back_asm_on: the value is the only behaviour of every tp with SimplLocals at the export = OK E2 and back_program E2 = OK tp (K59), K48 and the Box the other premises; <tag>_back_asm: the same under K38; <tag>_back_nv as at certify's rows; <tag>_k48_nv, <tag>_k38_nv: a concrete semantics with extcall_properties at every name and signature meets K48, K38), $(echo $ba_knames | wc -w) theorems with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(ba_counts $ba_knames)), in $(( $(date +%s) - ba_start )) s"
cd "$root" || exit 1
