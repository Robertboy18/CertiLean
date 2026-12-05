#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# C5 (audit/bridge/frontend/README.md, section C5), after diff-asm.sh and c4.sh:
#
#   audit/bridge/frontend/c5.sh --table [FILE]   every row of the entry table, in fail mode
#   audit/bridge/frontend/c5.sh X F              the row (X, F) of the entry table
#   C5_MODULE=M audit/bridge/frontend/c5.sh X F  the row (M, F) of CERT's table, at its wrapper X
#   audit/bridge/frontend/c5.sh [X]              module X (default EmptyByte): diagnostics, no theorem
#
# The entry table is FILE (a test table), else the rows of two tables: the generated table
# audit/bridge/frontend/entries.txt, which `c4.py entries` generates from the run lines of
# wrap-run.sh and the BridgeGeneralEntry.Entry definitions of compose/*EntryStatement.lean (its
# rows are must-pass), and CERT's audit/bridge/certify/entries.txt when it exists (the rows that
# certify certifies; a row is must-pass when audit/bridge/frontend/certify-must-pass.txt lists
# its module and function: a row that once passed must keep passing; C5_CERTIFY_TABLE and
# C5_MUST_LIST name other files of these two forms, for the tests).  A row is a line `<Module> <function> <Lean Entry constant> <ENTRY C expression> <expected int>`
# (ENTRY `-`: the wrapper runs the emitted main; constant `-`: none, the row is uncovered); a
# line that starts with # is a comment.  A row's identity is (Module, function): its generated
# files are build/frontend/c4/{Entry,Compiled,Noext}<Module>_<F>.v (<F>: the
# function with every character but letters, digits and _ replaced by _) with their PA_ and LOC_
# files, and its output (in --table mode) build/frontend/c5/row-<Module>-<F>.out.  A row of
# CERT's table is checked at its wrapper module <S>Wrap, <S> the last
# component of its Lean Entry constant BridgeCertifyEntry.<S>: its C file build/frontend/c/<S>.c
# is the one EmitRows.lean writes from certify's recording for the row (diff-asm.sh), its
# include form <S>Wrap.c the one diff-asm.sh writes at the row's ENTRY, and c4.sh compares that
# wrapper's export against the row's own bridge input; its files are keyed by <S>Wrap in place
# of <Module>.
#
# 1. Every mode: the identity of the emitted bytes, the front-end export and the program
#    compiled:
#    emitted   build/frontend/c/X.c is byte for byte the X.c of the three runs of diff-asm.sh
#              (build/frontend/asm/pinned/X/{stock,cert,export}/X.c), and each file F that X.c
#              includes with #include "F" is build/frontend/c/F byte for byte in each of the
#              three directories;
#    export    build/frontend/c4/ExportX.v, the export that c4.sh compared with ours, is
#              pinned/X/export/X.v, which the ccomp-cert run of export/X.s wrote
#              (-export-clight X.v X.c -o X.s);
#    compiled  pinned/X/cert/X.s is pinned/X/stock/X.s (the installed ccomp's assembly), and
#              pinned/X/export/X.s is stock/X.s except the line "# Command line:", which is
#              stock's with "-export-clight X.v" before "X.c";
#    and the sha256 of the emitted C, the export and the assembly.  Then compose/FrontendEntry.v
#    (the front-end theorem at every tier-1 entry, an entry whose run calls no external and no
#    builtin, and every three programs) and the files it and the
#    generated files need (rocq/Inject.v, Transport.v, TransportCheck.v, Main.v) are compiled
#    beside c4.sh's .vo files in build/frontend/c4 (--table compiles them once for all its
#    rows): the Print Assumptions of Inject.v, TransportCheck.v and Main.v in fail mode against
#    compose/trusted-assumptions.txt, and FrontendEntry's entry_export_behaves (against that
#    list) and entry_compiled (against it and frontend/compiler-statement.txt) each by a
#    PA_FrontendEntry_<name>.v and LOC_ file as in 2 below.
# 2. A row (X, F), X a C0 wrapper <S>Wrap: the include form that `wrap-main.py --include` writes
#    from build/frontend/c/<S>.c and the row's ENTRY under diff-asm.sh's pinned flags is
#    build/frontend/c/X.c byte for byte (diff-asm.sh's wrapper, the file it exported and that
#    wrap-run.sh compiles and runs).  The generated Entry<X>_<F>.v, at the row's Lean Entry
#    constant e and X's export (E, E_all, E_rn and the renaming rn_pairs of c4's CompareX.v),
#    proves each boolean premise of FrontendEntry.entry_compiled by computation (all
#    kernel-checked):
#      <t>_entry_check  EntryCheck.entry_check at e (no external function admitted), by lazy;
#      <t>_chain        FrontendEntry.entry_chain_b e E_all: TransportCheck's entry chain from
#                       e's entry program to E_all and MainCheck.main_call_b, by lazy short of
#                       the UInt64 constants, Memory.uint64_ofNat_match, a binary rewrite of
#                       each Lean numeral there (bin_lits) and vm_compute;
#      <t>_tags         Tags.check_tags rn_pairs E_all E_rn, by vm_compute;
#      <t>_rn           Globals.check_rn rn_pairs E_rn E, by vm_compute;
#      <t>_noext        Inject.side_b E_rn E_rn && TransportCheck.noext_b E_rn, by vm_compute;
#      <t>_word         e's word is the row's expected int (Integers.Int.repr of the signed value, in
#                       parentheses when negative: audit/bridge/certify/expected.py), by lazy,
#                       Memory.uint32_ofNat_match and vm_compute (at a negative value after a rewrite
#                       with Int.eqm_samerepr to the unsigned word);
#    and <t>_main_void (main of type int(void) in the chain's last program and in E_all, by
#    lazy: a check, no premise of the theorem).  Compiled<X>_<F>.v proves the row's theorem
#    <t>_entry_compiled, one application of FrontendEntry.entry_compiled: for every
#    tp with Compiler.transf_clight_program E = OK tp, tp terminates with E0 and the expected
#    int and has no other behaviour, given Entry.Runs e (proved in Lean, imported); CompCert's
#    simulation and determinacy come from CompCert's own proofs inside entry_compiled.  <t> is
#    <x>_<F> (<x>: X with its first letter in lower case).  The theorem gets
#    PA_Compiled<X>_<F>_<t>_entry_compiled.v (its Check, the raw statement, and its Print
#    Assumptions; compose/run.sh copies the logs into its log directory) and LOC_ (the import
#    flags Located), checked in fail mode against compose/trusted-assumptions.txt and
#    audit/bridge/frontend/compiler-statement.txt together (CompCert's Parameters, which
#    transf_clight_program reads, and the three axioms of CompCert's proofs).  `c4.py entry`
#    lists the identifiers reachable from the entry program's main and what proves each;
#    Noext<X>_<F>.v which of
#    E_rn's make noext_b false (diagnostic).  The row exits 0 only if all of it passes; a row
#    whose Lean Entry constant is `-` exits 1 (uncovered).
# 3. --table: checks that audit/bridge/frontend/entries.txt is `c4.py entries`'s output (a FILE
#    is a test table, not checked against it) and that certify-must-pass.txt names rows of
#    CERT's table.  Then it prints one line per row, must-pass or not: covered, with its
#    theorem and its assumption count; uncovered; failed, with the first failing check; or,
#    for a row whose module c4.sh did not compare (no build/frontend/c/<M>.c and
#    build/frontend/c4/Compare<M>.vo; <M> = <S>Wrap for a certify row), "not reached" with that
#    reason (for a certify row without a C file, EmitRows.lean's reason from
#    build/frontend/c/certify-missing.txt) (c5.sh runs at every other row); and one line per
#    comment `# XWrap: no row ...` of the generated table.  A row that is reached and fails
#    fails the table whether or not it is must-pass (a failed
#    <t>_word check is a gate failure).  It writes
#    build/frontend/c5/rows.txt (per covered row: module, function, file stem, emitted file and
#    the PA_ key of its theorem) and exits 1 unless there is a row, every row has five
#    fields or more, no two rows of the two tables have one identity (module, function), and
#    every must-pass row is covered, and no reached row fails.  The last line counts the covered
#    certify rows ("covered k of N certify rows", with how many of the N are nullary character
#    constants) and names those covered but not yet listed as must-pass.  The rows
#    run in C5_JOBS worker processes (default 4, at most 8; the rows of one module X
#    in one worker, in table order), and the lines are printed in table order once all have
#    ended, the same for every C5_JOBS.
# 4. Module mode X (diagnostics, no theorem about the export): the checks of 1, then the
#    generated InjectX.v (Inject.referenced on ours and on E_all, whether ours and the export
#    define their main, Main.main_void_b on ours and on E_all), MainX.v (<x>_vacuous:
#    Main.main_vacuous at E_all, when E_all's main is not int(void)) and `c4.py c5` (each class
#    of c4 with the theorem whose checker is true on it, the premise it leaves, or
#    "unproved").  It exits 1 when a check of 1 fails, a file does not compile, a class is
#    unproved, or ours or the export has no main of type int(void).
#
# 5. C5_ADM=1 (L5): a row whose E_rn reaches an external function or a
#    builtin from its main (Noext<X>_<F>.v, compiled first in this mode: TransportCheck.noext_b
#    E_rn false) is generated at the row's table of admitted externals: Entry<X>_<F>.v defines
#    adm, TransportCheck.reach_ext E_rn (every external and builtin reachable from E_rn's main,
#    by vm_compute), and proves <t>_entry_check (FrontendEntry.entry_check_adm_b adm), <t>_chain
#    (FrontendEntry.entry_chain_adm_b adm: TransportCheck.chain_adm_b and
#    MainCheck.main_call_adm_b at adm) and <t>_noext (Inject.side_b and TransportCheck.adm_ext_b
#    adm), and <t>_entry_compiled is one application of FrontendEntry.entry_compiled_at at adm,
#    every list rows, with three more premises over CompCert's external_functions_sem: rows
#    meets Transport.row_ok at every pair of programs, adm is included in the externals of rows,
#    and Globals.ext_rename_at at the renaming of rn_pairs and the externals of adm
#    (FrontendTable.big_nat_satisfiable: one semantics with extcall_properties meets them at
#    the table of lean_big_usize_to_nat).  compile_common also checks entry_compiled_at.  A row
#    whose noext_b holds, and every row without C5_ADM=1, is generated as in 2, byte for byte.
# 6. C5_APPROVED=1, the approved table: compile_common also compiles
#    compose/CtorStore.v (the row of lean_ctor_set) and compose/FrontendApproved.v (the one table
#    of approved externals, FrontendApproved.approved, and the rows' tables generated from it)
#    after FrontendEntry.v, as Frontend.CtorStore and Frontend.FrontendApproved, and checks
#    FrontendApproved.entry_approved_compiled (FrontendEntry.entry_compiled_at at the approved
#    table, its one external premise FrontendEntry.table_ok approved) and
#    FrontendApproved.approved_independent (that premise is not decided by CompCert's axiom
#    external_functions_properties) in fail mode, so that a row file can use the approved table
#    at a real row.  The copy of FrontendApproved.v compiled here differs from the file in one
#    line: "From Bridge Require FrontendEntry CtorStore Satisfiable." reads "From Frontend Require
#    FrontendEntry CtorStore Satisfiable." (this world has Bridge.FrontendEntry too, in
#    BRIDGE_BUILD, compiled against the compose's front end; a short-name Require of it is an
#    error).  compose/Satisfiable.v, the one copy of the external-semantics rows
#    (ext_sem, row_at, rename_at, table_ok_at and their _use lemmas) that FrontendApproved.v and
#    FrontendTable.v use, is compiled before FrontendApproved.v as Frontend.Satisfiable; its copy
#    here differs from the file in its four lines that name Bridge.Satisfiable or
#    Bridge.FrontendEntry, which name Frontend.Satisfiable and Frontend.FrontendEntry.  Without
#    C5_APPROVED=1 compile_common compiles none of CtorStore.v, Satisfiable.v and FrontendApproved.v.
#
# OCAMLPATH, LEAN_IMPORT, COMPCERT_TREE, BRIDGE_BUILD and C5_JOBS as for c4.sh.
set -eu
if [ "${1-}" = --table ] && [ -n "${2-}" ]; then
  [ -f "$2" ] || { echo "c5 table: no file $2"; exit 1; }
  table=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); table_kind=file
fi
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
if [ -n "${table-}" ]; then :
elif [ -n "${C5_TABLE-}" ]; then table=$C5_TABLE; table_kind=file
else table=audit/bridge/frontend/entries.txt; table_kind=both
fi
[ -f "$table" ] || { echo "c5: no table $table"; exit 1; }
certify_table=${C5_CERTIFY_TABLE:-audit/bridge/certify/entries.txt}
must_list=${C5_MUST_LIST:-audit/bridge/frontend/certify-must-pass.txt}
mkdir -p build/frontend/c5
work=build/frontend/c4
emitted=build/frontend/c
ccomp=${CCOMP:?set CCOMP to the ccomp binary of an installed CompCert 3.18}
wflags="-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $root/build/frontend/include"

rocq_setup() {
  plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
  tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
  bridge=$(cd "${BRIDGE_BUILD:-build/compose}" && pwd)
  [ -f "$bridge/ShortPath.vo" ] || { echo "$p: FAIL: no $bridge/ShortPath.vo (run compose/run.sh)"; exit 1; }
  for rs_f in Temps Tags Globals LeanSim InjectCall FrontendCompare; do
    [ -f "$work/$rs_f.vo" ] || { echo "$p: FAIL: no $work/$rs_f.vo (run c4.sh)"; exit 1; }
  done
  includes="-Q $plugin/src LeanImport -I $plugin/src -R $bridge Bridge -R . Frontend"
  for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
    includes="$includes -R $tree/$dir compcert.$dir"
  done
  includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
  # written to a file of this process and renamed (atomic): rows that run beside each other read it
  cat "$work/trusted.txt" audit/bridge/frontend/compiler-statement.txt > "$work/trusted-compiled.txt.$$"
  mv -f "$work/trusted-compiled.txt.$$" "$work/trusted-compiled.txt"
}

compile_row() {  # compile_row FILE
  # shellcheck disable=SC2086
  if (cd "$work" && rocq compile -w -all $includes "$1.v") > "$work/$1.out" 2>&1; then echo "$p: $1.v: compiled"; return 0; fi
  echo "$p: FAIL: $1.v does not compile (see $work/$1.out)"; tail -5 "$work/$1.out"; return 1
}
pa_row() {  # pa_row FILE NAME LIST: the raw statement and assumptions of Frontend.FILE.NAME, in fail mode against LIST
  key=${1}_$2
  printf 'Require Frontend.%s.\nCheck Frontend.%s.%s.\nPrint Assumptions Frontend.%s.%s.\n' "$1" "$1" "$2" "$1" "$2" > "$work/PA_$key.v"
  # shellcheck disable=SC2086
  (cd "$work" && rocq compile -w -all $includes "PA_$key.v") > "$work/PA_$key.log" 2>&1 ||
    { echo "$p: FAIL: PA_$key.v does not compile (see $work/PA_$key.log)"; return 1; }
  grep -Eq "^([A-Za-z0-9_]+\.)*$2( :.*)?$" "$work/PA_$key.log" || { echo "$p: FAIL: PA_$key.log has no statement of $2"; return 1; }
  python3 audit/bridge/scripts/check_assumptions.py --locate-queries "$3" "$work/PA_$key.log" ImportStep |
    sed "1s/.*/Require Frontend.$1./" > "$work/LOC_$key.v"
  : > "$work/LOC_$key.log"
  if grep -q '^Locate ' "$work/LOC_$key.v"; then
    # shellcheck disable=SC2086
    (cd "$work" && rocq compile -w -all $includes "LOC_$key.v") > "$work/LOC_$key.log" 2>&1 ||
      { echo "$p: FAIL: LOC_$key.v does not compile (see $work/LOC_$key.log)"; return 1; }
  fi
  python3 audit/bridge/scripts/check_assumptions.py "$3" "$work/PA_$key.log" fail "$work/LOC_$key.log" > "$work/assumptions-$key.txt" ||
    { cat "$work/assumptions-$key.txt"; echo "$p: FAIL: $2 assumes more than $3"; return 1; }
  echo "$p: $2: $(head -1 "$work/assumptions-$key.txt" | sed 's/^[^:]*: //')"
}
# compose/FrontendEntry.v and the files it and the generated files need, in fail mode.
# Transport.v has no Print Assumptions (TransportCheck.v prints those of its corollaries).
# CtorStore.v, Satisfiable.v and FrontendApproved.v (C5_APPROVED=1,
# 6 above) have none either: pa_row checks FrontendApproved's two theorems below.
common_files="Inject Transport TransportCheck Main FrontendEntry"
[ "${C5_APPROVED-}" = 1 ] && common_files="$common_files CtorStore Satisfiable FrontendApproved"
compile_common() {
  cp audit/bridge/frontend/rocq/Main.v audit/bridge/compose/FrontendEntry.v audit/bridge/frontend/rocq/Inject.v \
    audit/bridge/frontend/rocq/Transport.v audit/bridge/frontend/rocq/TransportCheck.v \
    audit/bridge/compose/CtorStore.v audit/bridge/compose/Satisfiable.v audit/bridge/compose/FrontendApproved.v "$work/"
  cc_fail=0
  if [ "${C5_APPROVED-}" = 1 ]; then
    # this world's FrontendEntry, CtorStore and Satisfiable (6 above): the one changed line, checked
    sed -i 's/^From Bridge Require FrontendEntry CtorStore Satisfiable\.$/From Frontend Require FrontendEntry CtorStore Satisfiable./' "$work/FrontendApproved.v"
    [ "$(grep -c '^From Frontend Require FrontendEntry CtorStore Satisfiable\.$' "$work/FrontendApproved.v")" = 1 ] &&
      [ "$(diff audit/bridge/compose/FrontendApproved.v "$work/FrontendApproved.v" | grep -c '^[<>]')" = 2 ] ||
      { echo "$p: FAIL: compose/FrontendApproved.v has not exactly one line 'From Bridge Require FrontendEntry CtorStore Satisfiable.'"; return 1; }
    # this world's Satisfiable and FrontendEntry in Satisfiable.v (6 above): its four
    # lines that name Bridge.Satisfiable or Bridge.FrontendEntry, checked
    sed -i 's/Bridge\.\(Satisfiable\|FrontendEntry\)\./Frontend.\1./g' "$work/Satisfiable.v"
    [ "$(grep -c 'Bridge\.\(Satisfiable\|FrontendEntry\)\.' audit/bridge/compose/Satisfiable.v)" = 4 ] &&
      [ "$(grep -c 'Bridge\.\(Satisfiable\|FrontendEntry\)\.' "$work/Satisfiable.v")" = 0 ] &&
      [ "$(diff audit/bridge/compose/Satisfiable.v "$work/Satisfiable.v" | grep -c '^[<>]')" = 8 ] ||
      { echo "$p: FAIL: compose/Satisfiable.v has not exactly four lines that name Bridge.Satisfiable or Bridge.FrontendEntry"; return 1; }
  fi
  for t in $common_files; do
    # shellcheck disable=SC2086
    if (cd "$work" && rocq compile -w -all $includes "$t.v") > "$work/$t.out" 2>&1 &&
        { case $t in Transport|FrontendEntry|CtorStore|Satisfiable|FrontendApproved) true ;; *) false ;; esac ||
          python3 audit/bridge/scripts/check_assumptions.py "$work/trusted.txt" "$work/$t.out" fail > "$work/assumptions-$t.txt"; }; then
      case $t in Transport|FrontendEntry|CtorStore|Satisfiable|FrontendApproved) echo "$p: $t.v: compiled"; continue ;; esac
      echo "$p: $t.v: $(head -1 "$work/assumptions-$t.txt" | sed 's/^[^:]*: //')"
    else
      echo "$p: FAIL: $t.v does not compile or assumes more (see $work/$t.out)"; tail -5 "$work/$t.out"; cc_fail=1
    fi
  done
  # the front-end theorem and its corollary by CompCert's proofs, the import flags Located
  [ "$cc_fail" = 0 ] && pa_row FrontendEntry entry_export_behaves "$work/trusted.txt" &&
    pa_row FrontendEntry entry_compiled "$work/trusted-compiled.txt" || cc_fail=1
  if [ "$cc_fail" = 0 ] && [ "${C5_ADM-}" = 1 ]; then
    pa_row FrontendEntry entry_compiled_at "$work/trusted-compiled.txt" || cc_fail=1
  fi
  # the approved table (C5_APPROVED=1, 6 above): the theorem a row uses at it, and why its
  # premise stays one
  if [ "$cc_fail" = 0 ] && [ "${C5_APPROVED-}" = 1 ]; then
    pa_row FrontendApproved entry_approved_compiled "$work/trusted-compiled.txt" &&
      pa_row FrontendApproved approved_independent "$work/trusted.txt" || cc_fail=1
  fi
  return "$cc_fail"
}

if [ "${1-}" = --table ]; then
  p="c5 table"
  c5_jobs=${C5_JOBS:-4}
  case $c5_jobs in [1-8]) ;; *) echo "c5 table: FAIL: C5_JOBS=$c5_jobs: give a worker count from 1 to 8"; exit 1 ;; esac
  tfail=0
  rc=0
  python3 audit/bridge/frontend/c4.py entries . > build/frontend/entries.txt || rc=$?
  [ "$rc" = 0 ] || { echo "c5 table: FAIL: c4.py entries exits $rc (a run line of wrap-run.sh without its bridge entry: build/frontend/entries.txt)"; tfail=1; }
  # The rows, each tagged with its source: c4 (the generated table, must-pass), certify (CERT's
  # table; must-pass when certify-must-pass.txt lists it) or file (a test table, must-pass).
  : > build/frontend/c5/table-rows.txt
  case $table_kind in
    both)
      cmp -s build/frontend/entries.txt "$table" ||
        { echo "c5 table: FAIL: $table is not the output of c4.py entries (build/frontend/entries.txt)"; tfail=1; }
      grep -v '^#' "$table" | awk 'NF > 0 { print "c4 " $0 }' >> build/frontend/c5/table-rows.txt || true
      if [ -f "$certify_table" ]; then
        grep -v '^#' "$certify_table" | awk 'NF > 0 { print "certify " $0 }' >> build/frontend/c5/table-rows.txt || true
      else
        echo "c5 table: no certify table $certify_table"
      fi ;;
    file)
      echo "c5 table: $table: a test table (not checked against c4.py entries)"
      grep -v '^#' "$table" | awk 'NF > 0 { print "file " $0 }' >> build/frontend/c5/table-rows.txt || true ;;
  esac
  sed -n 's/^# \([A-Za-z0-9_]*\): no row: /c5 table: not a row of the generated table: \1: /p' build/frontend/entries.txt
  rows=0 covered="" uncovered="" failures="" dups="" ncert=0 cert_covered="" cert_new="" cert_open=""
  : > build/frontend/c5/rows.txt
  : > build/frontend/c5/ids.txt
  grep -v '^#' "$must_list" 2>/dev/null | awk 'NF > 0 { print $1, $2 }' > build/frontend/c5/must-certify.txt || true
  # the modules whose export c4.sh compared
  c4_mods=$(for v in "$work"/Compare*.vo; do if [ -f "$v" ]; then v=${v##*/Compare}; printf ' %s' "${v%.vo}"; fi; done)
  set -f
  # the identities first: the identity (module, function) of an earlier row of either table fails
  # the table before any row runs.  A row with fewer than five fields is refused alone (as
  # release.py's malformed row is): the other rows run, and the table fails after them.
  malformed=""
  while IFS= read -r line; do
    rows=$((rows + 1))
    # shellcheck disable=SC2086
    set -- $line
    if [ "$#" -lt 6 ]; then malformed="$malformed $rows"; continue; fi
    fid=$(printf %s "$3" | tr -c 'A-Za-z0-9_' _)
    if grep -qxF "$2 $fid" build/frontend/c5/ids.txt; then
      echo "c5 table: FAIL: row $rows ($2, $3) has the identity ($2, $fid) of an earlier row"; dups="$dups $2.$3"; tfail=1; continue
    fi
    echo "$2 $fid" >> build/frontend/c5/ids.txt
  done < build/frontend/c5/table-rows.txt
  while read -r mc fc; do
    grep -q "^certify $mc $fc " build/frontend/c5/table-rows.txt ||
      { echo "c5 table: FAIL: $must_list lists ($mc, $fc), which is no row of $certify_table"; tfail=1; }
  done < build/frontend/c5/must-certify.txt
  if [ "$rows" = 0 ] || [ "$tfail" = 1 ]; then
    [ "$rows" -gt 0 ] || echo "c5 table: FAIL: $table has no row"
    echo "# c5 table ($table): $rows rows, not run; malformed rows (each refused alone):${malformed:- none}; duplicate identities:${dups:- none}"
    exit 1
  fi
  # a row is reached when c4.sh compared its module's export (build/frontend/c4/Compare<M>.vo)
  reached() { [ -f "build/frontend/c/$1.c" ] && [ -f "$work/Compare$1.vo" ]; }
  # the module of a row (kind, module, constant): the module, or <S>Wrap for a certify row
  row_x() { if [ "$1" = certify ]; then echo "${3##*.}Wrap"; else echo "$2"; fi; }
  if awk '$4 != "-"' build/frontend/c5/table-rows.txt | while read -r k m fn c rest; do reached "$(row_x "$k" "$m" "$c")" && echo "$m"; done | grep -q .; then
    rocq_setup
    common=0
    compile_common || common=1
    [ "$common" = 0 ] || { echo "c5 table: FAIL: compose/FrontendEntry.v or a file it needs (build/frontend/c4)"; exit 1; }
  fi
  # The rows that reach c5.sh in the loop below run first, in C5_JOBS
  # worker processes.  plan.txt lists them (row number, module X, function, kind, the row's
  # module and its table); each worker takes the next module X that no worker has claimed (mkdir,
  # atomic) and runs its rows one after the other in table order (the rows of one X share the
  # files build/frontend/c5/X.*; every other file of a row is its own: build/frontend/c5/row-X-<F>.*
  # and build/frontend/c4/*X_<F>*), each exit code in build/frontend/c5/jobs/<row>.rc.  The loop
  # then prints each row's lines in table order from its code and output, as when the rows run
  # one after the other.
  c5_jobs_dir=build/frontend/c5/jobs
  rm -rf "$c5_jobs_dir"
  mkdir -p "$c5_jobs_dir"
  : > "$c5_jobs_dir/plan.txt"
  rows=0
  while IFS= read -r line; do
    rows=$((rows + 1))
    # shellcheck disable=SC2086
    set -- $line
    [ "$#" -ge 6 ] || continue
    [ "$1" != certify ] || [ "$4" != - ] || continue
    x=$(row_x "$1" "$2" "$4")
    reached "$x" || continue
    src=$table
    [ "$1" != certify ] || src=$certify_table
    echo "$rows $x $3 $1 $2 $src" >> "$c5_jobs_dir/plan.txt"
  done < build/frontend/c5/table-rows.txt
  c5_xs=$(awk '!seen[$2]++ { print $2 }' "$c5_jobs_dir/plan.txt")
  c5_worker() {
    w_j=0
    for w_x in $c5_xs; do
      w_j=$((w_j + 1))
      mkdir "$c5_jobs_dir/claim-$w_j" 2>/dev/null || continue
      while read -r w_n w_rx w_fn w_kind w_m w_src; do
        [ "$w_rx" = "$w_x" ] || continue
        w_out=build/frontend/c5/row-$w_x-$(printf %s "$w_fn" | tr -c 'A-Za-z0-9_' _).out
        w_rc=0
        if [ "$w_kind" = certify ]; then
          C5_TABLE=$w_src C5_COMMON=1 C5_MODULE=$w_m sh audit/bridge/frontend/c5.sh "$w_x" "$w_fn" > "$w_out" 2>&1 < /dev/null || w_rc=$?
        else
          C5_TABLE=$w_src C5_COMMON=1 sh audit/bridge/frontend/c5.sh "$w_x" "$w_fn" > "$w_out" 2>&1 < /dev/null || w_rc=$?
        fi
        echo "$w_rc" > "$c5_jobs_dir/$w_n.rc"
      done < "$c5_jobs_dir/plan.txt"
    done
  }
  c5_pids=""
  w=0
  while [ "$w" -lt "$c5_jobs" ]; do
    w=$((w + 1)); c5_worker & c5_pids="$c5_pids $!"
  done
  for pid in $c5_pids; do wait "$pid" || true; done
  rows=0
  while IFS= read -r line; do
    rows=$((rows + 1))
    # shellcheck disable=SC2086
    set -- $line
    if [ "$#" -lt 6 ]; then
      # Refused alone; a certify row keeps its number (release.py numbers the table's lines too)
      [ "$1" != certify ] || { ncert=$((ncert + 1)); cert_open="$cert_open #$ncert"; }
      echo "c5 table: row $rows: refused: malformed row (fewer than five fields: ${line#* }); the other rows go on"
      failures="$failures row$rows"; tfail=1; continue
    fi
    kind=$1; m=$2; fn=$3; const=$4
    fid=$(printf %s "$fn" | tr -c 'A-Za-z0-9_' _)
    must=1; src=$table; label="$m $fn"
    if [ "$kind" = certify ]; then
      ncert=$((ncert + 1)); src=$certify_table; label="certify row $ncert ($m, $fn)"
      grep -qxF "$m $fn" build/frontend/c5/must-certify.txt || must=0
    fi
    tag=$( [ "$must" = 1 ] && echo must-pass || echo "not must-pass")
    centry_t=${line#* * * * }
    # the module whose export the row's theorem is about: the row's own (generated or test
    # table), or for a certify row its wrapper <S>Wrap
    x=$m; why=""
    if [ "$kind" = certify ]; then
      if [ "$const" = - ]; then
        echo "c5 table: $label: $tag: uncovered: the row names no Lean Entry constant"
        if [ "$must" = 1 ]; then uncovered="$uncovered $m.$fn"; tfail=1; else cert_open="$cert_open #$ncert"; fi
        continue
      fi
      x=$(row_x "$kind" "$m" "$const")
      why=$(grep "^${const##*.} " "$emitted/certify-missing.txt" 2>/dev/null | sed 's/^[^:]*: /: EmitRows.lean: /' | head -1 || true)
    fi
    if ! reached "$x"; then
      echo "c5 table: $label: $tag: not reached: no build/frontend/c/$x.c or $work/Compare$x.vo${why}: c4.sh compares the export of the include-form wrappers that diff-asm.sh writes for the run lines of wrap-run.sh and the certify rows with a C file (here:${c4_mods:- none}), and none is $x's at ENTRY ${centry_t% *} (expected ${line##* })"
      if [ "$must" = 1 ]; then failures="$failures $m.$fn"; tfail=1; else cert_open="$cert_open #$ncert"; fi
      continue
    fi
    out=build/frontend/c5/row-$x-$fid.out
    # the row's c5.sh ran in a worker above (125: no exit code, the worker stopped first)
    rc=125
    [ ! -f "$c5_jobs_dir/$rows.rc" ] || rc=$(cat "$c5_jobs_dir/$rows.rc")
    if [ "$const" = - ]; then
      echo "c5 table: $label: $tag: uncovered: the row names no Lean Entry constant (c5.sh exit $rc, $out)"
      if [ "$must" = 1 ]; then uncovered="$uncovered $m.$fn"; tfail=1; else cert_open="$cert_open #$ncert"; fi
    elif [ "$rc" = 0 ] && grep -q "^c5 $x $fn: covered: " "$out"; then
      grep "^c5 $x $fn: covered: " "$out" | sed "s/^c5 $x $fn: /c5 table: $label: $tag: /" | cut -c1-600
      sed -n "s/^c5 $x $fn: rows.txt: //p" "$out" >> build/frontend/c5/rows.txt
      covered="$covered $m.$fn"
      if [ "$kind" = certify ]; then
        cert_covered="$cert_covered #$ncert"
        [ "$must" = 1 ] || { cert_new="$cert_new #$ncert"; echo "c5 table: $label: covered, not yet in $must_list: add it (a row that once passed must keep passing)"; }
      fi
    else
      # reached and failed: a failure of the table, must-pass or not
      echo "c5 table: $label: $tag: failed (c5.sh exit $rc, $out): $(grep -m 1 ': FAIL' "$out" | cut -c1-400)"
      failures="$failures $m.$fn"; tfail=1
      [ "$kind" != certify ] || cert_open="$cert_open #$ncert"
    fi
  done < build/frontend/c5/table-rows.txt
  set +f
  nmust=$(awk '$1 != "certify"' build/frontend/c5/table-rows.txt | wc -l)
  nmust=$((nmust + $(wc -l < build/frontend/c5/must-certify.txt)))
  certs=""
  # the nullary character constants among the certify rows: ENTRY a call without arguments
  # (the static initializer _init_l_<name>() of a closed constant) at a 7-bit expected int
  nchar=$(awk '$1 == "certify" && $(NF-1) ~ /^_init_l_[A-Za-z0-9_]*[(][)]$/ && $NF + 0 < 128' build/frontend/c5/table-rows.txt | wc -l)
  [ "$table_kind" = both ] && certs="; covered $(echo $cert_covered | wc -w) of $ncert certify rows ($nchar of the $ncert are nullary character constants):${cert_covered:- none}; certify rows not covered (by row number):${cert_open:- none}; newly covered, to add to $must_list:${cert_new:- none}"
  echo "# c5 table ($table$( [ "$table_kind" = both ] && [ -f "$certify_table" ] && echo " and $certify_table")): $rows rows, $nmust must-pass; covered $(echo $covered | wc -w):${covered:- none}; must-pass uncovered:${uncovered:- none}; failed (must-pass or not):${failures:- none}; duplicate identities:${dups:- none}$certs"
  exit "$tfail"
fi

x=${1:-EmptyByte}
f=${2-}
if [ -n "$f" ]; then
  fid=$(printf %s "$f" | tr -c 'A-Za-z0-9_' _); rowid=${x}_$fid; p="c5 $x $f"
else
  p="c5 $x"
fi
pinned=build/frontend/asm/pinned/$x
fail=0
same() {
  if cmp -s "$1" "$2"; then echo "$p: $3: $1 is $2"; else echo "$p: FAIL: $3: $1 is not $2"; fail=$((fail + 1)); fi
}
for g in "$emitted/$x.c" "$pinned/stock/$x.c" "$pinned/cert/$x.c" "$pinned/export/$x.c" "$pinned/stock/$x.s" \
    "$pinned/cert/$x.s" "$pinned/export/$x.s" "$pinned/export/$x.v" "$work/Export$x.v" "$work/Compare$x.out" \
    "$work/Compare$x.vo"; do
  [ -f "$g" ] || { echo "$p: FAIL: no $g (run diff-asm.sh, then c4.sh)"; exit 1; }
done
for run in stock cert export; do
  same "$emitted/$x.c" "$pinned/$run/$x.c" emitted
  for inc in $(sed -n 's/^#include "\([^"]*\)".*/\1/p' "$emitted/$x.c"); do
    [ -f "$emitted/$inc" ] && [ -f "$pinned/$run/$inc" ] || { echo "$p: FAIL: no $inc beside $x.c"; fail=$((fail + 1)); continue; }
    same "$emitted/$inc" "$pinned/$run/$inc" "emitted (included)"
  done
done
same "$work/Export$x.v" "$pinned/export/$x.v" export
same "$pinned/cert/$x.s" "$pinned/stock/$x.s" compiled
grep -v '^# Command line:' "$pinned/stock/$x.s" > "build/frontend/c5/$x.stock.rest"
grep -v '^# Command line:' "$pinned/export/$x.s" > "build/frontend/c5/$x.export.rest"
same "build/frontend/c5/$x.export.rest" "build/frontend/c5/$x.stock.rest" "compiled (but the command line)"
cs=$(grep '^# Command line:' "$pinned/stock/$x.s") || { echo "$p: FAIL: compiled: no '# Command line:' line in $pinned/stock/$x.s"; exit 1; }  # no silent set -e stop
ce=$(grep '^# Command line:' "$pinned/export/$x.s") || { echo "$p: FAIL: compiled: no '# Command line:' line in $pinned/export/$x.s"; exit 1; }
if [ "$(echo "$cs" | sed "s| $x.c -o | -export-clight $x.v $x.c -o |")" = "$ce" ] && [ "$(echo "$cs" | wc -l)" = 1 ]; then
  echo "$p: compiled: the export run's command line is the stock one with -export-clight $x.v"
else
  echo "$p: FAIL: compiled: the command lines are not the expected ones"; fail=$((fail + 1))
fi
echo "$p: sha256 emitted $(sha256sum < "$emitted/$x.c" | cut -c1-64)"
echo "$p: sha256 export $(sha256sum < "$pinned/export/$x.v" | cut -c1-64)"
echo "$p: sha256 compiled $(sha256sum < "$pinned/stock/$x.s" | cut -c1-64)"
rocq_setup
if [ "${C5_COMMON-}" = 1 ]; then
  for t in $common_files; do
    [ -f "$work/$t.vo" ] || { echo "$p: FAIL: no $work/$t.vo (c5.sh --table compiles it)"; exit 1; }
  done
else
  compile_common || fail=$((fail + 1))
fi
lower=$(echo "$x" | sed 's/\(.\)/\L\1/')

if [ -z "$f" ]; then
  # 4. Module mode: diagnostics.
  vacuous=0
  cat > "$work/Inject$x.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh. *)
From Stdlib Require Import String.
From compcert Require Import Coqlib AST Ctypes Clight.
From Frontend Require Inject Main Compare$x.
Import ListNotations.
Open Scope string_scope.
Set Printing Width 160.

Eval vm_compute in ("INJ_LEAN_REF", fst (Frontend.Inject.referenced Compare$x.lean_main
  Compare$x.lean_defs (prog_defs Compare$x.E_all))).
Eval vm_compute in ("INJ_LEAN_UNREF", snd (Frontend.Inject.referenced Compare$x.lean_main
  Compare$x.lean_defs (prog_defs Compare$x.E_all))).
Eval vm_compute in ("INJ_EXPORT_REF", fst (Frontend.Inject.referenced (prog_main Compare$x.E_all)
  (prog_defs Compare$x.E_all) Compare$x.lean_defs)).
Eval vm_compute in ("INJ_EXPORT_UNREF", snd (Frontend.Inject.referenced (prog_main Compare$x.E_all)
  (prog_defs Compare$x.E_all) Compare$x.lean_defs)).
Eval vm_compute in ("INJ_CHECK", match Compare$x.lean_with Compare$x.lean_types with
  | Some q => Some (Frontend.Inject.unreferenced_b q Compare$x.E_all) | None => None end).
Eval vm_compute in ("INJ_MAIN", existsb (fun d => Pos.eqb (fst d) Compare$x.lean_main) Compare$x.lean_defs,
  existsb (fun d => Pos.eqb (fst d) (prog_main Compare$x.E)) (prog_defs Compare$x.E)).
Eval vm_compute in ("MAIN_VOID", match Compare$x.lean_with Compare$x.lean_types with
  | Some q => Some (Frontend.Main.main_void_b q) | None => None end, Frontend.Main.main_void_b Compare$x.E_all).
EOV
  # shellcheck disable=SC2086
  if (cd "$work" && rocq compile -w -all $includes "Inject$x.v") > "$work/Inject$x.out" 2>&1; then
    rc=0
    python3 audit/bridge/frontend/c4.py inject "$work/Inject$x.out" || rc=$?
    case $rc in 0) ;; 3) vacuous=1 ;; 4) vacuous=2 ;; *) fail=$((fail + 1)) ;; esac
  else
    echo "$p: FAIL: Inject$x.v does not compile (see $work/Inject$x.out)"; tail -5 "$work/Inject$x.out"; fail=$((fail + 1))
  fi
  if [ "$vacuous" = 2 ]; then
    cat > "$work/Main$x.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh. *)
From compcert Require Import Smallstep.
From compcert Require Clight.
From Bridge Require BackendCertificateSemantics.
From Frontend Require Main Compare$x.

(** $x's export defines no main of type int(void), so no program that E_all simulates has an
    initial state ([Main.main_vacuous]). *)
Theorem ${lower}_vacuous cp :
  BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cp) (Clight.semantics1 Compare$x.E_all) ->
  forall s, ~ initial_state (Clight.semantics1 cp) s.
Proof. apply Frontend.Main.main_vacuous. vm_compute. reflexivity. Qed.

Print Assumptions ${lower}_vacuous.
EOV
    # shellcheck disable=SC2086
    if (cd "$work" && rocq compile -w -all $includes "Main$x.v") > "$work/Main$x.out" 2>&1 &&
        python3 audit/bridge/scripts/check_assumptions.py "$work/trusted.txt" "$work/Main$x.out" fail > "$work/assumptions-Main$x.txt"; then
      echo "$p: Main$x.v: ${lower}_vacuous: $(head -1 "$work/assumptions-Main$x.txt" | sed 's/^[^:]*: //')"
    else
      echo "$p: FAIL: Main$x.v does not compile or assumes more (see $work/Main$x.out)"; tail -5 "$work/Main$x.out"; fail=$((fail + 1))
    fi
  fi
  classes=0
  python3 audit/bridge/frontend/c4.py c5 "$work/Compare$x.out" || classes=1
  echo "# c5 $x (module mode, diagnostics): $fail failures; classes $( [ "$classes" = 0 ] && echo "all proved" || echo "not all proved")$( [ "$vacuous" = 1 ] && echo "; ours defines no main of type int(void)")$( [ "$vacuous" = 2 ] && echo "; the export's main is not int(void) (${lower}_vacuous)"); a theorem about the export's assembly is per row of the entry table (c5.sh --table)"
  [ "$fail" = 0 ] && [ "$classes" = 0 ] && [ "$vacuous" = 0 ]
  exit
fi

# 2. The row (X, F): in the given table, else in the generated table, else in CERT's; with
# C5_MODULE=M, the row (M, F) of CERT's table (or of the given table), whose wrapper X must be
# <S>Wrap for its Lean Entry constant BridgeCertifyEntry.<S>.
row_m=${C5_MODULE:-$x}
if [ -n "${C5_MODULE-}" ] && [ "$table_kind" = both ]; then table=$certify_table; fi
grep -v '^#' "$table" | awk -v m="$row_m" -v f="$f" '$1 == m && $2 == f' > "build/frontend/c5/row-$x-$fid.row"
if [ "$table_kind" = both ] && [ ! -s "build/frontend/c5/row-$x-$fid.row" ] && [ -f "$certify_table" ]; then
  table=$certify_table
  grep -v '^#' "$table" | awk -v m="$row_m" -v f="$f" '$1 == m && $2 == f' > "build/frontend/c5/row-$x-$fid.row"
fi
n=$(wc -l < "build/frontend/c5/row-$x-$fid.row")
[ "$n" = 1 ] || { echo "$p: FAIL: $table has $n rows ($row_m, $f), not one"; exit 1; }
row=$(cat "build/frontend/c5/row-$x-$fid.row")
echo "$p: table $table: $row"
[ "$(echo "$row" | awk '{ print NF }')" -ge 5 ] || { echo "$p: FAIL: the row has fewer than five fields"; exit 1; }
const=$(echo "$row" | awk '{ print $3 }')
word=$(echo "$row" | awk '{ print $NF }')
centry=$(echo "$row" | awk '{ for (i = 4; i < NF; i++) printf "%s%s", (i > 4 ? " " : ""), $i }')
# the expected int: a canonical signed decimal in the signed 32-bit range, as certify prints it
# (audit/bridge/certify/expected.py: release.py's expected_int, one policy for both)
if ! wcheck=$(python3 audit/bridge/certify/expected.py "$word"); then echo "$p: FAIL: $wcheck"; exit 1; fi
if [ "$const" = - ]; then
  echo "$p: FAIL: uncovered: $table names no Lean Entry constant for ($x, $f), so no Entry.Runs to start from"; exit 1
fi
case $const in *[!A-Za-z0-9_.]*|.*|*.) echo "$p: FAIL: $const is not a Lean constant name"; exit 1 ;; esac
if [ -n "${C5_MODULE-}" ] && [ "$x" != "${const##*.}Wrap" ]; then
  echo "$p: FAIL: the wrapper of the row ($row_m, $f) is ${const##*.}Wrap, not $x"; exit 1
fi
entry=$(echo "$const" | tr . _)
src=${x%Wrap}
[ "$src" != "$x" ] || { echo "$p: FAIL: $x is not a C0 wrapper module <S>Wrap"; exit 1; }
if [ "$centry" = - ]; then set --; else set -- "$centry"; fi
if python3 audit/bridge/frontend/wrap-main.py --include "$ccomp" "$wflags" "$emitted/$src.c" "$@" \
    > "build/frontend/c5/row-$x-$fid.c" 2> "build/frontend/c5/row-$x-$fid.wrap.err"; then
  same "build/frontend/c5/row-$x-$fid.c" "$emitted/$x.c" "include form (wrap-main.py --include on $emitted/$src.c and the row's ENTRY)"
else
  echo "$p: FAIL: wrap-main.py --include on $emitted/$src.c fails (build/frontend/c5/row-$x-$fid.wrap.err)"; fail=$((fail + 1))
fi
tag=${lower}_$fid
# the expected int in Rocq's syntax (release.py's rocq_int: a negative value in parentheses, a Z
# numeral at Int.repr) and, at a negative value -k, the first step of <t>_word: the entry's word is
# Int.repr of the unsigned word 2^32 - k, equal to Int.repr (-k) by Int.eqm_samerepr
word_neg=
case $word in
  -*) wordq="($word)"
      word_neg="
  rewrite (Integers.Int.eqm_samerepr $wordq $((word + 4294967296))) by (hnf; exists (-1)%Z; vm_compute; reflexivity)." ;;
  *) wordq=$word ;;
esac
goal="program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr $wordq)) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (Integers.Int.repr $wordq))"
runs="Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs Bridge.ImportStep.$entry)"
lazy_eq="with_strategy transparent [Archi.ptr64 Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr
    Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq Ctypes.typelist_eq
    Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq chunk_eq
    external_function_eq] lazy"
cat > "$work/Noext$rowid.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh: the row ($x, $f) of $table. *)
From Stdlib Require Import String.
From compcert Require Import Coqlib Maps AST Ctypes Clight.
From Frontend Require Inject TransportCheck Compare$x.
Import ListNotations.
Open Scope string_scope.
Set Printing Width 160.

Eval vm_compute in ("NOEXT", TransportCheck.noext_b Compare$x.E_rn,
  filter (fun i => match PTree.get i (prog_defmap (Ctypes.program_of_program Compare$x.E_rn)) with
                   | Some (Gfun (External _ _ _ _)) => true
                   | Some (Gfun (Internal f)) => negb (TransportCheck.no_builtin_b (fn_body f))
                   | _ => false end)
    (map fst (PTree.elements (Inject.reach (Ctypes.prog_main Compare$x.E_rn) (Ctypes.prog_defs Compare$x.E_rn))))).
EOV
noext_done="" adm_form="" num_m=""
if [ "${C5_ADM-}" = 1 ]; then
  noext_done=1
  if compile_row "Noext$rowid"; then
    rc=0
    python3 audit/bridge/frontend/c4.py noext "$work/Noext$rowid.out" || rc=$?
    case $rc in 0) ;; 2) adm_form=1 ;; *) fail=$((fail + 1)) ;; esac
  else
    fail=$((fail + 1))
  fi
fi
if [ -n "$adm_form" ]; then
  echo "$p: C5_ADM=1: E_rn reaches externals from its main: the row at its table adm (TransportCheck.reach_ext E_rn)"
  adm_def="

(** The row's table of admitted externals: every external function and builtin reachable from
    [E_rn]'s [main] ([TransportCheck.reach_ext], by [vm_compute]; c5.sh C5_ADM=1). *)
Definition adm : list AST.external_function := Eval vm_compute in TransportCheck.reach_ext Compare$x.E_rn."
  thm=FrontendEntry.entry_compiled_at
  doc_check="the externals of [adm] admitted, by [lazy]"
  check_stmt="FrontendEntry.entry_check_adm_b adm entry = true"
  check_proof="unfold FrontendEntry.entry_check_adm_b, Bridge.EntryCheck.entry_check. $lazy_eq. reflexivity."
  chain_def=FrontendEntry.entry_chain_adm_b
  chain_stmt="FrontendEntry.entry_chain_adm_b adm entry Compare$x.E_all = true"
  doc_call="[MainCheck.main_call_adm_b adm]"
  doc_noext="[TransportCheck.adm_ext_b adm]: every external function and builtin reachable from its
    [main] is in [adm]"
  noext_stmt="Inject.side_b Compare$x.E_rn Compare$x.E_rn && TransportCheck.adm_ext_b adm Compare$x.E_rn = true"
  # The
  # entry program at every binary UInt64 numeral of its input, each with its value, kernel-checked
  # (c4's numeral abstraction, whose Ltac substitution the kernel does not check, as Rocq lemmas).
  # The probe Num<id>.v lists the numerals (c5_u64_nums: in the order of its search, each once)
  # and prints their values (NUMERALS, by Ltac on each binary chain); c5.sh writes one variable
  # c<i>, one integer zc<i> and one equation <t>_k<i> (the binary value of k<i>) per numeral.  The
  # values are hints: each <t>_k<i> proves its own.  An input without such a numeral takes the
  # plain branch's chain proof (below, ROWS's lazy and bin_lits form) at the table adm.
  num_ltac="

(** The binary [UInt64] numerals of the entry's input (c5.sh C5_ADM=1).  [c5_input]
    is the input's literal ([Compare$x.input] unfolded, then its constant once).
    [c5_next_u64 b] is the first [OfNat.ofNat] at [UInt64.instOfNat n] in [b] whose [n] has a
    [Lean.double] (the import writes a numeral of at least 5000 as a chain of [Lean.double] and
    [Lean.Nat_succ]), [c5_abs b t c] is [b] with every occurrence of [t] replaced by [c]
    ([pattern]), and [c5_u64_nums b] is the list of those numerals in the order of the search,
    each once (each one found is abstracted before the next search). *)
Ltac c5_input := let b := eval cbv delta [Compare$x.input] in Compare$x.input in eval red in b.

Ltac c5_next_u64 b :=
  match b with
  | context [Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 ?n (Bridge.ImportStep.UInt64_instOfNat ?n)] =>
      match n with context [Lean.double] =>
        constr:(Some (Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 n (Bridge.ImportStep.UInt64_instOfNat n)))
      end
  | _ => constr:(@None Bridge.ImportStep.UInt64)
  end.

Ltac c5_abs b t c :=
  let y := eval pattern t in b in
  lazymatch y with ?F _ => eval cbv beta in (F c) end.

Ltac c5_u64_nums b :=
  let r := c5_next_u64 b in
  lazymatch r with
  | Some ?t =>
      let y := eval pattern t in b in
      lazymatch y with ?F _ => let l := c5_u64_nums F in constr:(@cons Bridge.ImportStep.UInt64 t l) end
  | None => constr:(@nil Bridge.ImportStep.UInt64)
  end."
  cat > "$work/Num$rowid.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh (C5_ADM=1): the row ($x, $f) of $table. *)
From Stdlib Require Import List NArith String.
From LeanImport Require Lean.
Require Bridge.ImportStep.
From Frontend Require Compare$x.
Import ListNotations.
Open Scope string_scope.
Set Printing Width 160.
$num_ltac

(** The value of each numeral, by Ltac on its chain ([Lean.Nat_zero] is 0, [Lean.double m]
    twice [m], [Lean.Nat_succ m] one more): a hint, which c5.sh states and the Entry file proves
    (its lemmas [<t>_k<i>]). *)
Ltac c5_bin n :=
  lazymatch n with
  | Lean.Nat_zero => constr:(0%N)
  | Lean.double ?m => let v := c5_bin m in constr:((2 * v)%N)
  | Lean.Nat_succ ?m => let v := c5_bin m in constr:(N.succ v)
  end.

Ltac c5_bins l :=
  lazymatch l with
  | nil => constr:(@nil N)
  | cons (Bridge.ImportStep.OfNat_ofNat_inst1 _ ?n _) ?r => let v := c5_bin n in let w := c5_bins r in constr:(cons v w)
  end.

Definition values : list N :=
  ltac:(let b := c5_input in let l := c5_u64_nums b in let v := c5_bins l in exact v).
Eval vm_compute in ("NUMERALS", values).
EOV
  nums=""
  if compile_row "Num$rowid" && grep -q '"NUMERALS"' "$work/Num$rowid.out"; then
    nums=$(sed -n '/"NUMERALS"/,/: string/p' "$work/Num$rowid.out" | grep -o '[0-9][0-9]*%N' | sed 's/%N$//')
  else
    echo "$p: FAIL: Num$rowid.v prints no NUMERALS (see $work/Num$rowid.out)"
    echo "# c5 $x $f: $((fail + 1)) failures, not covered"; exit 1
  fi
  # shellcheck disable=SC2086
  num_dup=$(printf '%s\n' $nums | sort | uniq -d | head -1)
  if [ -n "$num_dup" ]; then
    echo "$p: FAIL: Num$rowid.out lists the value $num_dup twice (c5_u64_nums lists each numeral once)"
    echo "# c5 $x $f: $((fail + 1)) failures, not covered"; exit 1
  fi
  num_m=0 num_pre="" num_post="" num_ks="" num_ka="" num_cs="" num_zs="" num_kdefs="" num_abs="" num_zcs="" num_zabs=""
  num_left="" num_reprs="" num_zcu="" num_klem="" num_rw="" num_vals=""
  for v in $nums; do
    i=$num_m
    num_kdefs="$num_kdefs

Definition k$i : Bridge.ImportStep.UInt64 :=
  ltac:(let l := eval cbv delta [ks] in ks in
    lazymatch l with ${num_pre}cons ?t _$num_post => exact t | _ => fail \"ks has no numeral $i\" end)."
    num_ks="$num_ks${num_ks:+; }k$i" num_ka="$num_ka k$i" num_cs="$num_cs${num_cs:+ }c$i" num_zs="$num_zs${num_zs:+ }z$i"
    num_abs="$num_abs
    let t := eval cbv delta [k$i] in k$i in let b := c5_abs b t c$i in"
    num_zcs="$num_zcs

Definition zc$i : Z :=
  ltac:(let x := eval cbv delta [cq_c] in cq_c in
    match x with
    | context [Integers.Int64.repr ?w] => match w with context [c$i] => exact w end
    | _ => fail 1 \"no Int64.repr of c$i in cq_c\"
    end)."
    num_zabs="$num_zabs
    let w := eval cbv delta [zc$i] in zc$i in let r := constr:(Integers.Int64.repr w) in let x := c5_abs x r z$i in"
    num_left="$num_left
    | context [c$i] => fail \"c$i is left in cq_c after its Int64.repr zc$i\""
    num_reprs="$num_reprs (Integers.Int64.repr zc$i)"
    num_zcu="$num_zcu

Lemma zc_u$i c$i : Integers.Int64.repr (zc$i c$i) = Bridge.Expr.uint64_of_lean c$i.
Proof. lazy. reflexivity. Qed."
    num_klem="$num_klem

Lemma ${tag}_k$i : Bridge.Expr.uint64_of_lean k$i = Integers.Int64.repr $v%Z.
Proof.
  unfold k$i. rewrite uint64_ofNat_k.
  bin_lits.
  lazymatch goal with |- context [Lean.N_of_Nat _] => fail \"a Lean numeral is left\" | _ => idtac end.
  reflexivity.
Qed."
    num_rw="$num_rw
  rewrite zc_u$i, (u64_at _ _ ${tag}_k$i) by reflexivity." num_vals="$num_vals (Integers.Int64.repr $v%Z)" num_pre="${num_pre}cons _ (" num_post="$num_post)"
    num_m=$((num_m + 1))
  done
  if [ "$num_m" = 0 ]; then
    echo "$p: C5_ADM=1: no binary UInt64 numeral in the entry's input (Num$rowid.out): the plain chain proof at the table adm"
    num_block=""
  else
    # shellcheck disable=SC2086
    echo "$p: C5_ADM=1: $num_m binary UInt64 numerals in the entry's input (Num$rowid.out):$(printf ' %s' $nums)"
    num_block="$num_ltac

(** The entry program at the binary [UInt64] numerals of its input, kernel-checked (c5.sh
    C5_ADM=1).  The import's [Nat] is unary, so a [lazy] that reaches a binary
    numeral ([OfNat.ofNat] at [UInt64.instOfNat n], [n] a chain of [Lean.double] and
    [Lean.Nat_succ]) computes it in unary.  [ks] lists those numerals of the input
    ([c5_u64_nums]; [ks_eq]: they are [$num_ks]), and [input_at$num_ka] is the input with
    every occurrence of each [k<i>] replaced by [c<i>] ([input_eq]: [Entry.input entry] is
    [input_at] at [$num_ks], by [reflexivity]; [input_at] fails when a binary [UInt64] numeral
    is left).  In the section at variables [$num_cs], [cq_c] is the translation of the entry
    program at [input_at $num_cs] by [lazy] ([Int64.repr] is opaque, so [lazy] stops at it;
    [cq_ok], by [lazy]), [zc<i>] is the integer of the [Int64.repr] that mentions [c<i>], and
    [cq_z $num_zs] is [cq_c] with each [Int64.repr zc<i>] replaced by [z<i>] ([cq_c_z], by
    [reflexivity]; [cq_z] fails when a variable is left).  Then [zc_u<i>] ([Int64.repr (zc<i>
    c) = uint64_of_lean c], by [lazy]) and [${tag}_k<i>] (the binary value of [k<i>]:
    [uint64_ofNat_k], an instance of [Memory.uint64_ofNat_match], then [bin_lits]) give
    [${tag}_program]: the entry program is [cq_z] at those values (one numeral at a time, in
    the order of [ks]: [zc_u<i>], then [${tag}_k<i>] through [u64_at]). *)
Definition ks : list Bridge.ImportStep.UInt64 := ltac:(let b := c5_input in let l := c5_u64_nums b in exact l).$num_kdefs

Lemma ks_eq : ks = [$num_ks].
Proof. reflexivity. Qed.

Definition input_at ($num_cs : Bridge.ImportStep.UInt64) : Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput :=
  ltac:(let b := c5_input in$num_abs
    match b with
    | context [Bridge.ImportStep.UInt64_instOfNat ?n] =>
        match n with context [Lean.double] => fail 3 \"a binary UInt64 numeral of the entry's input is left\" end
    | _ => exact b
    end).

Lemma input_eq : Bridge.ImportStep.BridgeGeneralEntry_Entry_input entry = input_at$num_ka.
Proof. reflexivity. Qed.

Section Numeral.
Variables $num_cs : Bridge.ImportStep.UInt64.

Definition cq_c : Clight.program :=
  ltac:(let x := eval lazy in (Bridge.Program.program_of_lean
      (Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (input_at $num_cs)
        (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry entry) (ShortPath.entry_function entry))) in
    lazymatch x with
    | OK ?cq => exact cq
    | _ => fail \"the translation of the entry program at input_at is not OK\"
    end).

Lemma cq_ok : Bridge.Program.program_of_lean
    (Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (input_at $num_cs)
      (Bridge.ImportStep.BridgeGeneralEntry_Entry_entry entry) (ShortPath.entry_function entry)) = OK cq_c.
Proof. lazy. reflexivity. Qed.$num_zcs

Definition cq_z ($num_zs : Integers.Int64.int) : Clight.program :=
  ltac:(let x := eval cbv delta [cq_c] in cq_c in$num_zabs
    lazymatch x with$num_left
    | _ => exact x
    end).

Lemma cq_c_z : cq_c = cq_z$num_reprs.
Proof. reflexivity. Qed.
End Numeral.$num_zcu

Lemma uint64_ofNat_k (n : Lean.Nat) :
  Bridge.Expr.uint64_of_lean (Bridge.ImportStep.OfNat_ofNat_inst1 Bridge.ImportStep.UInt64 n (Bridge.ImportStep.UInt64_instOfNat n))
  = Integers.Int64.repr (Z.of_N (Lean.N_of_Nat n)).
Proof. exact (Bridge.Memory.uint64_ofNat_match n). Qed.

(** [u64_at]: [uint64_of_lean d = z] at each [c] equal to [d].  [${tag}_program] rewrites with
    it at the pattern [uint64_of_lean ?c] (an occurrence by its head, its premise [k<i> = k<i>] by
    [reflexivity]), not at the closed term [uint64_of_lean k<i>]: [rewrite] tries a closed pattern
    by conversion against each closed subterm before it, and that conversion against an
    [Int64.repr] of another value would compute the numeral in unary. *)
Lemma u64_at (d : Bridge.ImportStep.UInt64) (z : Integers.Int64.int) :
  Bridge.Expr.uint64_of_lean d = z -> forall c, c = d -> Bridge.Expr.uint64_of_lean c = z.
Proof. intros H c E. subst c. exact H. Qed.$num_klem

Lemma ${tag}_program : FrontendEntry.entry_program entry = OK (cq_z$num_vals).
Proof.
  unfold FrontendEntry.entry_program.
  rewrite input_eq, cq_ok, cq_c_z.$num_rw
  reflexivity.
Qed."
    doc_chain="(** TransportCheck's entry chain from the translation [cq] of the entry program to [E_all]
    (the composite tables by [Cenv.defs_ok_b], T3's checks at [with_types cq E_all] and its
    [mid], [Skip.check_norm] from that [mid] to [main_swap (with_types cq E_all) E_all]) and
    $doc_call at that last program and [E_all]: [${tag}_program] brings the entry program
    to [cq_z] at the binary values of its numerals, a program without Lean numerals, and
    [vm_compute] decides the rest (no [lazy] and no rewrite of a Lean numeral: the numerals'
    binary rewrites are those of the [${tag}_k<i>]): *)"
    chain_tac="rewrite ${tag}_program.
  vm_compute. reflexivity."
    void_tac="rewrite ${tag}_program.
  vm_compute. reflexivity."
    ep="(OK (cq_z$num_vals) : Errors.res Clight.program)"
  fi
else
  adm_def=""
  thm=FrontendEntry.entry_compiled
  doc_check="no external function admitted, by [lazy]"
  check_stmt="FrontendEntry.entry_check_b entry = true"
  check_proof="unfold FrontendEntry.entry_check_b, FrontendEntry.entry_check_adm_b, Bridge.EntryCheck.entry_check. with_strategy transparent [Archi.ptr64] lazy. reflexivity."
  chain_def=FrontendEntry.entry_chain_b
  chain_stmt="FrontendEntry.entry_chain_b entry Compare$x.E_all = true"
  doc_call="[MainCheck.main_call_b]"
  doc_noext="[TransportCheck.noext_b]: no function reachable from its [main] is external or runs a
    builtin"
  noext_stmt="Inject.side_b Compare$x.E_rn Compare$x.E_rn && TransportCheck.noext_b Compare$x.E_rn = true"
  num_block=""
fi
# The plain chain proof, also at the table adm (C5_ADM=1) when the entry's
# input has no binary UInt64 numeral
if [ -z "$adm_form" ] || [ "$num_m" = 0 ]; then
  doc_chain="(** TransportCheck's entry chain from the translation [cq] of the entry program to [E_all]
    (the composite tables by [Cenv.defs_ok_b], T3's checks at [with_types cq E_all] and its
    [mid], [Skip.check_norm] from that [mid] to [main_swap (with_types cq E_all) E_all]) and
    $doc_call at that last program and [E_all]: [lazy] short of [uint64_of_lean],
    Lean's [UInt64.ofNat] and [Lean.double] brings each [UInt64] constant of the entry program
    to [UInt64.ofNat n], [n] a Lean numeral (the full [lazy] computes a literal such as
    18446744073709551615 in unary); [Memory.uint64_ofNat_match] and [bin_lits] turn it into
    [Int64.repr] of [n]'s binary value, and [vm_compute] decides the rest: *)"
  chain_tac="$lazy_eq -[Bridge.Expr.uint64_of_lean Bridge.ImportStep.UInt64_ofNat Lean.double].
  rewrite ?Bridge.Memory.uint64_ofNat_match.
  bin_lits.
  vm_compute. reflexivity."
  void_tac="$lazy_eq.
  reflexivity."
  ep="FrontendEntry.entry_program entry"
fi
cat > "$work/Entry$rowid.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh: the row ($x, $f) of $table. *)
From compcert Require Import Coqlib Errors AST Smallstep Behaviors.
From compcert Require Clight Asm Events Ctypes Integers.
From Bridge Require BackendCertificateSemantics ShortPath.
Require Bridge.ImportStep Bridge.Expr Bridge.Memory Bridge.EvalExpr Bridge.EntryCheck.
From Frontend Require Tags Globals FrontendCompare Inject TransportCheck Main FrontendEntry Compare$x.
Import ListNotations.

Abbreviation entry := Bridge.ImportStep.$entry.$adm_def

(** The premises of [$thm] at the row's entry [$const] and $x's
    export, each computed (kernel-checked).  [EntryCheck.entry_check] at the entry's input and
    C0 wrapper, $doc_check: *)
Lemma ${tag}_entry_check : $check_stmt.
Proof. $check_proof Qed.

(** The binary value of an imported Lean numeral, a chain of [Lean.double] and [Lean.Nat_succ]
    ([Lean.N_of_Nat] itself goes through Rocq's unary [nat]): [N_of_Nat_double] and
    [Expr.N_of_Nat_succ] turn [Lean.N_of_Nat n] into [N] arithmetic, which [lazy] computes;
    [bin_lits] rewrites the goal once for each [Lean.N_of_Nat n] in it. *)
From LeanImport Require Lean.
From Stdlib Require Import NArith Lia.

Lemma N_of_Nat_double (n : Lean.Nat) : Lean.N_of_Nat (Lean.double n) = (2 * Lean.N_of_Nat n)%N.
Proof.
  unfold Lean.N_of_Nat. induction n as [|n IH]; [reflexivity|].
  cbn [Lean.double Lean.nat_of_Nat]. rewrite !Nat2N.inj_succ, IH. lia.
Qed.

Ltac bin_lits :=
  repeat match goal with
  | |- context [Lean.N_of_Nat ?n] =>
      let E := fresh "E" in
      eassert (E : Lean.N_of_Nat n = _);
      [ repeat first [rewrite N_of_Nat_double | rewrite Bridge.Expr.N_of_Nat_succ]; lazy; reflexivity
      | rewrite E; clear E ]
  end.$num_block

$doc_chain
Lemma ${tag}_chain : $chain_stmt.
Proof.
  unfold $chain_def.
  $chain_tac
Qed.

(** A check, not a premise: [main] has type int(void) in the chain's last program and in
    [E_all], by [lazy]. *)
Lemma ${tag}_main_void :
  match FrontendEntry.entry_program entry with
  | OK cq => Frontend.Main.main_void_b (TransportCheck.main_swap (TransportCheck.with_types cq Compare$x.E_all) Compare$x.E_all)
             && Frontend.Main.main_void_b Compare$x.E_all
  | Error _ => false
  end = true.
Proof.
  $void_tac
Qed.

(** C4's two renaming checkers, from [E_all] to [E_rn] (composite tags) and from [E_rn] to [E]
    (globals), and [E_rn] without external calls ([Inject.side_b] against itself and
    $doc_noext), by [vm_compute]: *)
Lemma ${tag}_tags : Frontend.Tags.check_tags Compare$x.rn_pairs Compare$x.E_all Compare$x.E_rn = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ${tag}_rn : Frontend.Globals.check_rn Compare$x.rn_pairs Compare$x.E_rn Compare$x.E = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ${tag}_noext : $noext_stmt.
Proof. vm_compute. reflexivity. Qed.

(** The entry's word is the row's expected int: [lazy] short of [uint32_of_lean], Lean's
    [UInt32.ofNat], [Int.repr] and [Lean.double] brings the entry's word to [UInt32.ofNat n],
    [n] a Lean numeral ([UInt32.ofNat]'s reduction would compute [2 ^ 32] in unary, and
    [Lean.double]'s a numeral of 5000 or more, the word of every negative int among them);
    [Memory.uint32_ofNat_match] turns it into [Int.repr (Z.of_N (N_of_Nat n))], [bin_lits] into
    [Int.repr] of [n]'s binary value, and [vm_compute] computes the integer.  An entry whose
    word is no literal fails here.  At a
    negative expected int [-k] the first step rewrites [Int.repr (-k)] to [Int.repr (2^32 - k)]
    ([Int.eqm_samerepr]: the two are equal modulo [2^32]), the unsigned word of the entry. *)
Lemma ${tag}_word : FrontendEntry.entry_word entry = Integers.Int.repr $wordq.
Proof.$word_neg
  unfold FrontendEntry.entry_word.
  lazy -[Bridge.Expr.uint32_of_lean Bridge.ImportStep.UInt32_ofNat Integers.Int.repr Lean.double].
  rewrite Bridge.Memory.uint32_ofNat_match.
  bin_lits.
  apply (f_equal Integers.Int.repr). vm_compute. reflexivity.
Qed.

From Stdlib Require Import String.
Open Scope string_scope.
Transparent Archi.ptr64 Ctypes.intsize_eq Ctypes.signedness_eq Ctypes.floatsize_eq Ctypes.attr_eq Ctypes.type_eq
  Ctypes.typelist_eq Ctypes.composite_def_eq peq option_eq typ_eq xtype_eq calling_convention_eq signature_eq
  chunk_eq external_function_eq Integers.Int.repr Integers.Int64.repr Integers.Byte.repr Integers.Ptrofs.repr.

(** Diagnostics (c4.py entry).  [ENTRY_DIFF]: the identifiers reachable from [cq]'s [main],
    each with [None] when [E_all] does not define it, else whether [E_all]'s definition is
    [cq]'s ([FrontendCompare.globdef_b]); and the two mains.  [ENTRY_MAIN_ONLY]: [main_swap
    (with_types cq E_all) E_all] and [E_all] have the same number of definitions, the same
    identifier and definition at each position but [E_all]'s [main], the same composite types
    and the same public names.  The entry chain itself is no Eval here: the
    lemma [<t>_chain] above proves it, kernel-checked, its first conjunct being the chain
    ([TransportCheck.chain_adm_b] at the row's admitted list, [chain_b] at [nil];
    FrontendEntry.entry_chain_adm_b), and this file compiles only when that lemma does; a full
    [lazy] of the chain computed a binary Lean numeral of the entry program in unary (over
    600 s at Random sample00 and RandomSeed9 sample101). *)
Eval lazy in ("ENTRY_DIFF", match $ep with
  | OK cq =>
      let em := prog_defmap (Ctypes.program_of_program Compare$x.E_all) in
      let cm := prog_defmap (Ctypes.program_of_program cq) in
      Some (Ctypes.prog_main cq, Ctypes.prog_main Compare$x.E_all,
        map (fun i => (i, match Maps.PTree.get i em with
                          | Some d' => Some (match Maps.PTree.get i cm with
                                             | Some d => FrontendCompare.globdef_b d d' | None => false end)
                          | None => None end))
          (map fst (Maps.PTree.elements (Inject.reach (Ctypes.prog_main cq) (Ctypes.prog_defs cq)))))
  | Error _ => None end).
Eval lazy in ("ENTRY_MAIN_ONLY", match $ep with
  | OK cq =>
      let s := TransportCheck.main_swap (TransportCheck.with_types cq Compare$x.E_all) Compare$x.E_all in
      Some (Nat.eqb (List.length (Ctypes.prog_defs s)) (List.length (Ctypes.prog_defs Compare$x.E_all)),
        forallb (fun x => Pos.eqb (fst (snd x)) (Ctypes.prog_main Compare$x.E_all)
                          || (Pos.eqb (fst (fst x)) (fst (snd x)) && FrontendCompare.globdef_b (snd (fst x)) (snd (snd x))))
          (combine (Ctypes.prog_defs s) (Ctypes.prog_defs Compare$x.E_all)),
        FrontendCompare.list_b FrontendCompare.composite_b (Ctypes.prog_types s) (Ctypes.prog_types Compare$x.E_all),
        FrontendCompare.list_b FrontendCompare.ident_b (Ctypes.prog_public s) (Ctypes.prog_public Compare$x.E_all))
  | Error _ => None end).
EOV
if [ -n "$adm_form" ]; then
cat > "$work/Compiled$rowid.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh (C5_ADM=1): the row ($x, $f) of $table. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require AST Clight Asm Events Integers Compiler.
Require Bridge.ImportStep Bridge.EvalExpr.
From Frontend Require Temps Globals Transport FrontendEntry Compare$x Entry$rowid.

(** The row's theorem (the row ($x, $f): one entry, one export) at its table [Entry$rowid.adm]
    of admitted externals: every assembly [tp] that CompCert's [Compiler.transf_clight_program]
    compiles from [E] ($x's export) terminates with [E0] and [$word] and has no other behaviour,
    given [Entry.Runs] of [$const] (proved in Lean) and, at every list [rows] of external
    functions with their semantics, that [rows] meets [Transport.row_ok] at every pair of
    programs, that [adm] is included in its externals and [Globals.ext_rename_at] at the renaming
    of [rn_pairs] and the externals of [adm]; one application of
    [FrontendEntry.entry_compiled_at] at the lemmas of Entry$rowid.v. *)
Theorem ${tag}_entry_compiled tp (rows : list (AST.external_function * Events.extcall_sem)) :
  $runs ->
  (forall p q, Forall (Frontend.Transport.row_ok p q) rows) ->
  incl Entry$rowid.adm (map fst rows) ->
  Frontend.Globals.ext_rename_at (Frontend.Temps.sw_app (Frontend.Temps.sw_build Compare$x.rn_pairs nil))
    (fun ef => In ef Entry$rowid.adm) ->
  Compiler.transf_clight_program Compare$x.E = OK tp ->
  $goal.
Proof.
  rewrite <- Entry$rowid.${tag}_word.
  exact (fun R ROWS INC EX P => FrontendEntry.entry_compiled_at Entry$rowid.entry Compare$x.E_all Compare$x.E_rn
    Compare$x.E Compare$x.rn_pairs Compare$x.rn_pairs tp Entry$rowid.adm rows R Entry$rowid.${tag}_entry_check
    Entry$rowid.${tag}_chain Entry$rowid.${tag}_tags Entry$rowid.${tag}_rn Entry$rowid.${tag}_noext ROWS INC EX P).
Qed.
EOV
else
cat > "$work/Compiled$rowid.v" <<EOV
(* Generated by audit/bridge/frontend/c5.sh: the row ($x, $f) of $table. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Events Integers Compiler.
Require Bridge.ImportStep Bridge.EvalExpr.
From Frontend Require FrontendEntry Compare$x Entry$rowid.

(** The row's theorem (the row ($x, $f): one entry, one export): every assembly [tp] that
    CompCert's [Compiler.transf_clight_program] compiles from [E] ($x's export) terminates with
    [E0] and [$word] and has no other behaviour, given [Entry.Runs] of [$const] (proved in
    Lean); one application of [FrontendEntry.entry_compiled] at the lemmas of Entry$rowid.v. *)
Theorem ${tag}_entry_compiled tp :
  $runs ->
  Compiler.transf_clight_program Compare$x.E = OK tp ->
  $goal.
Proof.
  rewrite <- Entry$rowid.${tag}_word.
  exact (fun R P => FrontendEntry.entry_compiled Entry$rowid.entry Compare$x.E_all Compare$x.E_rn Compare$x.E
    Compare$x.rn_pairs Compare$x.rn_pairs tp R Entry$rowid.${tag}_entry_check Entry$rowid.${tag}_chain
    Entry$rowid.${tag}_tags Entry$rowid.${tag}_rn Entry$rowid.${tag}_noext P).
Qed.
EOV
fi
compiled=0 entry_left=""
if compile_row "Entry$rowid"; then
  rc=0
  python3 audit/bridge/frontend/c4.py entry "$work/Entry$rowid.out" || rc=$?
  case $rc in 0) ;; 1) entry_left=1; echo "$p: FAIL: c4.py entry leaves identifiers"; fail=$((fail + 1)) ;; *) fail=$((fail + 1)) ;; esac
  if compile_row "Compiled$rowid" && pa_row "Compiled$rowid" "${tag}_entry_compiled" "$work/trusted-compiled.txt"; then
    compiled=1
  else
    fail=$((fail + 1))
  fi
else
  fail=$((fail + 1))
fi
if [ -n "$noext_done" ]; then :
elif compile_row "Noext$rowid"; then
  rc=0
  python3 audit/bridge/frontend/c4.py noext "$work/Noext$rowid.out" || rc=$?
  case $rc in 0|2) ;; *) fail=$((fail + 1)) ;; esac
else
  fail=$((fail + 1))
fi
if [ "$fail" = 0 ] && [ "$compiled" = 1 ]; then
  nc=$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "$work/assumptions-Compiled${rowid}_${tag}_entry_compiled.txt" | tail -1)
  echo "$p: covered: Compiled$rowid.${tag}_entry_compiled ($nc assumptions, fail mode against compose/trusted-assumptions.txt and frontend/compiler-statement.txt): every assembly tp with transf_clight_program E = OK tp of $x's export E terminates with E0 and $word and has no other behaviour, from Entry.Runs of $const$([ -n "$adm_form" ] && echo ", at its table adm (C5_ADM=1; premises: the rows, their inclusion and Globals.ext_rename_at over external_functions_sem)")"
  echo "$p: rows.txt: $x $f $rowid $src PA_Compiled${rowid}_${tag}_entry_compiled"
  echo "# c5 $x $f: covered"
  exit 0
fi
echo "# c5 $x $f: $fail failures, not covered"
exit 1
