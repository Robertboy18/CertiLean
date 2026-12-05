#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# certify --bridge composed with the joined Rocq theorem (README.md here, steps 1-6):
#
#   audit/bridge/certify/run.sh certify|rocq|all [<Module> <function> <arguments>]...
#   audit/bridge/certify/run.sh frontend
#   audit/bridge/certify/run.sh release
#
# Each triple is one request: the run of the entry program of <function> of <Module> at every
# argument, with the scalar arguments <arguments> (uint8:1,uint32:7; - for none) as the point at
# which entry_check is evaluated.  Without triples the fifteen requests below run (README.md
# here, step 6), and entries.txt is copied to audit/bridge/certify/entries.txt.
#
# certify: for each module, `certify --bridge <function> <arguments>... <Module>` (the binary of
#   `lake build certify`) certifies the module and writes the bridge module BridgeCertify.<tag> (the literals, the
#   statement <function>.codegen.bridge.Runs at every argument and its Lean proof from
#   <function>.codegen.total) to build/bridge/certify/lean; the log is
#   build/bridge/certify/log/certify-<tag>.log.  The Lake build must have the module's imports.
# rocq: generate.py writes one Rocq instance of the joined theorem per request
#   (build/bridge/certify/rocq/Certify<i>_<name>.v) and build/bridge/certify/compose.sh, the copy
#   of compose/run.sh with the bridge modules exported (statements and literals only)
#   and the instances compiled after ToneEntry.v, each with its Print Assumptions checked in fail
#   mode against compose/trusted-assumptions.txt; then it runs that copy, which compiles the Lean
#   entries module with evidence.py run (the log names the sha256 of the artifact manifest
#   of the module and of its whole import closure, see olean.py manifest and evidence.py).  The variables are those
#   of compose/run.sh (LEAN4EXPORT, LEAN_IMPORT, COMPCERT_TREE; rocq on PATH).  The import is in
#   Error Mode Fail.  Logs: build/bridge/certify/compose/log/.
# all: certify, then rocq.
# frontend: the front-end phase of the row compose, after c4.sh and c5.sh
#   --table and before release: when a row has the admitted-call form, generate.py --frontend's
#   build/bridge/certify/frontend.sh, which compiles compose/FrontendTable.v at the row compose's
#   Bridge.ImportStep (the function frontend below; rows.sh runs it as its stage frontend).
# release: the release record build/bridge/certify/release.txt (release.py;
#   README.md here, "The release record"): for every row of the table that c5.sh reads
#   (C5_CERTIFY_TABLE, default audit/bridge/certify/entries.txt) one column per item of
#   FrontendEntry.entry_compiled at the row: the Lean run theorem BridgeCertifyEntry.<S>_runs of
#   the rocq stage (checked when the hashes of its log's evidence block are those of the files
#   now) and its bind to the statement <S>_Runs that Rocq imports (log/bind-certify.log of
#   evidence.py bind; the premise Box Runs stays a hypothesis), the five kernel-checked
#   lemmas of build/frontend/c4/Entry<rowid>.v that audit/bridge/frontend/c5.sh --table writes
#   after C0 and c4.sh, the conditional theorem <tag>_entry_compiled (its raw Print Assumptions
#   log rechecked against the current allow-list, each .vo against all its inputs), the
#   compilation equation (open, or discharged by a named Qed theorem), the release application
#   and the assembly theorem (every premise discharged, or conditional).  The release
#   application: release.py --generate writes build/bridge/certify/release/
#   Release<rowid>.v for every row whose five checks are kernel-checked, the theorem
#   <tag>_release: FrontendEntry.entry_compiled applied at exactly those five lemmas, with Box
#   Runs and the compilation equation as its only hypotheses; this stage compiles each file and
#   its Print Assumptions (the PA_ and LOC_ files of c5.sh's pa_row) with c5.sh's options
#   (LEAN_IMPORT, COMPCERT_TREE, rocq on PATH; Bridge.* in build/bridge/certify/compose, as for
#   the certify rows, Frontend.* in build/frontend/c4) and -R build/bridge/certify/release
#   Release, then
#   release.py --apply records each in fail mode against RELEASE_TRUSTED (default the
#   concatenation of TRUSTED_ASSUMPTIONS or compose/trusted-assumptions.txt with
#   frontend/compiler-statement.txt, the content of compose/run.sh's log/trusted-compiled.txt).
#   Exit 0 when every row has the conditional theorem, the Lean run theorem bound to its
#   premise, the five checks and the release application (which does not discharge a premise), 1
#   when some row lacks one, 3 when a generated row's application fails, 2 on inconsistent inputs.  It runs Rocq (one job
#   at a time): run it after compose/run.sh's c5 block (or c5.sh --table), not as part of all,
#   which runs before the C files exist.
#
# CERTIFY_JOBS=<n> (1 to 8, default 1): the certify stage runs the calls of up to n modules at once,
#   started in the order of the modules, each with its log as with 1, and no call starts after one
#   has failed; the lines of the logs are then printed in the order of the modules, and the first
#   failed module in that order ends the run with its first failing step, its FAILED line and exit
#   1, as with 1: the modules after it lose their logs and bridge modules.  So the lines (TIME_ aside),
#   the exit status and the files under build/bridge/certify are those of a run with 1.  The
#   certify binary is built first (`lake build certify`) and run directly at every n.
#
# The instances admit every external function (entry_check at R := fun _ _ _ _ => true) and take
# the run at Bridge.External.no_runtime (External.v), whose external calls never step: they cover
# every checked program whose run calls no runtime function (Runs quantifies over every runtime).
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
# The joined theorem of compose/ShortPath.v that each instance applies.
joined=entry_runs_arguments
work=build/bridge/certify
stage=${1:?usage: run.sh certify|rocq|all [<Module> <function> <arguments>]... or run.sh frontend|release}
shift
defaults=0
if [ $# -eq 0 ]; then
  set -- LeanCodegen.EndToEnd.ToneOf.Source LeanCodegen.EndToEnd.ToneOf.tone uint8:1 \
    LeanCodegen.EndToEnd.Examples.Cases LeanCodegen.EndToEnd.Examples.classify uint8:0,uint8:1,uint32:5,uint32:7 \
    LeanCodegen.EndToEnd.Examples LeanCodegen.EndToEnd.Examples.answer uint32:3 \
    LeanCodegen.EndToEnd.Examples LeanCodegen.EndToEnd.Examples.addOne uint32:3 \
    LeanCodegen.EndToEnd.Examples LeanCodegen.EndToEnd.Examples.identity uint32:3 \
    Init.System.Uri System.Uri.UriEscape.letterA - \
    Init.System.Uri System.Uri.UriEscape.letterF - \
    Init.System.Uri System.Uri.UriEscape.lettera - \
    Init.System.Uri System.Uri.UriEscape.letterf - \
    Init.System.Uri System.Uri.UriEscape.nine - \
    Init.System.Uri System.Uri.UriEscape.zero - \
    Init.System.FilePath System.FilePath.extSeparator - \
    Std.Time.Zoned.Database.Basic Std.Time.TimeZone.convertUt uint8:1 \
    Std.Time.Zoned.Database.Basic Std.Time.TimeZone.convertWall uint8:1 \
    LeanCodegenTest.Codegen.Calls LeanCodegenTest.Codegen.Calls.usePick uint8:1,uint8:5
  defaults=1
fi
[ $(($# % 3)) -eq 0 ] || { echo "run.sh: the requests are triples <Module> <function> <arguments>"; exit 1; }
requests="$*"

# Bridge.tagOf: each character that is not an ASCII letter or digit as _<hex>_ (. is _2e_).
tag() { python3 -c 'import re, sys; print(re.sub(r"[^A-Za-z0-9]", lambda m: "_%x_" % ord(m.group()), sys.argv[1]))' "$1"; }

certify() {
  parallel=${CERTIFY_JOBS:-1}
  case $parallel in [1-8]) ;; *) echo "run.sh: CERTIFY_JOBS=$parallel, not 1 to 8"; exit 1 ;; esac
  # The binary is built once and run directly at every CERTIFY_JOBS (`lake exe` takes the Lake lock
  # at each call); the build's lines are printed only when it fails.
  out=$(lake build certify 2>&1) || { printf '%s\n' "$out" | tail -20; echo "run.sh: lake build certify: FAILED"; exit 1; }
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  sources="$(lake env lean --print-prefix)/src/lean"
  rm -rf "$work/lean" "$work/log" "$work/jobs"
  mkdir -p "$work/lean" "$work/log" "$work/jobs"
  modules=$(printf '%s\n' $requests | awk 'NR % 3 == 1' | sort -u)
  started=""
  for module in $modules; do
    if [ "$parallel" -eq 1 ]; then
      call "$module" "$(tag "$module")"
      started="$started $module"
      report "$module"
      continue
    fi
    while [ "$(running)" -ge "$parallel" ]; do sleep 2; done
    first_failed > /dev/null && break
    call "$module" "$(tag "$module")" &
    started="$started $module"
  done
  [ "$parallel" -gt 1 ] || { rm -rf "$work/jobs"; return; }
  wait
  # A failed call ends the run at the first failed module in the order of the modules, as with
  # CERTIFY_JOBS=1: the modules after it (started beside it) lose their logs and bridge modules.
  failed=$(first_failed) || failed=""
  if [ -n "$failed" ]; then
    after=0
    for module in $started; do
      t=$(tag "$module")
      if [ "$after" = 1 ]; then
        # A run's temporary bridge module is `<tag>.olean.<run>.part`.
        rm -f "$work/log/certify-$t.log" "$work/lean/BridgeCertify/$t.olean" \
          "$work/lean/BridgeCertify/$t.olean."*.part \
          "$work/lean/BridgePartial/$t.olean" "$work/lean/BridgePartial/$t.olean."*.part
      fi
      [ "$module" = "$failed" ] && after=1
    done
  fi
  for module in $started; do report "$module"; done
  rm -rf "$work/jobs"
}

# running: the number of started calls without an exit status.
running() {
  n=0
  for m in $started; do [ -f "$work/jobs/$(tag "$m").code" ] || n=$((n + 1)); done
  echo "$n"
}

# first_failed: the first started module, in the order of the modules, whose call has an exit status
# other than 0 (printed; the status is 0 when there is one, 1 otherwise).
first_failed() {
  for m in $started; do
    f="$work/jobs/$(tag "$m").code"
    if [ -f "$f" ] && [ "$(cat "$f")" -ne 0 ]; then echo "$m"; return 0; fi
  done
  return 1
}

# call <module> <tag>: certify --bridge on the requests of <module>, its log in
# $work/log/certify-<tag>.log and its exit status in $work/jobs/<tag>.code (written last, by a
# rename).
call() {
  flags=$(printf '%s\n' $requests | awk -v m="$1" '
    NR % 3 == 1 { keep = ($0 == m) } NR % 3 == 2 && keep { f = $0 } NR % 3 == 0 && keep { printf " --bridge %s %s", f, $0 }')
  code=0
  # shellcheck disable=SC2086
  # A module of the repository runs from the root, a module of the toolchain from its sources
  # (as measure/measure.sh runs them). certify reads the module's source at <path>.lean or
  # tests/<path>.lean of its working directory (`sourceOf`, LeanCodegenCertify/CompCert.lean:61),
  # so a module of the test library outside audit/corpus/repository.txt runs from the root too
  # (ROWS: LeanCodegenTest.Codegen.Calls, the usePick row).
  path="$(echo "$1" | tr . /).lean"
  if grep -qx "$1" audit/corpus/repository.txt || [ -f "$path" ] || [ -f "tests/$path" ]; then
    /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB "$root/.lake/build/bin/certify" $flags --bridge-dir "$work/lean" "$1" \
      > "$work/log/certify-$2.log" 2>&1 || code=$?
  else
    (cd "$sources" && /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB "$root/.lake/build/bin/certify" $flags \
      --bridge-dir "$root/$work/lean" "$1") > "$work/log/certify-$2.log" 2>&1 || code=$?
  fi
  echo "$code" > "$work/jobs/$2.code.part"
  mv "$work/jobs/$2.code.part" "$work/jobs/$2.code"
}

# report <module>: the lines of the log of <module>; exit 1 when its call failed.
report() {
  t=$(tag "$1")
  log="$work/log/certify-$t.log"
  code=$(cat "$work/jobs/$t.code")
  # The exit status decides: certify exits 0 only when every request is bridged and it wrote
  # BridgeCertify.<tag>; a refused request (a partial module goes to BridgePartial.<tag>, which
  # compose never imports) or a failed step exits non-zero, and this stops.
  # At every CERTIFY_JOBS a failed run removes the bridge module directories that are left empty.
  if [ "$code" -ne 0 ]; then
    rm -rf "$work/jobs"
    rmdir "$work/lean/BridgeCertify" "$work/lean/BridgePartial" 2>/dev/null || true
    grep '^bridge .*: refused: \|^bridge summary\|certify --bridge:' "$log" || tail -20 "$log"
    echo "certify --bridge $1: FAILED, exit $code (log: $log)"; exit 1
  fi
  grep '^bridge \|^kernel checked\|^check of\|^axioms of\|^wrote \|^TIME_' "$log"
  echo "certify --bridge $1: ok"
}

rocq() {
  # shellcheck disable=SC2086
  python3 audit/bridge/certify/generate.py "$work" "$joined" $requests
  sh "$work/compose.sh"
  # The entries of the default requests are the input of audit/bridge/frontend/c5.sh.
  if [ "$defaults" = 1 ]; then
    cp "$work/entries.txt" audit/bridge/certify/entries.txt
    echo "entries: audit/bridge/certify/entries.txt, $(wc -l < audit/bridge/certify/entries.txt) lines"
  fi
}

# The front-end phase of the row compose, between c5.sh --table and release: when
# a row of build/frontend/c4 has the admitted-call form (its Entry<id>.v defines `adm`: c5.sh --table at
# C5_ADM=1), generate.py --frontend writes $work/frontend.sh from compose/run.sh and FRONTEND_HELPERS
# (helper_exports.sh's directory, default build/helper-exports), and frontend.sh compiles
# compose/FrontendTable.v and its Require closure at the row compose's own Bridge.ImportStep
# ($work/compose), then big_nat_satisfiable's Print Assumptions in fail mode: the compiled witness that
# release.py --witness reads (release below).  Run after c4.sh and c5.sh --table at
# BRIDGE_BUILD=$work/compose.  With no row of that form it prints `frontend: not run` and compiles
# nothing; its exit is frontend.sh's (generate.py's when it refuses).
frontend() {
  rm -f "$work/frontend.sh"
  fe_rows=$(grep -l '^Definition adm ' build/frontend/c4/Entry*.v 2>/dev/null | wc -l)
  if [ "$fe_rows" -eq 0 ]; then
    echo "frontend: not run (no row of the admitted-call form in build/frontend/c4)"
    return 0
  fi
  fe_helpers=$(cd "${FRONTEND_HELPERS:-build/helper-exports}" 2>/dev/null && pwd) ||
    { echo "frontend: no directory ${FRONTEND_HELPERS:-build/helper-exports} (FRONTEND_HELPERS: helper_exports.sh's directory)"; return 1; }
  echo "frontend: $fe_rows rows of the admitted-call form in build/frontend/c4; HelperExports sources from $fe_helpers"
  python3 audit/bridge/certify/generate.py --frontend "$work" "$fe_helpers" || return 1
  FRONTEND_HELPERS=$fe_helpers sh "$work/frontend.sh"
}

release() {
  rel=$work/release
  rm -rf "$rel" "$work/release.txt"
  mkdir -p "$rel"
  if [ -n "${RELEASE_TRUSTED-}" ]; then
    rel_list=$RELEASE_TRUSTED
  else
    rel_list=$rel/trusted-compiled.txt
    cat "${TRUSTED_ASSUMPTIONS:-audit/bridge/compose/trusted-assumptions.txt}" audit/bridge/frontend/compiler-statement.txt > "$rel_list"
  fi
  # A row of the admitted-call form has three more premises on its list of external
  # functions; release.py reads their satisfiability witness, compose/FrontendTable.v's big_nat_satisfiable,
  # from compiled evidence only: the compose work directory RELEASE_WITNESS (default
  # $work/compose, the row compose, where $work/frontend.sh of generate.py --frontend compiles FrontendTable.v
  # after c4.sh and c5.sh --table), its FrontendTable.v the reviewed source by sha256, its .vo with
  # fresh inputs and its Print Assumptions log rechecked (release.py --witness, the comment ADM there).  The
  # row's Sat file loads that Bridge.FrontendTable (HelperExports.<P> from $work/helper-exports), and
  # release.py binds the row by its theorem <tag>_adm_sat, one kernel check.
  set -- --entries "${C5_CERTIFY_TABLE:-audit/bridge/certify/entries.txt}" --c4 build/frontend/c4 --certify "$work" \
    --trusted "$rel_list" --witness "${RELEASE_WITNESS:-$work/compose}"
  rel_rc=0
  python3 audit/bridge/certify/release.py "$@" --generate "$rel" > "$rel/generate.txt" 2>&1 || rel_rc=$?
  cat "$rel/generate.txt"
  [ "$rel_rc" -eq 0 ] || return "$rel_rc"
  if [ -s "$rel/rows.txt" ]; then
    plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
    tree=${COMPCERT_TREE:?set COMPCERT_TREE to a CompCert 3.18 tree with its .vo files built}
    includes="-Q $plugin/src LeanImport -I $plugin/src -R $(cd "$work/compose" && pwd) Bridge"
    includes="$includes -R $(cd build/frontend/c4 && pwd) Frontend -R . Release"
    for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
      includes="$includes -R $tree/$dir compcert.$dir"
    done
    includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
    if [ -d "$work/helper-exports" ]; then
      includes="$includes -R $(cd "$work/helper-exports" && pwd) HelperExports"
    fi
    # `command rocq`: the Rocq binary, not the rocq stage of this script.
    while read -r rel_f rel_name; do
      rel_key=${rel_f}_$rel_name
      # shellcheck disable=SC2086
      if ! (cd "$rel" && command rocq compile -w -all $includes "$rel_f.v") > "$rel/$rel_f.out" 2>&1; then
        echo "release: $rel_f.v does not compile (see $rel/$rel_f.out)"
        continue
      fi
      printf 'Require Release.%s.\nCheck Release.%s.%s.\nPrint Assumptions Release.%s.%s.\n' \
        "$rel_f" "$rel_f" "$rel_name" "$rel_f" "$rel_name" > "$rel/PA_$rel_key.v"
      # shellcheck disable=SC2086
      if ! (cd "$rel" && command rocq compile -w -all $includes "PA_$rel_key.v") > "$rel/PA_$rel_key.log" 2>&1; then
        echo "release: PA_$rel_key.v does not compile (see $rel/PA_$rel_key.log)"
        continue
      fi
      python3 audit/bridge/scripts/check_assumptions.py --locate-queries "$rel_list" "$rel/PA_$rel_key.log" ImportStep |
        sed "1s/.*/Require Release.$rel_f./" > "$rel/LOC_$rel_key.v"
      : > "$rel/LOC_$rel_key.log"
      if grep -q '^Locate ' "$rel/LOC_$rel_key.v"; then
        # shellcheck disable=SC2086
        (cd "$rel" && command rocq compile -w -all $includes "LOC_$rel_key.v") > "$rel/LOC_$rel_key.log" 2>&1 ||
          echo "release: LOC_$rel_key.v does not compile (see $rel/LOC_$rel_key.log)"
      fi
      echo "release: $rel_f.v and its Print Assumptions compiled"
    done < "$rel/rows.txt"
  fi
  python3 audit/bridge/certify/release.py "$@" --apply "$rel" --out "$work/release.txt"
}

case $stage in
  certify) certify ;;
  rocq) rocq ;;
  all) certify; rocq ;;
  frontend) frontend ;;
  release) release ;;
  *) echo "run.sh: unknown stage $stage (certify, rocq, all, frontend or release)"; exit 1 ;;
esac
