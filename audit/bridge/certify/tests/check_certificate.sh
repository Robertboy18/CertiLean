#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The regressions of certify --emit-certificate's publication
# (the entry certificate):
#
#   audit/bridge/certify/tests/check_certificate.sh <certify binary> <work directory> [<parts>]
#
# with LEAN_PATH the search path of the Lake build (tests/run.sh runs it so; else lake env's).
# <parts> (default "written entry calls module": every case below) names the parts to run: written
# (the cases written and failed, at one .olean of BridgeWide and one certificate directory), entry,
# calls, and module (the cases module and module-pin). The parts share no file but the work
# directory's olean/ (only written uses it), so a run of each part at its own work directory checks
# what one run of all does (tests/run.sh runs them as four groups, SPEED P3). In
# the work directory (removed first), the .olean of wide/BridgeWide.lean, a module that does not
# run certify_codegen, so that each certificate the files name is one of certify's own run; then
#
# written: certify --bridge BridgeWide.grow uint32:7 --emit-certificate <work>/certificate
#   BridgeWide exits 0 and publishes <work>/certificate/BridgeWide_2e_grow.lean with the manifest
#   BridgeWide_2e_grow.json: the sha256 of the file, the exit code 0, the request (function,
#   constant, arguments), the module BridgeWide (its source and .olean with their sha256), the tool
#   (path, sha256, tree) and the fresh consumer's exit 0 with no error; the file imports
#   LeanCodegen.Tactic.Codegen.Certify and BridgeWide alone, no BridgeCertify module (the
#   generated constants are replaced by their values), and elaborates again here with a search path
#   that has no bridge directory; nothing is left in <work>/certificate/.staging. The row (route
#   calls) is not one of the fragment; it gets the module
#   form with one lean.h link (its body calls lean.h's lean_uint32_to_usize, the header row of
#   UInt32.toUSize): the line "entry certificate BridgeWide.grow: staged ...: module form, 1
#   functions, fuel <d>, 1 lean.h links; ..." after a fresh consumer elaborated it,
#   BridgeWide_2e_grow.entry.lean published, importing LeanCodegen.Tactic.Codegen.Certify,
#   LeanCodegen.EndToEnd.EntryCheck and BridgeWide, and the manifest's entry names it with its
#   sha256.
# failed: the same request and --bridge BridgeWide.one uint32:1 (a Float result, refused) at the
#   same directory: grow's file is staged, the run exits 1, and neither grow's certificate, its
#   entry certificate nor its manifest is left (removed before the run, not published by it), nor a
#   staged file.
# entry: certify --bridge LeanCodegen.EndToEnd.Examples.classify uint8:0,uint8:1,uint32:5,uint32:7
#   --emit-certificate <work>/entry LeanCodegen.EndToEnd.Examples.Cases (from the root; a row of
#   the fragment) exits 0 and publishes, beside the row's certificate and manifest, its entry
#   certificate LeanCodegen_2e_EndToEnd_2e_Examples_2e_classify.entry.lean after the fresh
#   consumer elaborated it: the manifest's entry names the file with its sha256, which its consumer
#   record (exit 0, no error) has too; the file imports LeanCodegen.Tactic.Codegen.Certify,
#   LeanCodegen.EndToEnd.EntryCheck and the module, decides checked_eq by decide +kernel, states
#   runs, and elaborates again here; nothing is left in <work>/entry/.staging.
# calls (ROWS c1): the same for certify --bridge
#   LeanCodegenTest.Codegen.ExternAlias.addAlias uint32:3,uint32:4 --emit-certificate <work>/calls
#   LeanCodegenTest.Codegen.ExternAlias (route calls: its C body calls lean.h's lean_uint32_add
#   through the user @[extern] alias myAdd of UInt32.add, which has no header row, so the module
#   form is not written: "the body calls no other function of its module and no function of
#   lean.h"), whose entry certificate has the calls form: it imports
#   LeanCodegen.EndToEnd.EntryCheck.Calls in place of LeanCodegen.EndToEnd.EntryCheck, its staged
#   line says "calls form, fuel <n>", and runs is EntryCheck.Calls.check_sound at checked_eq.
# module: the same for certify --bridge
#   LeanCodegenTest.Codegen.Calls.usePick uint8:1,uint8:5 --emit-certificate <work>/module
#   LeanCodegenTest.Codegen.Calls (usePick calls the internal function pick twice, not a row of the
#   fragment), whose entry certificate has the module form: the route EntryCheck.Route.module at the
#   module certificate that certify generates from the compiled module (Certificate.moduleForm: the
#   members usePick and pick, each with its body witness), it imports LeanCodegen.EndToEnd.EntryCheck,
#   its staged line says "module form, <n> functions, fuel <d>", and runs is EntryCheck.check_sound at
#   checked_eq.
# module-pin: the certificate of the case module is the committed row
#   module/LeanCodegenEntryCertificate/<tag>.lean byte for byte, its certify lines (normalized) are the
#   pin module/<tag>.expected, and #print axioms of its theorem runs lists only propext,
#   Classical.choice and Quot.sound.
#
# Prints PASS <name> or FAIL <name>: <reason> for each and the count; exits 1 when one fails.
set -eu

[ $# -eq 2 ] || [ $# -eq 3 ] ||
  { echo "usage: check_certificate.sh <certify binary> <work directory> [<parts>]"; exit 2; }
certify=$1
work=$2
parts=${3:-written entry calls module}
for part in $parts; do
  case $part in
    written | entry | calls | module) ;;
    *) echo "check_certificate.sh: the part $part is not one of written, entry, calls and module"; exit 2 ;;
  esac
done
# has <part>: whether <part> is one of the parts to run.
has() { case " $parts " in *" $1 "*) return 0 ;; esac; return 1; }
root=$(cd "$(dirname "$0")/../../../.." && pwd)
tests=$root/audit/bridge/certify/tests
lean_path=${LEAN_PATH:-$(cd "$root" && lake env printenv LEAN_PATH)}
rm -rf "$work"
mkdir -p "$work/olean"
failed=0 passed=0
pass() { echo "PASS $1"; passed=$((passed + 1)); }
fail() { echo "FAIL $1: $2"; failed=$((failed + 1)); }

# run <name> <arguments>...: certify in wide/ with $work/olean on the search path; the exit code
# in $code, the output in $work/<name>.log.
run() {
  name=$1
  shift
  code=0
  (cd "$tests/wide" && LEAN_PATH="$work/olean:$lean_path" \
    /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB "$certify" "$@") > "$work/$name.log" 2>&1 || code=$?
  echo "$name: exit $code, $(grep '^TIME_' "$work/$name.log" | tail -1)"
  grep '^certificate' "$work/$name.log" | cut -c1-400 || true
}

d=$work/certificate
c=$d/BridgeWide_2e_grow.lean
m=$d/BridgeWide_2e_grow.json
manifest_check() {
  python3 - "$c" "$m" <<'PY'
import hashlib, json, os, sys
cert, manifest = sys.argv[1], sys.argv[2]
data = json.load(open(manifest))
digest = hashlib.sha256(open(cert, 'rb').read()).hexdigest()
problems = []
def want(ok, what):
    if not ok:
        problems.append(what)
want(data.get('sha256') == digest, f"sha256 {data.get('sha256')} is not the file's {digest}")
want(data.get('exitCode') == 0, "exitCode is not 0")
request = data.get('request') or {}
want(request.get('function') == 'BridgeWide.grow', "request.function")
want(request.get('arguments') == ['uint32:7'], "request.arguments")
want(request.get('imports') == ['LeanCodegen.Tactic.Codegen.Certify', 'BridgeWide'], "request.imports")
module = data.get('module') or {}
want(module.get('name') == 'BridgeWide', "module.name")
source = module.get('source') or {}
want(source.get('path', '').endswith('wide/BridgeWide.lean'), "module.source.path")
want(source.get('sha256') == hashlib.sha256(open(source.get('path', '/dev/null'), 'rb').read()).hexdigest()
     if source.get('path') else False, "module.source.sha256")
want(len((module.get('olean') or {}).get('sha256', '')) == 64, "module.olean.sha256")
tool = data.get('tool') or {}
want(len(tool.get('sha256', '')) == 64 and tool.get('path', '').endswith('certify'), "tool")
want('tree' in tool and 'treeChanged' in tool, "tool.tree")
consumer = data.get('consumer') or {}
want(consumer.get('exitCode') == 0 and consumer.get('errors') == 0, "consumer")
entry = data.get('entry') or {}
entry_file = cert[:-len('.lean')] + '.entry.lean'
entry_digest = (hashlib.sha256(open(entry_file, 'rb').read()).hexdigest()
                if os.path.exists(entry_file) else None)
entry_consumer = entry.get('consumer') or {}
want(entry.get('certificate') == entry_file, f"entry.certificate {entry.get('certificate')} is not {entry_file}")
want(entry_digest is not None and entry.get('sha256') == entry_digest, "entry.sha256 is not the entry file's")
want(entry_consumer.get('sha256') == entry_digest and entry_consumer.get('exitCode') == 0
     and entry_consumer.get('errors') == 0, "entry.consumer is not exit 0 with no error at the file's sha256")
if problems:
    print("manifest: " + "; ".join(problems))
    sys.exit(1)
PY
}
# The part written: the cases written and failed.
if has written; then
  LEAN_PATH="$lean_path" lean -R "$tests/wide" -o "$work/olean/BridgeWide.olean" \
    "$tests/wide/BridgeWide.lean" > "$work/olean.log" 2>&1 ||
    { cat "$work/olean.log"; echo "FAIL certificate: the .olean of BridgeWide"; exit 1; }
  run written --bridge BridgeWide.grow uint32:7 --bridge-dir "$work/bridge" --emit-certificate "$d" \
    BridgeWide
  again=0
  if [ -f "$c" ]; then
    LEAN_PATH="$lean_path:$work/olean" lean "$c" > "$work/written-elab.log" 2>&1 || again=$?
  fi
  if [ "$code" -ne 0 ]; then
    fail written "exit $code"
  elif [ ! -f "$c" ] || [ ! -f "$m" ]; then
    fail written "no certificate or no manifest published"
  elif ! grep -q '^certificate BridgeWide[.]grow: fresh consumer: lean .*: exit 0, 0 error(s), ' "$work/written.log"; then
    fail written "no fresh consumer line with exit 0"
  elif ! grep -q '^certificate BridgeWide[.]grow: published ' "$work/written.log"; then
    fail written "no published line"
  elif [ "$(grep '^import ' "$c" | tr '\n' ' ')" != "import LeanCodegen.Tactic.Codegen.Certify import BridgeWide " ]; then
    fail written "the imports are $(grep '^import ' "$c" | tr '\n' ' ')"
  elif [ "$again" -ne 0 ] || grep -q ': error' "$work/written-elab.log"; then
    head -5 "$work/written-elab.log"
    fail written "the published file does not elaborate without the bridge directory (exit $again)"
  elif ! grep -q '^entry certificate BridgeWide[.]grow: staged [^ ]*: module form, 1 functions, fuel [0-9]*, 1 lean.h links; certificate ' "$work/written.log"; then
    fail written "no staged line of the module-form entry certificate with 1 lean.h link"
  elif ! grep -q '^entry certificate BridgeWide[.]grow: published ' "$work/written.log"; then
    fail written "no published line of the entry certificate"
  elif [ "$(grep '^import ' "$d/BridgeWide_2e_grow.entry.lean" 2>/dev/null | tr '\n' ' ')" != "import LeanCodegen.Tactic.Codegen.Certify import LeanCodegen.EndToEnd.EntryCheck import BridgeWide " ]; then
    fail written "the entry certificate's imports are $(grep '^import ' "$d/BridgeWide_2e_grow.entry.lean" 2>/dev/null | tr '\n' ' ')"
  elif [ -n "$(ls -A "$d/.staging" 2>/dev/null)" ]; then
    fail written "staged files are left"
  elif ! manifest_check; then
    fail written "the manifest does not bind the file to the run"
  else
    pass written
  fi

  run failed --bridge BridgeWide.grow uint32:7 --bridge BridgeWide.one uint32:1 \
    --bridge-dir "$work/bridge" --emit-certificate "$d" BridgeWide
  if [ "$code" -eq 0 ]; then
    fail failed "exit 0"
  elif ! grep -q '^certificate BridgeWide[.]grow: staged ' "$work/failed.log"; then
    fail failed "grow's file is not staged: the run does not fail after the export"
  elif [ -e "$c" ] || [ -e "$m" ] || [ -e "$d/BridgeWide_2e_grow.entry.lean" ]; then
    fail failed "a certificate, an entry certificate or a manifest of grow is left: $(ls "$d")"
  elif [ -n "$(ls -A "$d/.staging" 2>/dev/null)" ]; then
    fail failed "staged files are left: $(ls -A "$d/.staging")"
  elif ! grep -q "^certificates: none published: the run exits $code" "$work/failed.log"; then
    fail failed "no line that none is published"
  else
    pass failed
  fi
fi

# entry_case <case> <function> <arguments> <module> <check module> <form> <consumer>: certify
# --bridge <function> <arguments> --emit-certificate <work>/<case> <module> from the root exits 0
# and publishes the entry certificate of the form <form> (a pattern of its staged line), which
# imports LeanCodegen.Tactic.Codegen.Certify, <check module> and <module>, whose header says
# <consumer> (the fragment form: the Rocq consumer's vm_compute; the calls form and the module form:
# no Rocq consumer yet) and which the manifest binds.
entry_case() {
  name=$1 function=$2 arguments=$3 module=$4 check_module=$5 form=$6 consumer=$7
  e=$work/$name
  et=$(printf '%s' "$function" | sed 's/[.]/_2e_/g')
  ef=$e/$et.entry.lean
  pattern=$(printf '%s' "$function" | sed 's/[.]/[.]/g')
  sound=_root_.$(printf '%s.check_sound' "$check_module" | sed 's/[^.]*/«&»/g')
  code=0
  (cd "$root" && LEAN_PATH="$lean_path" /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB "$certify" \
    --bridge "$function" "$arguments" \
    --bridge-dir "$work/$name-bridge" --emit-certificate "$e" "$module") \
    > "$work/$name.log" 2>&1 || code=$?
  echo "$name: exit $code, $(grep '^TIME_' "$work/$name.log" | tail -1)"
  grep '^certificate\|^entry certificate' "$work/$name.log" | cut -c1-400 || true
  again=0
  if [ -f "$ef" ]; then
    LEAN_PATH="$lean_path" /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB lean "$ef" \
      > "$work/$name-elab.log" 2>&1 || again=$?
    echo "$name: elaborated again: exit $again, $(tail -1 "$work/$name-elab.log")"
  fi
  imports="import LeanCodegen.Tactic.Codegen.Certify import $check_module import $module "
  if [ "$code" -ne 0 ]; then
    fail "$name" "exit $code"
  elif [ ! -f "$ef" ] || [ ! -f "$e/$et.lean" ] || [ ! -f "$e/$et.json" ]; then
    fail "$name" "no entry certificate, certificate or manifest published: $(ls "$e")"
  elif ! grep -q "^entry certificate $pattern: staged [^ ]*: $form; certificate " "$work/$name.log"; then
    fail "$name" "no staged line of the entry certificate of the form '$form'"
  elif ! grep -q "^entry certificate $pattern: fresh consumer: lean .*: exit 0, 0 error(s), " "$work/$name.log"; then
    fail "$name" "no fresh consumer line of the entry certificate with exit 0"
  elif ! grep -q "^entry certificate $pattern: published " "$work/$name.log"; then
    fail "$name" "no published line of the entry certificate"
  elif [ "$(grep '^import ' "$ef" | tr '\n' ' ')" != "$imports" ]; then
    fail "$name" "the imports are $(grep '^import ' "$ef" | tr '\n' ' ')"
  elif ! grep -q '^theorem .*checked_eq' "$ef" || ! grep -q '^  decide +kernel$' "$ef" ||
      ! grep -q '^theorem .*runs' "$ef" || ! grep -qF "  $sound " "$ef"; then
    fail "$name" "no checked_eq by decide +kernel or no runs theorem by $check_module.check_sound"
  elif ! grep -qF "$consumer" "$ef"; then
    fail "$name" "the header does not say '$consumer'"
  elif [ "$again" -ne 0 ] || grep -q ': error' "$work/$name-elab.log"; then
    head -5 "$work/$name-elab.log"
    fail "$name" "the published entry certificate does not elaborate again (exit $again)"
  elif [ -n "$(ls -A "$e/.staging" 2>/dev/null)" ]; then
    fail "$name" "staged files are left: $(ls -A "$e/.staging")"
  elif ! entry_check "$ef" "$e/$et.json"; then
    fail "$name" "the manifest does not bind the entry certificate"
  else
    pass "$name"
  fi
}
entry_check() {
  python3 - "$1" "$2" <<'PY'
import hashlib, json, sys
entry, manifest = sys.argv[1], sys.argv[2]
data = json.load(open(manifest))
digest = hashlib.sha256(open(entry, 'rb').read()).hexdigest()
record = data.get('entry') or {}
consumer = record.get('consumer') or {}
problems = []
if record.get('certificate') != entry:
    problems.append(f"entry.certificate {record.get('certificate')} is not {entry}")
if record.get('sha256') != digest:
    problems.append(f"entry.sha256 {record.get('sha256')} is not the file's {digest}")
if consumer.get('sha256') != digest:
    problems.append(f"entry.consumer.sha256 {consumer.get('sha256')} is not the file's")
if consumer.get('exitCode') != 0 or consumer.get('errors') != 0:
    problems.append("entry.consumer is not exit 0 with no error")
print(f"entry: {entry.rsplit('/', 1)[-1]}: sha256 {digest}, run {data.get('run')}")
if problems:
    print("entry manifest: " + "; ".join(problems))
    sys.exit(1)
PY
}
if has entry; then
  entry_case entry LeanCodegen.EndToEnd.Examples.classify uint8:0,uint8:1,uint32:5,uint32:7 \
    LeanCodegen.EndToEnd.Examples.Cases LeanCodegen.EndToEnd.EntryCheck 'fragment [A-Za-z]*' \
    "\`checked\` is the term of the Rocq consumer's \`vm_compute\`"
fi
if has calls; then
  entry_case calls LeanCodegenTest.Codegen.ExternAlias.addAlias uint32:3,uint32:4 \
    LeanCodegenTest.Codegen.ExternAlias LeanCodegen.EndToEnd.EntryCheck.Calls \
    'calls form, fuel [0-9]*' \
    'no Rocq consumer evaluates the calls form yet'
fi

# module-pin: the entry certificate of the case module is byte for byte the
# committed row module/LeanCodegenEntryCertificate/<tag>.lean (module/certs.txt; tests/check_module_row.py
# checks the record without Lean), its certify lines (check_module_row.py --normalize: the directory of
# --emit-certificate as <E>, the staging directory as .staging/<run>, the milliseconds as <ms>) are the
# row's pin module/<tag>.expected, and its theorem runs depends on no axiom beyond propext,
# Classical.choice and Quot.sound (#print axioms appended to a copy of the file, which lean elaborates).
module_pin() {
  function=LeanCodegenTest.Codegen.Calls.usePick
  et=$(printf '%s' "$function" | sed 's/[.]/_2e_/g')
  row=$root/audit/bridge/certify/module
  ef=$work/module/$et.entry.lean
  if [ ! -f "$ef" ]; then
    fail module-pin "no entry certificate $ef"
    return
  fi
  python3 "$tests/check_module_row.py" --normalize "$work/module.log" "$function" > "$work/module-pin.txt"
  runs=_root_.$(printf '%s' "LeanCodegenEntryCertificate.$function.runs" | sed 's/[^.]*/«&»/g')
  { cat "$ef"; printf '\n#print axioms %s\n' "$runs"; } > "$work/module-axioms.lean"
  code=0
  LEAN_PATH="$lean_path" lean "$work/module-axioms.lean" > "$work/module-axioms.log" 2>&1 || code=$?
  axioms=$(tr '\n' ' ' < "$work/module-axioms.log" | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p')
  if [ -z "$axioms" ] && grep -q 'does not depend on any axioms' "$work/module-axioms.log"; then axioms=none; fi
  echo "module-pin: $(sha256sum "$ef" | cut -c1-16) (committed $(sha256sum "$row/LeanCodegenEntryCertificate/$et.lean" 2>/dev/null | cut -c1-16)); runs depends on axioms: [$axioms] (lean exit $code)"
  extra=$(printf '%s' "$axioms" | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -vxE 'propext|Classical\.choice|Quot\.sound|none' || true)
  if ! cmp -s "$ef" "$row/LeanCodegenEntryCertificate/$et.lean"; then
    fail module-pin "the entry certificate is not the committed row file ($row/LeanCodegenEntryCertificate/$et.lean)"
  elif ! diff "$row/$et.expected" "$work/module-pin.txt" > "$work/module-pin.diff"; then
    head -20 "$work/module-pin.diff"
    fail module-pin "the certify lines are not the pin $row/$et.expected"
  elif [ "$code" -ne 0 ] || [ -z "$axioms" ] || [ -n "$extra" ]; then
    head -5 "$work/module-axioms.log"
    fail module-pin "runs: lean exit $code, axioms [$axioms]"
  else
    pass module-pin
  fi
}
# The part module: the cases module and module-pin.
if has module; then
  entry_case module LeanCodegenTest.Codegen.Calls.usePick uint8:1,uint8:5 LeanCodegenTest.Codegen.Calls \
    LeanCodegen.EndToEnd.EntryCheck 'module form, [0-9]* functions, fuel [0-9]*' \
    'no Rocq consumer evaluates the module form yet'
  module_pin
fi

echo "certify --emit-certificate regressions: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
