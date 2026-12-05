#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The regression of two certify --emit-certificate runs on one function tag at once (also for
# the bridge directory):
#
#   audit/bridge/certify/tests/check_concurrent.sh <certify binary> <work directory> [<scenario>...]
#
# with LEAN_PATH the search path of the Lake build (else lake env's). In the work directory
# (removed first), the .olean files of twin/TwinA.lean and twin/TwinB.lean, two modules that
# define Twin.value with different bodies; each scenario starts run A, certify --bridge Twin.value
# uint32:3 --emit-certificate <work>/<scenario>/certificate TwinA, and run B, the same on TwinB,
# at the same time, each with its own --bridge-dir: the same tag Twin_2e_value, certificates of
# different bytes (scenario shared: both on TwinA with one --bridge-dir). The scenarios (default:
# all four):
#
# together: the two runs, uncontrolled. Both exit 0; the certificate left at the directory has the
#   sha256 of its manifest and of the manifest's consumer record, imports the module of the
#   manifest's request, and is the one whose sha256 the run that the manifest names (run) printed
#   for its fresh consumer; nothing is left in .staging.
# ordered: this script holds the directory's lock (flock of <directory>/.lock) from the moment both
#   runs have their staging directories (.staging/<pid>-<nonce>, after both start invalidations)
#   until both consumer records (.staging/<run>/Twin_2e_value.consumer) exist, and checks that
#   nothing is published yet and the two records name different sha256; then it stops B (SIGSTOP),
#   releases the lock, waits for A to exit 0 and checks A's published file against A's own consumer
#   record (sha256 of the file = manifest's sha256 = consumer's sha256, the manifest's run is A's
#   pid, its request's module is TwinA, its requestSha256 that of the record); then it resumes B,
#   which exits 0, and checks B's file against B's record in the same way.
# tamper: as ordered, but with the lock held it changes the bytes of A's staged certificate after
#   A's consumer checked them, and stops A; it releases the lock, B publishes and exits 0 (B's file
#   checked against B's record), then A is resumed: A refuses ("differ from those the fresh
#   consumer checked"), exits 1, and B's certificate and manifest are left unchanged (A's cleanup
#   removes only its own publication, retract).
# shared: run A and run B both on TwinA with one --bridge-dir <work>/shared/bridge (and one
#   certificate directory). This script holds the bridge directory's lock (flock of
#   <bridge-dir>/.lock) from the moment both runs have their staging directories (after both
#   removed the bridge modules of earlier runs, Bridge.invalidate, under that lock) until both
#   temporary bridge modules (BridgeCertify/TwinA.olean.<run>.part, one per run) exist, and checks
#   that no bridge module (BridgeCertify/TwinA.olean) is written while it holds the lock; then it
#   releases the lock: both runs exit 0 and print "wrote BridgeCertify.TwinA to", no .part file is
#   left, and the bridge module imports (import BridgeCertify.TwinA).
#
# Prints PASS <scenario> or FAIL <scenario>: <reason> and the count; exits 1 when one fails.
set -eu

[ $# -ge 2 ] || {
  echo "usage: check_concurrent.sh <certify binary> <work directory> [<scenario>...]"; exit 2; }
certify=$1
work=$2
shift 2
scenarios=${*:-together ordered tamper shared}
root=$(cd "$(dirname "$0")/../../../.." && pwd)
tests=$root/audit/bridge/certify/tests
lean_path=${LEAN_PATH:-$(cd "$root" && lake env printenv LEAN_PATH)}
rm -rf "$work"
mkdir -p "$work/olean"
failed=0 passed=0
tag=Twin_2e_value
limit=${CONCURRENT_LIMIT:-900}

for module in TwinA TwinB; do
  LEAN_PATH="$lean_path" lean -R "$tests/twin" -o "$work/olean/$module.olean" \
    "$tests/twin/$module.lean" > "$work/olean-$module.log" 2>&1 ||
    { cat "$work/olean-$module.log"; echo "FAIL concurrent: the .olean of $module"; exit 1; }
done

# start <scenario> <run> <module> [<bridge directory>]: certify on <module> in the background (the
# pid in $started), with the run's own bridge directory unless one is given
start() {
  (cd "$tests/twin" && LEAN_PATH="$work/olean:$lean_path" exec "$certify" \
    --bridge Twin.value uint32:3 --bridge-dir "${4:-$work/$1/bridge-$2}" \
    --emit-certificate "$work/$1/certificate" "$3") > "$work/$1/$2.log" 2>&1 &
  started=$!
}

# finish <pid>: wait for it; its exit code in $code
finish() {
  code=0
  wait "$1" || code=$?
}

# until_count <glob> <count> <pid A> <pid B>: wait until <count> paths match <glob>, while both
# runs live and for at most $limit s; exit 1 (with a reason in $why) otherwise
until_count() {
  waited=0
  while :; do
    # shellcheck disable=SC2086
    n=$(ls -d $1 2>/dev/null | wc -l)
    [ "$n" -ge "$2" ] && return 0
    if ! kill -0 "$3" 2>/dev/null || ! kill -0 "$4" 2>/dev/null; then
      why="a run ended with $n of $2 of $1"; return 1
    fi
    [ "$waited" -ge $((limit * 5)) ] && { why="timeout with $n of $2 of $1"; return 1; }
    sleep 0.2
    waited=$((waited + 1))
  done
}

# hold <directory>: hold the flock of <directory>/.lock until release <directory> (the directory
# is created first: a certify without the lock of its directory, such as an older one at
# --bridge-dir, may not have created it yet); when the holder ends before it holds the lock, hold
# returns 1 with `why` set and `holder` empty
hold() {
  rm -f "$work/released"
  mkdir -p "$1"
  (exec 9>>"$1/.lock"; flock -x 9; : > "$work/held"; while [ ! -e "$work/released" ]; do
    sleep 0.1; done) &
  holder=$!
  while [ ! -e "$work/held" ]; do
    kill -0 "$holder" 2>/dev/null || { holder=; why="the lock $1/.lock could not be held"; return 1; }
    sleep 0.1
  done
}
release() {
  : > "$work/released"
  wait "$holder" || true
  rm -f "$work/held"
}

# check <cert> <manifest> <record> <pid> <module>: the published pair against the run's own record
check() {
  python3 - "$@" <<'PY'
import hashlib, json, sys
cert, manifest, record, pid, module = sys.argv[1:6]
problems = []
def want(ok, what):
    if not ok:
        problems.append(what)
try:
    data = json.load(open(manifest))
    mine = json.load(open(record))
    digest = hashlib.sha256(open(cert, 'rb').read()).hexdigest()
    text = open(cert).read()
except OSError as error:
    print(f"missing: {error}")
    sys.exit(1)
consumer = data.get('consumer') or {}
want(data.get('sha256') == digest, f"manifest sha256 {data.get('sha256')} is not the file's {digest}")
want(consumer.get('sha256') == digest, f"manifest consumer sha256 {consumer.get('sha256')} is not the file's")
want(mine.get('sha256') == digest, f"the run's consumer record sha256 {mine.get('sha256')} is not the file's {digest}")
want(mine.get('exitCode') == 0 and mine.get('errors') == 0, "the run's consumer record is not exit 0 with no error")
want(str(data.get('run', '')).startswith(pid + '-'), f"manifest run {data.get('run')} is not of pid {pid}")
want((data.get('request') or {}).get('module') == module, f"manifest request module is not {module}")
want(data.get('requestSha256') == mine.get('requestSha256'), "manifest requestSha256 is not the record's")
want(f"\nimport {module}\n" in text, f"the file does not import {module}")
print(f"{cert.rsplit('/', 1)[-1]}: sha256 {digest}, run {data.get('run')}, module {module}")
for problem in problems:
    print(f"  {problem}")
sys.exit(1 if problems else 0)
PY
}

for scenario in $scenarios; do
  s=$work/$scenario
  d=$s/certificate
  mkdir -p "$s"
  reason=
  case $scenario in
  together)
    start "$scenario" a TwinA; pa=$started
    start "$scenario" b TwinB; pb=$started
    finish "$pa"; ca=$code
    finish "$pb"; cb=$code
    echo "together: run A (pid $pa) exit $ca, run B (pid $pb) exit $cb"
    grep -h '^certificate' "$s/a.log" "$s/b.log" | cut -c1-300 || true
    [ "$ca" -eq 0 ] && [ "$cb" -eq 0 ] || reason="run A exit $ca, run B exit $cb"
    if [ -z "$reason" ]; then
      run=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1])).get("run",""))' \
        "$d/$tag.json" 2>/dev/null || true)
      pid=${run%%-*}
      if [ "$pid" = "$pa" ]; then module=TwinA log=$s/a.log
      elif [ "$pid" = "$pb" ]; then module=TwinB log=$s/b.log
      else reason="the manifest's run '$run' is neither run"; fi
    fi
    if [ -z "$reason" ]; then
      printed=$(sed -n 's/^certificate Twin.value: fresh consumer: .*, sha256 \([0-9a-f]*\)$/\1/p' "$log")
      echo "{\"sha256\": \"$printed\", \"exitCode\": 0, \"errors\": 0, \"requestSha256\": \
$(python3 -c 'import json,sys; print(json.dumps(json.load(open(sys.argv[1]))["requestSha256"]))' "$d/$tag.json")}" \
        > "$s/printed.consumer"
      check "$d/$tag.lean" "$d/$tag.json" "$s/printed.consumer" "$pid" "$module" ||
        reason="the published pair is not the one of run $run"
    fi
    ;;
  ordered|tamper)
    start "$scenario" a TwinA; pa=$started
    start "$scenario" b TwinB; pb=$started
    holder=
    if ! until_count "$d/.staging/*/" 2 "$pa" "$pb"; then
      reason="staging directories: $why"
    elif ! hold "$d"; then
      reason=$why
    else
      if ! until_count "$d/.staging/*/$tag.consumer" 2 "$pa" "$pb"; then
        reason="consumer records: $why"
      else
        sleep 1
        cp "$d"/.staging/"$pa"-*/"$tag.consumer" "$s/a.consumer"
        cp "$d"/.staging/"$pb"-*/"$tag.consumer" "$s/b.consumer"
        if [ -e "$d/$tag.lean" ] || [ -e "$d/$tag.json" ]; then
          reason="a file is published while the lock is held"
        elif cmp -s "$s/a.consumer" "$s/b.consumer"; then
          reason="the two consumer records are the same"
        fi
        echo "$scenario: lock held, both consumer records written, nothing published"
        grep -h '"sha256"' "$s/a.consumer" "$s/b.consumer" | sed 's/^/  /'
      fi
    fi
    if [ -n "$reason" ]; then
      [ -n "$holder" ] && release
      kill -CONT "$pa" "$pb" 2>/dev/null || true
      kill "$pa" "$pb" 2>/dev/null || true
    else
      if [ "$scenario" = ordered ]; then
        first=$pa second=$pb fm=TwinA sm=TwinB fr=a sr=b
      else
        first=$pb second=$pa fm=TwinB sm=TwinA fr=b sr=a
        staged=$(ls "$d"/.staging/"$pa"-*/"$tag.lean")
        chmod u+w "$staged"
        printf '\n-- changed after the fresh consumer checked it\n' >> "$staged"
        echo "tamper: changed $staged after A's consumer checked it"
      fi
      kill -STOP "$second"
      release
      finish "$first"; cf=$code
      echo "$scenario: first run $fm (pid $first) exit $cf"
      grep -h '^certificate' "$s/$fr.log" | cut -c1-300 || true
      [ "$cf" -eq 0 ] || reason="${reason:+$reason; }$fm exit $cf"
      check "$d/$tag.lean" "$d/$tag.json" "$s/$fr.consumer" "$first" "$fm" ||
        reason="${reason:+$reason; }$fm's publication against its record"
      cp "$d/$tag.lean" "$s/first.lean" 2>/dev/null || true
      cp "$d/$tag.json" "$s/first.json" 2>/dev/null || true
      kill -CONT "$second"
      finish "$second"; cs=$code
      echo "$scenario: second run $sm (pid $second) exit $cs"
      grep -h '^certificate' "$s/$sr.log" | cut -c1-400 || true
      if [ "$scenario" = ordered ]; then
        [ "$cs" -eq 0 ] || reason="${reason:+$reason; }$sm exit $cs"
        check "$d/$tag.lean" "$d/$tag.json" "$s/$sr.consumer" "$second" "$sm" ||
          reason="${reason:+$reason; }$sm's publication against its record"
      else
        [ "$cs" -eq 1 ] || reason="${reason:+$reason; }tampered $sm exit $cs, not 1"
        grep -q 'differ from those the fresh consumer checked' "$s/$sr.log" ||
          reason="${reason:+$reason; }no refusal of the changed bytes"
        if cmp -s "$d/$tag.lean" "$s/first.lean" && cmp -s "$d/$tag.json" "$s/first.json"; then
          echo "tamper: $fm's certificate and manifest are unchanged after $sm's refusal"
        else
          reason="${reason:+$reason; }$fm's publication changed after $sm's refusal"
        fi
      fi
    fi
    for p in "${pa:-}" "${pb:-}"; do
      [ -n "$p" ] && kill -CONT "$p" 2>/dev/null || true
    done
    ;;
  shared)
    bridge=$s/bridge
    start "$scenario" a TwinA "$bridge"; pa=$started
    start "$scenario" b TwinA "$bridge"; pb=$started
    holder=
    if ! until_count "$d/.staging/*/" 2 "$pa" "$pb"; then
      reason="staging directories: $why"
    elif ! hold "$bridge"; then
      reason=$why
    else
      if ! until_count "$bridge/BridgeCertify/TwinA.olean.*.part" 2 "$pa" "$pb"; then
        reason="temporary bridge modules: $why"
      else
        sleep 1
        [ -e "$bridge/BridgeCertify/TwinA.olean" ] &&
          reason="the bridge module is written while the lock is held"
        echo "shared: lock of the bridge directory held, its files:"
        ls "$bridge/BridgeCertify" | sed 's/^/  /'
      fi
      release
    fi
    if [ -n "$reason" ]; then
      kill "$pa" "$pb" 2>/dev/null || true
    fi
    finish "$pa"; ca=$code
    finish "$pb"; cb=$code
    echo "shared: run A (pid $pa) exit $ca, run B (pid $pb) exit $cb"
    grep -h '^wrote \|^certificate Twin.value: published' "$s/a.log" "$s/b.log" | cut -c1-300 || true
    [ "$ca" -eq 0 ] && [ "$cb" -eq 0 ] || reason="${reason:+$reason; }run A exit $ca, run B exit $cb"
    for r in a b; do
      grep -q '^wrote BridgeCertify.TwinA to ' "$s/$r.log" ||
        reason="${reason:+$reason; }run $r did not write the bridge module"
    done
    left=$(find "$bridge" -name '*.part' 2>/dev/null)
    [ -z "$left" ] || reason="${reason:+$reason; }left: $left"
    printf 'import BridgeCertify.TwinA\n#check @Twin.value.codegen.bridge.runs\n' > "$s/import.lean"
    imported=0
    LEAN_PATH="$bridge:$work/olean:$lean_path" lean "$s/import.lean" > "$s/import.log" 2>&1 ||
      imported=$?
    if [ "$imported" -eq 0 ]; then
      echo "shared: import BridgeCertify.TwinA: exit 0"
    else
      reason="${reason:+$reason; }the bridge module does not import (exit $imported)"
    fi
    ;;
  *) reason="unknown scenario" ;;
  esac
  if [ -z "$reason" ] && [ -n "$(ls -A "$d/.staging" 2>/dev/null)" ]; then
    reason="left in .staging: $(ls -A "$d/.staging")"
  fi
  wait 2>/dev/null || true
  if [ -z "$reason" ]; then
    echo "PASS $scenario"; passed=$((passed + 1))
  else
    echo "FAIL $scenario: $reason"; failed=$((failed + 1))
  fi
done
echo "concurrent: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
