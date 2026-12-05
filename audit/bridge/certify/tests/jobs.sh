#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The regression of CERTIFY_JOBS (audit/bridge/certify/run.sh):
#
#   audit/bridge/certify/tests/jobs.sh <work directory>
#
# It runs the certify stage of a copy of run.sh in a scratch tree <work>/tree whose `lake` and
# certify binary are stubs (no Lean): the stub certify of module M.<k>s sleeps k seconds, prints
# a bridge line per request and either writes <bridge dir>/BridgeCertify/<tag>.olean (exit 0) or,
# for a module named in the request as `fail`, prints a refusal and exits 1; every call appends
# `start M` and `end M` to <work>/events.  Cases, each compared with the run at CERTIFY_JOBS=1:
#   ok: four modules, no failure, at 1 and 4: the same lines (TIME_ aside), exit 0, the same files
#     under build/bridge/certify, and at 4 more than one call and at most 4 at once.
#   fail: the second module in the order of the modules fails while the ones after it, started
#     beside it at 4, finish first and write their modules: at 1 and 4 the same lines, the same
#     FAILED line naming the second module, exit 1 and the same files.
#   stop: at 2 jobs, the second module fails at once while the first still runs: no call starts
#     after it (the events have no start of the third or fourth module).
#   range: CERTIFY_JOBS=0, 9 and x are refused (exit 1) before any call.
# Each case prints PASS or FAIL with the reason; the script exits 1 when one fails.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
work=${1:?usage: jobs.sh <work directory>}
rm -rf "$work"
mkdir -p "$work/tree/audit/bridge/certify" "$work/tree/audit/corpus" "$work/tree/.lake/build/bin" "$work/bin"
cp "$here/../run.sh" "$work/tree/audit/bridge/certify/run.sh"
tree=$(cd "$work/tree" && pwd)
events=$work/events
: > "$tree/audit/corpus/repository.txt"
for m in M.a3s M.b1s M.c0s M.d0s M.e2s M.f2s M.g2s M.h2s; do echo "$m" >> "$tree/audit/corpus/repository.txt"; done

# The stub lake: `lake build certify` succeeds, `lake env printenv LEAN_PATH` and
# `lake env lean --print-prefix` print scratch paths.
cat > "$work/bin/lake" <<'STUB'
#!/bin/sh
case "$*" in
  "build certify") exit 0 ;;
  "env printenv LEAN_PATH") echo /nonexistent ;;
  "env lean --print-prefix") echo /nonexistent ;;
  *) echo "stub lake: $*"; exit 2 ;;
esac
STUB
cat > "$tree/.lake/build/bin/certify" <<STUB
#!/bin/sh
dir=""; module=""; fail=0; functions=""
while [ \$# -gt 0 ]; do
  case \$1 in
    --bridge) functions="\$functions \$2"; [ "\$3" = fail ] && fail=1; shift 3 ;;
    --bridge-dir) dir=\$2; shift 2 ;;
    *) module=\$1; shift ;;
  esac
done
echo "start \$module" >> "$events"
seconds=\$(echo "\$module" | sed 's/^M[.].\\([0-9]*\\)s\$/\\1/')
sleep "\$seconds"
t=\$(echo "\$module" | sed 's/[.]/_2e_/g')
for f in \$functions; do echo "kernel checked \$f.codegen.bridge.runs (1 heartbeats, 1 ms)"; done
if [ "\$fail" = 1 ]; then
  for f in \$functions; do echo "bridge \$f: refused: the stub refuses it"; done
  echo "bridge summary: 0 bridged"
  echo "end \$module" >> "$events"
  exit 1
fi
mkdir -p "\$dir/BridgeCertify"
echo stub > "\$dir/BridgeCertify/\$t.olean"
for f in \$functions; do echo "bridge \$f: every argument"; done
echo "wrote BridgeCertify.\$t to \$dir/BridgeCertify/\$t.olean"
echo "end \$module" >> "$events"
STUB
chmod +x "$work/bin/lake" "$tree/.lake/build/bin/certify"

failed=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1: $2"; failed=$((failed + 1)); }

# stage <name> <jobs> <requests>...: the certify stage at CERTIFY_JOBS=<jobs>; its lines without
# TIME_ in <work>/<name>.out, its exit status in <work>/<name>.code, its files in <work>/<name>.files.
stage() {
  name=$1 jobs=$2
  shift 2
  : > "$events"
  code=0
  (PATH="$work/bin:$PATH" CERTIFY_JOBS=$jobs sh "$tree/audit/bridge/certify/run.sh" certify "$@") \
    > "$work/$name.raw" 2>&1 || code=$?
  grep -v '^TIME_' "$work/$name.raw" > "$work/$name.out" || true
  echo "$code" > "$work/$name.code"
  (cd "$tree" && find build/bridge/certify | sort) > "$work/$name.files"
  cp "$events" "$work/$name.events"
}

# most <events>: the largest number of calls at once.
most() { awk '$1 == "start" { n++; if (n > m) m = n } $1 == "end" { n-- } END { print m + 0 }' "$1"; }

same() {
  for x in out code files; do
    cmp -s "$work/$2.$x" "$work/$3.$x" || { fail "$1" "the $x of $2 and $3 differ: $(diff "$work/$2.$x" "$work/$3.$x" | head -5 | tr '\n' ' ')"; return 1; }
  done
}

ok="M.a3s M.a3s.f - M.c0s M.c0s.f - M.d0s M.d0s.f - M.e2s M.e2s.f -"
# shellcheck disable=SC2086
stage ok1 1 $ok
# shellcheck disable=SC2086
stage ok4 4 $ok
if [ "$(cat "$work/ok1.code")" != 0 ]; then fail ok "exit $(cat "$work/ok1.code") at 1: $(tail -3 "$work/ok1.raw" | tr '\n' ' ')"
elif [ "$(grep -c ': ok$' "$work/ok1.out")" != 4 ]; then fail ok "not 4 ok lines at 1"
elif ! same ok ok1 ok4; then :
elif [ "$(most "$work/ok4.events")" -lt 2 ] || [ "$(most "$work/ok4.events")" -gt 4 ]; then
  fail ok "$(most "$work/ok4.events") calls at once at 4"
else pass ok; fi

bad="M.a3s M.a3s.f - M.b1s M.b1s.f fail M.c0s M.c0s.f - M.d0s M.d0s.f -"
# shellcheck disable=SC2086
stage fail1 1 $bad
# shellcheck disable=SC2086
stage fail4 4 $bad
if [ "$(cat "$work/fail1.code")" != 1 ]; then fail fail "exit $(cat "$work/fail1.code") at 1"
elif ! grep -q '^certify --bridge M.b1s: FAILED, exit 1' "$work/fail1.out"; then fail fail "no FAILED line of M.b1s at 1"
elif ! grep -q '^bridge M.b1s.f: refused: ' "$work/fail1.out"; then fail fail "no refusal line of M.b1s at 1"
elif ! grep -q '^start M.c0s' "$work/fail4.events"; then fail fail "M.c0s did not start beside M.b1s at 4"
elif ! same fail fail1 fail4; then :
else pass fail; fi

stop="M.a3s M.a3s.f - M.c0s M.c0s.f fail M.e2s M.e2s.f - M.f2s M.f2s.f -"
# shellcheck disable=SC2086
stage stop2 2 $stop
if [ "$(cat "$work/stop2.code")" != 1 ]; then fail stop "exit $(cat "$work/stop2.code")"
elif grep -q '^start M.e2s\|^start M.f2s' "$work/stop2.events"; then fail stop "a call started after M.c0s failed"
elif ! grep -q '^certify --bridge M.c0s: FAILED' "$work/stop2.out"; then fail stop "no FAILED line of M.c0s"
else pass stop; fi

range=ok
for j in 0 9 x; do
  # shellcheck disable=SC2086
  stage range$j "$j" $ok
  if [ "$(cat "$work/range$j.code")" = 0 ] || [ -s "$work/range$j.events" ] || ! grep -q "CERTIFY_JOBS=$j, not 1 to 8" "$work/range$j.out"; then
    fail range "CERTIFY_JOBS=$j not refused before any call"; range=bad
  fi
done
[ "$range" = bad ] || pass range

echo "CERTIFY_JOBS regressions: $failed failed"
[ "$failed" -eq 0 ]
