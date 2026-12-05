#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Test of the trust step of audit/compcert/helper_exports.sh:
# audit/bridge/compose/trusted-assumptions.txt is the one list that trusts a name (with
# audit/bridge/frontend/compiler-statement.txt at export_route, which applies CompCert's proofs),
# and an assumption outside it fails the check with exit status 1 and a
# line that names it.
#
#   sh audit/compcert/helper_exports_trust_test.sh
#
# No build: each case writes a Print Assumptions log by hand and runs
# "helper_exports.sh --check-assumptions NAME LOG" (the check_pa step of the script, as it
# runs on each of its theorems).  Cases:
#   listed      Compopts.debug and Classical_Prop.classic, both on the list: passes;
#   axiom       an axiom Hand.trust_me not on the list: fails and names Hand.trust_me;
#   flag        a flag Hand.T@definitional-UIP not on the list: fails and names it;
#   no-debug    the list without its Compopts.debug line (a copy of the script, the checker
#               and that list in a temporary tree) and a log with Compopts.debug: fails and
#               names Compopts.debug (the script must not add that line itself);
#   static      no line of helper_exports.sh outside its comments names Compopts.debug, the
#               script runs the checker once, at $cp_list, which is $trusted (the list's path)
#               unless the caller passes a fourth argument, and every check_pa call has three
#               arguments or a fourth "$PWD/trusted-compiled.txt", the one file written as the
#               list and audit/bridge/frontend/compiler-statement.txt together.
# Exit 1 if a case does not behave so.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
script=$root/audit/compcert/helper_exports.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ok=0 bad=0
log() {  # log FILE LINE...: a Print Assumptions block with the given axiom and flag lines
  f=$1; shift
  { echo "Hand.thm"; echo "     : True"; echo "Axioms:"; for l in "$@"; do echo "$l"; done; } > "$f"
}
expect() {  # expect pass|fail CASE PATTERN SCRIPT LOG
  out=$(sh "$4" --check-assumptions "Hand.thm" "$5" 2>&1); code=$?
  if [ "$1" = pass ] && [ $code -eq 0 ]; then
    echo "ok   pass  $2"; ok=$((ok + 1))
  elif [ "$1" = fail ] && [ $code -eq 1 ] && echo "$out" | grep -q -- "FAILED, not in audit/bridge/compose/trusted-assumptions.txt: .*$3"; then
    echo "ok   fail  $2: $(echo "$out" | grep -m1 -- 'FAILED, not in')"; ok=$((ok + 1))
  else
    echo "BAD  expected $1 (exit $code) $2"; echo "$out"; bad=$((bad + 1))
  fi
}
log "$tmp/listed.log" "Compopts.debug : unit -> bool" "Classical_Prop.classic : forall P : Prop, P \\/ ~ P"
expect pass listed - "$script" "$tmp/listed.log"
log "$tmp/axiom.log" "Compopts.debug : unit -> bool" "Hand.trust_me : False"
expect fail axiom 'Hand\.trust_me' "$script" "$tmp/axiom.log"
log "$tmp/flag.log" "Hand.T relies on definitional UIP."
expect fail flag 'Hand\.T@definitional-UIP' "$script" "$tmp/flag.log"
mkdir -p "$tmp/tree/audit/compcert" "$tmp/tree/audit/bridge/scripts" "$tmp/tree/audit/bridge/compose"
cp "$script" "$tmp/tree/audit/compcert/"
cp "$root/audit/bridge/scripts/check_assumptions.py" "$tmp/tree/audit/bridge/scripts/"
grep -v '^Compopts\.debug[[:space:]]' "$root/audit/bridge/compose/trusted-assumptions.txt" \
  > "$tmp/tree/audit/bridge/compose/trusted-assumptions.txt"
if grep -q '^Compopts\.debug[[:space:]]' "$root/audit/bridge/compose/trusted-assumptions.txt"; then
  expect fail no-debug 'Compopts\.debug' "$tmp/tree/audit/compcert/helper_exports.sh" "$tmp/listed.log"
else
  echo "BAD  no-debug: audit/bridge/compose/trusted-assumptions.txt has no Compopts.debug line"; bad=$((bad + 1))
fi
code_lines=$(grep -v '^[[:space:]]*#' "$script")
if echo "$code_lines" | grep -q 'Compopts'; then
  echo "BAD  static: a line of helper_exports.sh outside its comments names Compopts.debug"
  echo "$code_lines" | grep -n 'Compopts'; bad=$((bad + 1))
elif [ "$(echo "$code_lines" | grep -c 'check_assumptions\.py')" -ne 1 ] ||
    ! echo "$code_lines" | grep -q 'check_assumptions\.py" "\$cp_list" ' ||
    ! echo "$code_lines" | grep -q '^  cp_list=\${4:-\$trusted}$' ||
    ! echo "$code_lines" | grep -q '^trusted=\$root/audit/bridge/compose/trusted-assumptions\.txt$'; then
  echo "BAD  static: helper_exports.sh does not run check_assumptions.py once, at \$cp_list (default \$trusted, the list)"; bad=$((bad + 1))
elif [ "$(echo "$code_lines" | grep -c 'check_pa "')" -ne \
       $(( $(echo "$code_lines" | grep -c -E 'check_pa ("[^"]*" ){2}"[^"]*"( \|\||; then)') + \
           $(echo "$code_lines" | grep -c -E 'check_pa ("[^"]*" ){3}"\$PWD/trusted-compiled\.txt" \|\|') )) ] ||
    [ "$(echo "$code_lines" | grep 'trusted-compiled\.txt' | grep -v -c \
       -e '^  cat "\$trusted" "\$root/audit/bridge/frontend/compiler-statement\.txt" > trusted-compiled\.txt$' \
       -e 'check_pa ("[^"]*" ){3}"\$PWD/trusted-compiled\.txt" \|\| exit 1$' -E)" -ne 0 ]; then
  echo "BAD  static: a check_pa call passes a list other than trusted-compiled.txt, or trusted-compiled.txt is not the list and frontend/compiler-statement.txt"
  echo "$code_lines" | grep -n 'check_pa "\|trusted-compiled'; bad=$((bad + 1))
else
  echo "ok   static: no code line names Compopts.debug; one checker call, at the list (or the list and frontend/compiler-statement.txt)"; ok=$((ok + 1))
fi
echo "helper_exports trust tests: $ok of $((ok + bad)) ok"
[ $bad -eq 0 ]
