#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# The reproducer of the five type errors that the import of the closure of
# LeanCodegen.EndToEnd.ToneOf.returns hits at Lean.Compiler.LCNF.Code:
#
#   LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export \
#   LEAN_IMPORT=/path/to/rocq-lean-import \
#   audit/bridge/lcnf/run.sh [check|control]
#
# LEAN4EXPORT and LEAN_IMPORT are those of audit/bridge/run.sh (lean4export at
# tag v4.35.0; rocq-lean-import at 2d28bbe with patches/*.patch, 0010
# included); rocq must be on PATH.  Logs: build/lcnf/MODE/log/.  Each mode takes about half a minute.
#
# lean4export writes the closure of the five roots, from the environment of
# Lean.Compiler.LCNF.Basic and LeanCodegen.ToClight.Stmt:
#   Lean.Compiler.LCNF.Code.jp.sizeOf_spec, Lean.Compiler.LCNF.FunDecl.mk.sizeOf_spec,
#   Lean.Compiler.LCNF.Code.brecOn.go (the recursors of the mutual block
#   Alt/FunDecl/Cases/Code, fixed by patch 0010), and
#   LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesLocal,
#   LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable (eta for
#   unit-like structures, which Rocq lacks; the checked replacements
#   AddDeclaredLocalPreservesLocal.v and AddDeclaredLocalPreservesVariable.v).
#
# check (the default): Import.v (../uint/split.py) imports the closure in
# Error Mode "Fail" with the two replacements (and ../rocq/CharOfNatAux.v if
# the closure has Char.ofNatAux), each loaded just before its constant, and
# prints the Print Assumptions of the replacements and of the three LCNF
# roots; the script checks that the replacements were used.
#
# control: the same import in Error Mode "Skip" without the two
# replacements; the script prints the skipped entries and checks that they are
# exactly the two addDeclaredLocal theorems.  With a plugin built without
# patch 0010 the three LCNF roots are skipped too and the check fails.
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
mode=${1:-check}
case $mode in check|control) ;; *) echo "usage: $0 [check|control]"; exit 2;; esac
work=build/lcnf/$mode
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
split=audit/bridge/uint/split.py
lcnf="Lean.Compiler.LCNF.Code.jp.sizeOf_spec Lean.Compiler.LCNF.FunDecl.mk.sizeOf_spec
  Lean.Compiler.LCNF.Code.brecOn.go"
adl="LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesLocal
  LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable"
two="LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesLocal=AddDeclaredLocalPreservesLocal.v
  LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesVariable=AddDeclaredLocalPreservesVariable.v"

rm -rf "$work"
mkdir -p "$work/out" "$work/log"
cp audit/bridge/lcnf/*.v audit/bridge/rocq/CharOfNatAux.v "$work/"
lean_path=$(lake env printenv LEAN_PATH)
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Lcnf"
# compile NAME: rocq compile NAME.v in $work, or print the end of the log and fail.
compile() {
  # shellcheck disable=SC2086
  if (cd "$work" && $time_cmd rocq compile -test-mode -w -register-all $includes "$1.v" > "log/$1.log" 2>&1); then
    # the last "Done!" summary of the plugin counts every entry declared so far
    entries=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' "$work/log/$1.log" | tail -1)
    skipped=$(grep -c '^Skipping' "$work/log/$1.log" || true)
    echo "rocq $1: compiled, $entries entries imported, $skipped skipped, $(tail -1 "$work/log/$1.log")"
  else
    echo "rocq $1: FAILED (log: $work/log/$1.log)"; tail -20 "$work/log/$1.log"; exit 1
  fi
}

# shellcheck disable=SC2086
LEAN_PATH=$lean_path $time_cmd "$export_bin" Lean.Compiler.LCNF.Basic LeanCodegen.ToClight.Stmt -- $lcnf $adl \
  > "$work/out/five.ndjson" 2> "$work/log/export.log"
echo "export five: $(wc -l < "$work/out/five.ndjson") lines, $(tail -1 "$work/log/export.log")"
# Char.ofNatAux (../rocq/CharOfNatAux.v, no Line Timeout before it) only if the closure has it.
char="- " charn=""
if python3 audit/bridge/scripts/ndjson_names.py "$work/out/five.ndjson" | awk '{print $3}' | grep -qx Char.ofNatAux; then
  char="CharOfNatAux.v Char.ofNatAux=CharOfNatAux.v" charn=Char.ofNatAux
fi

if [ "$mode" = check ]; then
  # shellcheck disable=SC2086
  python3 $split "$work/out/five.ndjson" "$work/Import.v" Fail $char $two > /dev/null
  # A replaced constant is known by its replacement, whose assumptions split.py prints.
  for n in $lcnf; do echo "Print Assumptions $(echo "$n" | tr . _)."; done >> "$work/Import.v"
  compile Import
  for n in $charn $adl; do
    c=$(echo "$n" | tr . _)
    grep -q "^$c is replaced by ${c}_checked (type and body convertible)" "$work/log/Import.log" ||
      { echo "  the replacement ${c}_checked was not used (log: $work/log/Import.log)"; exit 1; }
  done
  echo "  checked replacements used: $(sed -n 's/^.* is replaced by \([^ ]*\) .*/\1/p' "$work/log/Import.log" | tr '\n' ' ')"
  echo "  Print Assumptions (the replacements, then the three LCNF roots): $(awk '/^Closed under the global context/ { printf "%sclosed", sep; sep = "; "; ax = 0; next }
    /^Axioms:/ { printf "%s", sep; sep = "; "; ax = 1; next }
    ax && /^[^ ]/ && !/^TIME_/ { printf "%s%s", (ax > 1 ? " " : ""), $0; ax = 2; next } { ax = 0 }' "$work/log/Import.log")"
  [ "$skipped" -eq 0 ] || { echo "FAILED: $skipped skipped entries in Error Mode Fail (log: $work/log/Import.log)"; exit 1; }
  echo "check: ok (Error Mode Fail), $entries entries imported, 0 skipped, $(echo $charn $adl | wc -w) checked replacements used"
  exit 0
fi

# shellcheck disable=SC2086
python3 $split "$work/out/five.ndjson" "$work/Control.v" Skip $char > /dev/null
compile Control
nskipped=$skipped
skipped=$(sed -n 's/^Skipping: Error at line [0-9]* (for \([^)]*\)).*/\1/p' "$work/log/Control.log" | sort | tr '\n' ' ')
echo "  skipped without the two replacements: $skipped"
awk '/^Skipping: Error at line/ { match($0, /\(for [^)]*\)/); n = substr($0, RSTART + 5, RLENGTH - 6)
  getline; getline; print "  " n ": " $0 }' "$work/log/Control.log"
# shellcheck disable=SC2086
[ "$skipped" = "$(printf '%s\n' $adl | sort | tr '\n' ' ')" ] ||
  { echo "  Control.v: expected exactly the two addDeclaredLocal theorems to be skipped (log: $work/log/Control.log)"; exit 1; }
# a negative control in Error Mode "Skip": "ok" means that exactly the expected entries were skipped
[ "$nskipped" -eq 2 ] || { echo "FAILED: $nskipped skipped entries, expected 2 (log: $work/log/Control.log)"; exit 1; }
echo "control: ok, $entries entries imported, exactly the 2 expected entries skipped (the two addDeclaredLocal theorems)"
