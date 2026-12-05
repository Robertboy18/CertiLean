#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Check the checked replacements (patch 0009) of thirteen constants of Lean's
# Init that the unary Nat of rocq-lean-import does not check:
# UInt32.ofNatLT (UIntBounds.v), USize.size_eq (USizeSizeEq.v),
# USize.le_size (USizeLeSize.v), UInt64.toFin (UInt64ToFin.v), USize.size_le
# (USizeSizeLe.v), USize.ofNat32._proof_1 (USizeOfNat32.v), UInt64.toNat_lt
# (UInt64ToNatLt.v) and UInt32.toNat_shiftLeft (UInt32ToNatShiftLeft.v), the
# "eight" below, and UInt64.ofNatLT (UInt64OfNatLT.v),
# UInt32.toUInt64._proof_1 (UInt32ToUInt64.v), UInt32.toFin (UInt32ToFin.v),
# UInt32.toNat_lt_size (UInt32ToNatLtSize.v) and UInt64.toNat_lt_size
# (UInt64ToNatLtSize.v), the "five" below:
#
#   LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export \
#   LEAN_IMPORT=/path/to/rocq-lean-import \
#   audit/bridge/uint/run.sh [check|control|users]
#
# LEAN4EXPORT and LEAN_IMPORT are those of audit/bridge/run.sh (lean4export at
# tag v4.35.0; rocq-lean-import at 2d28bbe with patches/*.patch); rocq must be
# on PATH.  Logs:
# build/uint/MODE/log/.
#
# check (the default; a few seconds): lean4export writes the closure of the
# thirteen in Init; Import.v (split.py) imports it in Error Mode "Fail" with
# each file loaded just before its constant; the script checks that the plugin
# used all thirteen and prints their Print Assumptions.
#
# control (a few minutes): the same import without the thirteen files, in
# Error Mode "Skip" at 30 s per entry; the script checks that the plugin skips
# exactly the thirteen constants.
#
# users (about 13 minutes, 8 GB): the closure of the 14 constants that name
# one of the first four in the closure of LeanCodegen.EndToEnd.ToneOf.returns,
# imported in Error Mode "Skip" with the eight files
# (the five are not loaded in users mode)
# and the three replacements of ../rocq that it reaches (CharOfNatAux.v,
# DenoteToNormPoly.v, MulAddDiv.v), at the bounds of ../rocq/ImportStep.v
# (none before Char.ofNatAux, then 30 s); the script lists the skipped entries
# by root cause (log/Users.roots).
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
mode=${1:-check}
case $mode in check|control|users) ;; *) echo "usage: $0 [check|control|users]"; exit 2;; esac
work=build/uint/$mode
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
split=audit/bridge/uint/split.py
# UInt32ToNatShiftLeft.v uses only the module UIntBounds of UIntBounds.v.
eight="UInt32.ofNatLT=UIntBounds.v USize.size_eq=USizeSizeEq.v USize.le_size=USizeLeSize.v
  UInt64.toFin=UInt64ToFin.v USize.size_le=USizeSizeLe.v USize.ofNat32._proof_1=USizeOfNat32.v
  UInt64.toNat_lt=UInt64ToNatLt.v UInt32.toNat_shiftLeft=UInt32ToNatShiftLeft.v"
# The five use only the module UIntBounds of UIntBounds.v.
five="UInt64.ofNatLT=UInt64OfNatLT.v UInt32.toUInt64._proof_1=UInt32ToUInt64.v
  UInt32.toFin=UInt32ToFin.v UInt32.toNat_lt_size=UInt32ToNatLtSize.v
  UInt64.toNat_lt_size=UInt64ToNatLtSize.v"
thirteen="$eight $five"
names=$(for a in $thirteen; do printf '%s ' "${a%%=*}"; done)

rm -rf "$work"
mkdir -p "$work/out" "$work/log"
cp audit/bridge/uint/*.v "$work/"
lean_path=$(lake env printenv LEAN_PATH)
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Uint"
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

if [ "$mode" = users ]; then
  cp audit/bridge/rocq/CharOfNatAux.v audit/bridge/rocq/DenoteToNormPoly.v audit/bridge/rocq/MulAddDiv.v "$work/"
  # shellcheck disable=SC2086
  LEAN_PATH=$lean_path $time_cmd "$export_bin" Init -- Char.utf8Size Char.utf8Size.eq_def \
    Char.utf8Size.fun_cases_unfolding Char.utf8Size_eq_four_iff Char.utf8Size_eq_one_iff \
    Char.utf8Size_eq_three_iff Char.utf8Size_eq_two_iff Char.utf8Size_le_four Char.utf8Size_pos \
    String.Slice.Pos.next._proof_1 String.length_utf8EncodeChar USize.size_le USize.ofNat32._proof_1 \
    UInt64.toNat_lt > "$work/out/users.ndjson" 2> "$work/log/export.log"
  echo "export users: $(wc -l < "$work/out/users.ndjson") lines, $(tail -1 "$work/log/export.log")"
  # shellcheck disable=SC2086
  python3 $split "$work/out/users.ndjson" "$work/Users.v" Skip CharOfNatAux.v $eight \
    Char.ofNatAux=CharOfNatAux.v Nat.Internal.Linear.ExprCnstr.denote_toNormPoly=DenoteToNormPoly.v \
    Nat.mul_add_div._f=MulAddDiv.v > /dev/null
  compile Users
  used=$(grep -c 'is replaced by' "$work/log/Users.log" || true)
  echo "  checked replacements used: $used of 11"
  [ "$used" -eq 11 ] || { echo "uint/run.sh users: expected 11 checked replacements"; exit 1; }
  echo "  $skipped skipped entries, by root cause (log/Users.roots):"
  python3 audit/bridge/scripts/skip_roots.py "$work/log/Users.log" > "$work/log/Users.roots"
  sed 's/^/  /' "$work/log/Users.roots"
  # a diagnostic in Error Mode "Skip": never "ok" with a skipped entry
  [ "$skipped" -eq 0 ] || { echo "INCOMPLETE: $skipped entries skipped ($entries entries imported)"; exit 3; }
  echo "users: ok, $entries entries imported, 0 skipped"
  exit 0
fi

# shellcheck disable=SC2086
LEAN_PATH=$lean_path $time_cmd "$export_bin" Init -- $names > "$work/out/thirteen.ndjson" 2> "$work/log/export.log"
echo "export thirteen: $(wc -l < "$work/out/thirteen.ndjson") lines, $(tail -1 "$work/log/export.log")"

if [ "$mode" = check ]; then
  # shellcheck disable=SC2086
  python3 $split "$work/out/thirteen.ndjson" "$work/Import.v" Fail - $thirteen > /dev/null
  compile Import
  for n in $names; do
    c=$(echo "$n" | tr . _)
    grep -q "^$c is replaced by ${c}_checked (type and body convertible)" "$work/log/Import.log" ||
      { echo "  the replacement ${c}_checked was not used (log: $work/log/Import.log)"; exit 1; }
  done
  echo "  checked replacements used: $(sed -n 's/^.* is replaced by \([^ ]*\) .*/\1/p' "$work/log/Import.log" | tr '\n' ' ')"
  # Print Assumptions of the thirteen, in order: "closed" or the lines after "Axioms:".
  echo "  Print Assumptions: $(awk '/^Closed under the global context/ { printf "%sclosed", sep; sep = "; "; ax = 0; next }
    /^Axioms:/ { printf "%s", sep; sep = "; "; ax = 1; next }
    ax && /^[^ ]/ && !/^TIME_/ { printf "%s%s", (ax > 1 ? " " : ""), $0; ax = 2; next } { ax = 0 }' "$work/log/Import.log")"
  [ "$skipped" -eq 0 ] || { echo "FAILED: $skipped skipped entries in Error Mode Fail (log: $work/log/Import.log)"; exit 1; }
  echo "check: ok (Error Mode Fail), $entries entries imported, 0 skipped, 13 checked replacements used"
  exit 0
fi

printf '%s\n' 'From LeanImport Require Import Lean.' 'Set Lean Error Mode "Skip".' \
  'Set Lean Line Timeout 30.' 'Lean Import "out/thirteen.ndjson".' > "$work/Control.v"
compile Control
nskipped=$skipped
skipped=$(sed -n 's/^Skipping: Error at line [0-9]* (for \([^)]*\)).*/\1/p' "$work/log/Control.log" | sort | tr '\n' ' ')
echo "  skipped without the replacements: $skipped"
[ "$skipped" = "$(printf '%s\n' $names | sort | tr '\n' ' ')" ] ||
  { echo "  Control.v: expected the thirteen constants to be skipped (log: $work/log/Control.log)"; exit 1; }
awk '/^Skipping: Error at line/ { match($0, /\(for [^)]*\)/); n = substr($0, RSTART + 5, RLENGTH - 6)
  getline; print "  " n ": " $0 }' "$work/log/Control.log"
# a negative control in Error Mode "Skip": "ok" means that exactly the expected entries were skipped
[ "$nskipped" -eq 13 ] || { echo "FAILED: $nskipped skipped entries, expected 13 (log: $work/log/Control.log)"; exit 1; }
echo "control: ok, $entries entries imported, exactly the 13 expected entries skipped (the thirteen constants)"
