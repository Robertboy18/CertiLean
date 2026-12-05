#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Check the checked replacements (patch 0009) of thirty-six monomorphic roots
# of the closure of LeanCodegen.EndToEnd.EmptyByte.execution:
# theorems on whose Lean
# proofs the import times out at 30 s or overflows the stack (the proofs of the
# first seventeen and of the three in $u32 compute with literals of 5000 or
# more, which the import writes as chains of doublings; the
# proof of automaticArrayElementOffset_toInt decides 8 * 2 ^ 31 < 2 ^ 64 in Int,
# the two Decode theorems in $plain need [allOnes 1 ++ 0#7] and [128#8]
# convertible, or [allOnes 2 ++ 0#6] and [192#8], and
# Memory.aligned_eq_false_of_modulus_lt, Memory.natOfBytes_bytesOfUInt64 and
# UInt32.toNat_lt and UInt32/UInt64.ofNat_toNat need [2 ^ 64] and
# [18446744073709551616] or [256 ^ 8], or [2 ^ 32] and [4294967296], convertible).
# Three are Lean's UInt32.toNat_lt and UInt32/UInt64.ofNat_toNat, nineteen are in Lean's
# Init.Data.String.Decode (fourteen in the UTF-8 decoder,
# the four Char.utf8Size_eq_*_iff and String.length_utf8EncodeChar), four in
# Lean.Compiler.NameMangling (String.digitChar), one in
# LeanCodegen.EmitC.LP64ClightContext (characterValue_lt) and nine in
# LeanCodegen.CompCert.V318.Concrete (Memory.aligned_eq_false_of_modulus_lt,
# Memory.natOfBytes_bytesOfUInt64,
# Offset.intOfNat_toNat_ofInt, automaticArrayElementOffset_toInt); the lists
# are $plain, $nat, $u32, $utf8 and $int below, one file each, with the lemmas
# of RootNat.v, RootU32.v, RootUtf8.v and RootInt.v (none for $plain).
#
#   LEAN4EXPORT=/path/to/lean4export/.lake/build/bin/lean4export \
#   LEAN_IMPORT=/path/to/rocq-lean-import \
#   [PARTS=N PART=K] [EMODE=Fail|Skip] audit/bridge/roots/run.sh [check|closure [TARGET]]
#
# LEAN4EXPORT and LEAN_IMPORT are those of audit/bridge/run.sh (lean4export at
# tag v4.35.0; rocq-lean-import at 2d28bbe with patches/*.patch); rocq must be
# on PATH.  Logs:
# build/roots/MODE/log/.
#
# check (the default; about two minutes, 1 GB): lean4export writes the closure of
# the thirty-one; Import.v (../uint/split.py) imports it in Error Mode "Fail"
# (an entry that fails or times out stops the import, so the
# check fails; nothing is skipped), at no Line Timeout before Char.ofNatAux and
# 30 s after it (as ../rocq/ImportStep.v), with every replacement of the bridge
# that the closure reaches loaded just before its constant; the script checks
# that the plugin used all thirty-one and that the log has no skipped entry,
# prints the number of entries imported and skipped on its "ok" line, and prints
# the Print Assumptions of every replacement used.
#
# closure (more than 40 minutes, one core, 6 GB; a diagnostic, not a check): the
# same for the whole closure of LeanCodegen.EndToEnd.EmptyByte.execution
# (1,594,488 lines) in Error Mode "Skip"; it prints the remaining roots
# (log/Import.roots), and its last line is "INCOMPLETE: <n> entries skipped"
# (exit 3) whenever it skipped an entry, or "INCOMPLETE: the import stopped ..."
# (exit 1) if Rocq stopped; "ok" only with 0 skipped entries.
#
# closure TARGET: the same for the closure of the Lean constant TARGET (default
# LeanCodegen.EndToEnd.EmptyByte.execution, in build/roots/closure; another TARGET in
# build/roots/closure-<TARGET without LeanCodegen.EndToEnd., "." as "_">).  EMODE=Fail imports it
# in Error Mode "Fail" (the first failing entry stops the import) and prints the Print Assumptions
# of TARGET at the end.  PARTS=N splits the import into N stages (parts.py: Part1.v .. PartN.v, each
# compiled to a .vo that the next Requires; for N = 2 the cut is just after the last replaced
# constant, so Part2.v loads no file), one job each: PART=1 exports, splits and compiles
# Part1.v; PART=K compiles PartK.v over the earlier parts of the same work directory; the stage
# PART=N prints the summary over the logs of all parts (log/Import.log is their concatenation).
# CUTS="LINE ..." gives the N - 1 export lines where the parts start instead.  Each stage before
# the last ends with "stage K of N: rocq exit 0, <n> entries skipped so far".
#
# $poly lists seven universe-polymorphic roots (the _sparseCasesOn definitions
# over LeanCodegen.EmitC.Surface.CType; lists.sh's poly_export writes them from
# the export, below, and binds none by number), whose replacements need patch 0011 (LEAN_IMPORT built
# with patches 0001-0011) and the lemmas of RootBits.v, loaded only where one of them is in the
# export (split.py "@alone").  UInt32.ofNatLT, whose replacement is in ../uint/UIntBounds.v, is a
# split point of its own (NAME=-): in the export of EmptyByte.execution it comes before
# every other replacement of $uint, and UIntBounds.v was loaded too late.
#
# $enc and $dec list eleven more monomorphic roots of Lean's
# Init/Data/String/Decode.lean, the nine UTF-8 encoder facts String.toBitVec_getElem_utf8EncodeChar_*
# (corollaries of RootEnc.byte, RootEnc.v) and the two decoder facts
# parseFirstByte_eq_oneMore/twoMore_iff_toBitVec (of RootDec.and_iff, RootDec.v), at whose Lean
# proofs the import of every certify row's run proof (../box/run.sh) timed out; RootEnc.v (after
# RootNat.v) and RootDec.v are each loaded @alone, since they name only constants of the closures
# of their roots.
#
# The twelfth Decode root, assemble₄_eq_some_of_toBitVec, is in $u32
# (Assemble4OfToBitVec.v: Lean's helper₆ and toBitVec_val_assemble₄, the three tests of assemble₄
# decided with RootU32.mod_two32 and lia).
#
# $lerefl lists the three theorems through which every replacement of this
# directory reaches Lean 4.35's seven Std order classes (BitVec.setWidth_eq and
# BitVec.extractLsb'_append_eq_left/right, one simp step `n <= n` at Nat.instIsLinearOrder each); their
# files are lerefl.py's output (Lean's proof with that step printed as eq_true of Nat.le.refl), which
# check compares with lerefl.py --check on this export before the import.
#
# The proofs are rewritten, and no import flag is added:
# lerefl.py is the one generator for every proof that reaches an inductive the import declares with a
# flag outside compose/trusted-assumptions.txt (rules le_refl, punit, copy; anything else refused with
# "needs unsafe-hierarchy import flags"); $lerefl adds chunkSize_eq_sizeOf_of_accessMode
# (ChunkSizeEqSizeOf.v: `cases` on Clight.CType at a motive in Prop gave PUnit.{0}, definitional UIP),
# through which AutomaticArrayElementOffsetToInt.v's imported theorems reached PUnit; check passes it
# the plugin's Lean.v (the registered inductives) and the other lists (--with: their checked
# replacements reach no flag).
#
# One statement, one file.  Recording.runtime._proof_1 and LP64ClightContext.context._proof_1
# have one statement (IntegerModel.Valid (TargetModel.integers lp64) and pointerBits lp64 = 32 or 64) and
# one file, TargetValidLp64.v (lerefl.py: one lemma, registered for both), which roots_pairs loads once
# (@alone); check requires one "is replaced by" line for each declared NAME of a CHECKED, and the
# assumption gate checks each registered theorem once (this lemma once, not as the two copies
# RecordingRuntimeProof1_checked and LP64ContextProof1_checked).
set -eu

root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
export_bin=${LEAN4EXPORT:?set LEAN4EXPORT to the lean4export binary (tag v4.35.0)}
plugin=${LEAN_IMPORT:?set LEAN_IMPORT to the patched rocq-lean-import tree}
mode=${1:-check}
case $mode in check|closure) ;; *) echo "usage: $0 [check|closure [TARGET]]"; exit 2;; esac
[ "$mode" = check ] && [ $# -gt 1 ] && { echo "usage: $0 [check|closure [TARGET]]"; exit 2; }
target=${2:-LeanCodegen.EndToEnd.EmptyByte.execution}
work=build/roots/$mode
[ "$mode" = closure ] && [ "$target" != LeanCodegen.EndToEnd.EmptyByte.execution ] &&
  work=build/roots/closure-$(echo "${target#LeanCodegen.EndToEnd.}" | tr . _)
parts=${PARTS:-1}
part=${PART:-0}
case "$parts.$part" in *[!0-9.]*) echo "PARTS and PART are numbers"; exit 2;; esac
[ "$part" -le "$parts" ] || { echo "PART $part > PARTS $parts"; exit 2; }
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
# the replacement lists ($nat, $u32, $utf8, $enc, $dec, $plain, $lerefl, $poly, $int, $bridge, $uint) and roots_pairs
. audit/bridge/roots/lists.sh
if [ "$part" -le 1 ]; then
rm -rf "$work"
mkdir -p "$work/out" "$work/log"
cp audit/bridge/rocq/CharOfNatAux.v audit/bridge/rocq/DenoteToNormPoly.v audit/bridge/rocq/MulAddDiv.v \
  audit/bridge/rocq/RuntimeLimitsLean64.v audit/bridge/uint/*.v audit/bridge/lcnf/*.v audit/bridge/roots/*.v "$work/"
set -f   # the names contain "?"
lean_path=$(lake env printenv LEAN_PATH)
if [ "$mode" = check ]; then
  # shellcheck disable=SC2086
  LEAN_PATH=$lean_path $time_cmd "$export_bin" LeanCodegen -- $(for a in $uses $plain $lerefl $nat $u32 $utf8 $enc $dec $int $poly; do printf '%s ' "${a%%=*}"; done) \
    > "$work/out/closure.ndjson" 2> "$work/log/export.log"
else
  LEAN_PATH=$lean_path $time_cmd "$export_bin" LeanCodegen -- "$target" \
    > "$work/out/closure.ndjson" 2> "$work/log/export.log"
fi
echo "export $mode${2:+ $target}: $(wc -l < "$work/out/closure.ndjson") lines, $(tail -1 "$work/log/export.log")"
if [ "$mode" = check ]; then
  # the files of $lerefl are lerefl.py's output for this export, and no other file
  # names the import name of their constants
  with=""
  for a in $plain $nat $u32 $utf8 $enc $dec $int $poly $bridge $uint; do with="$with --with $a"; done
  # shellcheck disable=SC2086
  python3 audit/bridge/roots/lerefl.py "$work/out/closure.ndjson" --check --lean-v "$plugin/src/Lean.v" $with $lerefl \
    > "$work/log/lerefl.txt" 2>&1 ||
    { echo "lerefl.py --check: FAILED"; cat "$work/log/lerefl.txt"; exit 1; }
  echo "lerefl.py --check: $(grep -c 'up to date' "$work/log/lerefl.txt") files up to date"
fi
else
  set -f
  [ -s "$work/out/closure.ndjson" ] || { echo "stage $part of $parts: no export in $work (run PART=1 first)"; exit 2; }
fi
# $poly: the _sparseCasesOn replacements over CType of this export, read from it (lists.sh poly_export;
# no file is bound to a _sparseCasesOn by its number, so the export of the check mode
# above names none of them and they are checked where an import declares them)
poly_export "$work/out/closure.ndjson" "$work" 2> "$work/log/poly.txt" || { echo "gen_sparse.py poly: FAILED"; cat "$work/log/poly.txt"; exit 1; }
echo "$(tail -1 "$work/log/poly.txt")"
declared=$(python3 audit/bridge/scripts/ndjson_names.py "$work/out/closure.ndjson" | awk '{print $3}')
has() { echo "$declared" | grep -qxF "$1"; }
roots_pairs
# check: Error Mode "Fail" (split.py appends the Print Assumptions of every replacement it loads);
# closure: Error Mode "Skip", a diagnostic (the Print Assumptions of the replacements of this directory).
emode=Fail
[ "$mode" = closure ] && emode=Skip
[ "$mode" = closure ] && emode=${EMODE:-Skip}
case $emode in Fail|Skip) ;; *) echo "EMODE is Fail or Skip"; exit 2;; esac
if [ "$part" -le 1 ]; then
# shellcheck disable=SC2086
python3 audit/bridge/uint/split.py "$work/out/closure.ndjson" "$work/Import.v" $emode $bound $pairs > "$work/log/at.txt"
if [ "$mode" = closure ]; then
  for a in $plain $lerefl $nat $u32 $utf8 $enc $dec $int $poly; do c=${a##*:}; has "${a%%=*}" && echo "Print Assumptions $c." >> "$work/Import.v"; done
  [ "$emode" = Fail ] && echo "Print Assumptions $(echo "$target" | tr . _)." >> "$work/Import.v"
fi
# shellcheck disable=SC2086
[ "$parts" -gt 1 ] && python3 audit/bridge/roots/parts.py "$work/Import.v" "$parts" ${CUTS:-} > "$work/log/parts.txt"
fi
compile() {  # compile FILE.v into log/FILE.log
  # ROOTS_TIME=1: the time of each sentence (a Load of a replacement file included) in log/FILE.time
  (cd "$work" && $time_cmd rocq compile -test-mode -w -register-all ${ROOTS_TIME:+-time-file "log/$1.time"} \
      -Q "$plugin/src" LeanImport -I "$plugin/src" -R . Roots "$1.v" > "log/$1.log" 2>&1)
}
rc=0
if [ "$parts" -eq 1 ]; then
  compile Import || rc=$?
else
  sed 's/^/  /' "$work/log/parts.txt"
  if [ "$part" -eq 0 ]; then ks=$(seq 1 "$parts"); else ks=$part; fi
  for k in $ks; do
    compile "Part$k" || rc=$?
    if [ "$rc" -eq 0 ] && [ "$k" -lt "$parts" ]; then
      n=0; for j in $(seq 1 "$k"); do n=$((n + $(grep -c '^Skipping' "$work/log/Part$j.log" || true))); done
      echo "stage $k of $parts: rocq exit 0, $n entries skipped so far, $(tail -1 "$work/log/Part$k.log")"
    fi
    [ "$rc" -eq 0 ] || break
  done
  cat $(for k in $(seq 1 "$parts"); do [ -f "$work/log/Part$k.log" ] && echo "$work/log/Part$k.log"; done) > "$work/log/Import.log"
  if [ "$rc" -eq 0 ] && [ "$k" -lt "$parts" ]; then exit 0; fi
fi
# the plugin's last "Done!" summary counts every entry declared so far (the replaced ones included)
entries=$(sed -n 's/^- \([0-9]*\) entries (.*/\1/p' "$work/log/Import.log" | tail -1)
# every "Skipping: ..." entry and every "Skipping scheme" (a recursor of an inductive) counts
skipped=$(grep -c '^Skipping' "$work/log/Import.log" || true)
used=$(grep -c ' is replaced by ' "$work/log/Import.log" || true)
python3 audit/bridge/scripts/skip_roots.py "$work/log/Import.log" > "$work/log/Import.roots"
roots=$(grep -c '' "$work/log/Import.roots" || true)
if [ "$rc" -ne 0 ]; then
  echo "rocq Import: FAILED, rocq exit $rc (log: $work/log/Import.log)"; tail -20 "$work/log/Import.log"
  if [ "$mode" = closure ]; then
    echo "  $skipped skipped entries, $roots roots before the stop (log/Import.roots):"
    sed 's/^/  /' "$work/log/Import.roots"
    echo "INCOMPLETE: the import stopped (rocq exit $rc) after ${entries:-0} entries, $skipped entries skipped"
  fi
  exit 1
fi
missing=0
for a in $plain $lerefl $nat $u32 $utf8 $enc $dec $int $poly; do
  n=${a%%=*}; c=${a##*:}
  # check: every listed root is in the export (a misspelt name would otherwise pass unused)
  has "$n" || { [ "$mode" = check ] && { echo "  $n is not in the export"; missing=$((missing + 1)); }; continue; }
  # a checked compatibility file (no Register line) replaces nothing: Lean's own proof of $n is imported, and
  # Import.v compiles the file at its load point in Error Mode Fail, so it has no use to count
  f=${a#*=}; f=${f%%:*}
  grep -q '^Register ' "$work/$f" ||
    { echo "  $f is a checked compatibility file (no Register line; Lean's own $n is imported)"; continue; }
  # one use of $c for each declared NAME that it replaces (one statement, one file: several NAMEs)
  k=0
  for b in $plain $lerefl $nat $u32 $utf8 $enc $dec $int $poly; do
    [ "${b##*:}" = "$c" ] && has "${b%%=*}" && k=$((k + 1))
  done
  u=$(grep -c -e " is replaced by $c (type and body convertible)" \
    -e " is replaced by $c (type and body convertible at [0-9]* universe level" "$work/log/Import.log" || true)
  [ "$u" -ge "$k" ] ||
    { echo "  the replacement $c of $n was not used$([ "$k" -gt 1 ] && echo " for each of its $k names ($u uses)")"; missing=$((missing + 1)); }
done
echo "  checked replacements used: $used" \
  "($(sed -n 's/^.* is replaced by \([^ ]*\) .*/\1/p' "$work/log/Import.log" | tr '\n' ' '))"
echo "  Print Assumptions of the replacements: $(awk '/^Closed under the global context/ { printf "%sclosed", sep; sep = "; "; ax = 0; next }
  /^Axioms:/ { printf "%s", sep; sep = "; "; ax = 1; next }
  ax && /^[^ ]/ && !/^TIME_/ { printf "%s%s", (ax > 1 ? " " : ""), $0; ax = 2; next } { ax = 0 }' "$work/log/Import.log")"
if [ "$skipped" -ne 0 ]; then
  # Error Mode "Fail" stops at the first error, so only closure gets here
  echo "  $skipped skipped entries, $roots roots (log/Import.roots):"
  sed 's/^/  /' "$work/log/Import.roots"
  [ "$missing" -eq 0 ] || echo "  ($missing replacements of this directory were not used)"
  echo "INCOMPLETE: $skipped entries skipped ($entries entries imported in Error Mode $emode)"
  exit 3
fi
[ "$missing" -eq 0 ] || { echo "FAILED: $missing replacements of this directory were not used (0 skipped)"; exit 1; }
echo "rocq Import: ok (Error Mode $emode), $entries entries imported, 0 skipped, $used checked replacements used, $(tail -1 "$work/log/Import.log")"
[ "$mode" = check ] || exit 0
# The assumption gate of each checked replacement: ../box/assumptions.sh on every
# theorem that a file loaded by Import.v registers as lean.<C>.checked (instance 0 or another), a standalone
# Print Assumptions log $work/pa/PA_<theorem>.log of `Require Roots.Import.`, against the entries of
# ../compose/trusted-assumptions.txt for the import: Lean's axioms and the approved import flags, which name
# the module ImportStep there and Import here (the same Lean declarations), and Lean.v's (Lean.*).
pa=$root/$work/pa
rm -rf "$pa"; mkdir -p "$pa"
sed -n 's/^ImportStep\./Import./p; /^Lean\./p' audit/bridge/compose/trusted-assumptions.txt > "$pa/roots-trusted.txt"
# (each theorem once: a file of one statement registers its lemma for several NAMEs; a Register line broken after
# "as", as in BoxTaggedWordEqTaggedWord.v, is joined first: the gate had missed that theorem)
thms=$(for f in $(sed -n 's/^Load "\(.*\)"\.$/\1/p' "$work/Import.v"); do
  sed -n "/^Register [A-Za-z0-9_.']* as\$/{N;s/\n */ /};s/^Register \([A-Za-z0-9_.']*\) as lean\.[^ ]*\.checked\.\$/\1/p" "$work/$f"; done | awk '!s[$0]++')
inc="-Q $plugin/src LeanImport -I $plugin/src -R $root/$work Roots"
# shellcheck disable=SC2016
printf '%s\n' $thms | xargs -P "${ROOTS_JOBS:-4}" -I{} sh -c 'k=$(echo "$3" | tr . _)
  BOX_INCLUDES="$1" sh "$4/audit/bridge/box/assumptions.sh" "$2" "$k" Roots.Import "Roots.Import.$3" "$2/roots-trusted.txt" \
    > "$2/gate-$k.txt" 2>&1; echo "rc $?" >> "$2/gate-$k.txt"' _ "$inc" "$pa" {} "$root"
n_ok=0; n_bad=0
for t in $thms; do
  k=$(echo "$t" | tr . _)
  if grep -qx 'rc 0' "$pa/gate-$k.txt"; then n_ok=$((n_ok + 1)); else n_bad=$((n_bad + 1)); grep -v '^rc ' "$pa/gate-$k.txt" | sed 's/^/  /'; fi
done
echo "  assumption gate of the checked replacements: $n_ok ok, $n_bad FAILED, of $(printf '%s\n' $thms | grep -c .) registered by the loaded files" \
  "(box/assumptions.sh, logs $work/pa/PA_*.log, list $work/pa/roots-trusted.txt: $(grep -c . "$pa/roots-trusted.txt") entries)"
[ "$n_bad" -eq 0 ] || { echo "FAILED: $n_bad checked replacements have assumptions outside the list"; exit 1; }
