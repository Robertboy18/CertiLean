#!/usr/bin/env bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
# audit/bridge/certify/params/box-export.sh: the
# import of link 3 for the Box at every certify row with an entry certificate, ONE export for all of
# them.  Run from the root of a tree whose library is built (`lake build`: LeanCodegen.EndToEnd.EntryCheck
# and the modules the entry certificates import), with
#   C4_BRIDGE   the certify bridge's compiled compose directory of the same tree (build/bridge/certify/
#               compose of audit/bridge/certify/run.sh all: out/step.ndjson, lit/BridgeGeneralEntry.olean,
#               ImportStep.vo; only read);
#   LEAN4EXPORT the lean4export binary (tag v4.35.0);
#   OUT         the output directory (default build/bridge/certify/box; removed first).
# Steps, one line each; exits non-zero at the first failed step:
#   1. the rows' entry certificates (audit/bridge/certify/entry/check.sh, one lean process each, the
#      rows of `rowgen.py box-rows`) as the modules LeanCodegenEntryCertificate.<F> in OUT/lean;
#   2. params/release/BoxProbe.lean (rowgen.py's render_box_probe, checked by regen-check) as the module
#      BridgeReleaseBox, with BridgeGeneralEntry the step's own module (C4_BRIDGE/lit);
#   3. lean4export of BridgeReleaseBox.box alone, delta.py over the step (STATEMENT True: the
#      constants of the closure that the step does not declare, each declared in it the same), the
#      checked sparse-match equations of gen_sparse.py, the _sparseCasesOn replacements and the checked
#      replacements of ../../roots/lists.sh, and split.py in Error Mode Fail: OUT/rocq/BoxImport.v (the
#      module CertBox.BoxImport over Bridge.ImportStep) and the replacement files it Loads;
#   4. only with BOX_IMPORT_TIMEOUT set (seconds; a Rocq run; LEAN_IMPORT the
#      plugin tree; BOX_LINE_TIMEOUT, when set, every Set Lean Line Timeout of the file): its compile,
#      OUT/rocq/BoxImport.vo, which check-c4link.sh's Box block reads as C4_BOX=OUT/rocq; without it,
#      "box import: not tried".  BOX_DEADLINE (epoch seconds), when set, shortens the import's timeout so
#      that it ends by then (its own deadline).
# The rows of both forms of entry certificate (rowgen.py's cert_form: `M FILE
# FORM` lines of box-rows); step 3 checks that the delta declares each form's check and soundness
# theorem (fragment: BridgeGeneralEntry.Entry.check, .check_sound; calls:
# LeanCodegen.EndToEnd.EntryCheck.Calls.Certificate, .check, .check_sound) and every row's certificate,
# and that every name a params/release/ReleaseBox_<M>.v takes from CertBox.BoxImport is the Rocq name
# (`.` as `_`) of a constant the delta declares and every name it takes from Bridge.ImportStep is the
# Rocq name of a constant of the step the delta does not redeclare.
# BOX_SET=S exports row set S's probe instead (a set of
# `rowgen.py` other than certify, e.g. t4q1; the same steps 1-4 at S's files), with
#   BOX_SET       the set: the rows of `ROWGEN_SET=S rowgen.py box-rows`, the probe params/S/release/
#                 BoxProbe.lean and, for the names, params/S/release/ReleaseBox_*.v;
#   BOX_CERT_DIR  the directory of the set's certificate files LeanCodegenEntryCertificate/<tag>.lean
#                 (entry/check.sh reads them as ENTRY_CERT_DIR); by default
#                 `ROWGEN_SET=S rowgen.py cert-dir`, the set's directory in the repository after
#                 rowgen.py's sha256 check against measure/t4-entry.txt (set t4q1:
#                 audit/bridge/certify/t4/t4q1, restored by commit 3c807a421 with
#                 measure/t4entry.py at the run's tree 99e7f464c; restoring them validates nothing
#                 against the current pipeline); required at a set whose files are not in the
#                 repository (set t4: e.g. the --install directory of measure/t4entry.py);
#   BOX_LEAN_PATH the search path of the set's quarter's library (the tree the quarter was compiled at,
#                 e.g. <lake build dir>/lib/lean:<toolchain prefix>/lib/lean), in place of this tree's
#                 `lake env` LEAN_PATH, for the certificates (as ENTRY_LEAN_PATH) and the probe;
#   C4_BRIDGE     the quarter's certify bridge (its compose step), not this tree's;
#   OUT           default build/bridge/certify/box-S.
# Without BOX_SET the script is the certify set's, as before.
set -eu
: "${C4_BRIDGE:?set C4_BRIDGE}" "${LEAN4EXPORT:?set LEAN4EXPORT}"
C4_BRIDGE=$(cd "$C4_BRIDGE" && pwd -P)
[ -s "$C4_BRIDGE/out/step.ndjson" ] || { echo "box-export: no $C4_BRIDGE/out/step.ndjson"; exit 1; }
[ -s "$C4_BRIDGE/lit/BridgeGeneralEntry.olean" ] || { echo "box-export: no $C4_BRIDGE/lit/BridgeGeneralEntry.olean"; exit 1; }
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
set_name=${BOX_SET:-certify}
if [ "$set_name" = certify ]; then
  rel=$here/release
  out=${OUT:-$root/build/bridge/certify/box}
else
  [ -n "${BOX_CERT_DIR:-}" ] || BOX_CERT_DIR=$(ROWGEN_SET=$set_name python3 "$here/rowgen.py" cert-dir) ||
    { echo "box-export: BOX_SET=$set_name: set BOX_CERT_DIR (rowgen.py cert-dir: none in the repository)"; exit 1; }
  : "${BOX_LEAN_PATH:?set BOX_LEAN_PATH (BOX_SET=$set_name)}"
  rel=$here/$set_name/release
  [ -s "$rel/BoxProbe.lean" ] || { echo "box-export: BOX_SET=$set_name: no $rel/BoxProbe.lean"; exit 1; }
  BOX_CERT_DIR=$(cd "$BOX_CERT_DIR" && pwd -P)
  out=${OUT:-$root/build/bridge/certify/box-$set_name}
fi
case $out in /*) ;; *) out=$root/$out ;; esac
case $out in /|"$root"|"$root/") echo "box-export: refusing OUT=$out" >&2; exit 2 ;; esac
rm -rf "$out"
mkdir -p "$out/lean" "$out/out" "$out/log" "$out/rocq"
cd "$root"
time_cmd="/usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB"
# 1. the entry certificates of the rows that have one
if [ "$set_name" = certify ]; then
  python3 "$here/rowgen.py" box-rows > "$out/log/box-rows.txt"
else
  ROWGEN_SET=$set_name python3 "$here/rowgen.py" box-rows > "$out/log/box-rows.txt"
fi
tags=$(awk '$2 != "none" && $2 != "-" {print $2}' "$out/log/box-rows.txt")
forms=$(awk '$2 != "none" && $2 != "-" {print $3}' "$out/log/box-rows.txt" | sort -u | tr '\n' ' ')
none=$(awk '$2 == "none" {print $1}' "$out/log/box-rows.txt" | tr '\n' ' ')
[ -n "$tags" ] || { echo "box-export: no row of $set_name's table has an entry certificate"; exit 1; }
if [ "$set_name" != certify ]; then
  for t in $tags; do
    [ -s "$BOX_CERT_DIR/LeanCodegenEntryCertificate/$t.lean" ] || { echo "box-export: no $BOX_CERT_DIR/LeanCodegenEntryCertificate/$t.lean"; exit 1; }
  done
  echo "box-export: set $set_name: certificate files of $BOX_CERT_DIR (sha256 $(cat "$BOX_CERT_DIR"/LeanCodegenEntryCertificate/*.lean | sha256sum | cut -c1-16) of the $(ls "$BOX_CERT_DIR"/LeanCodegenEntryCertificate/*.lean | wc -l) files in name order), LEAN_PATH $BOX_LEAN_PATH, bridge $C4_BRIDGE"
  export ENTRY_CERT_DIR=$BOX_CERT_DIR ENTRY_LEAN_PATH=$BOX_LEAN_PATH
fi
# shellcheck disable=SC2086
sh audit/bridge/certify/entry/check.sh "$out/lean" $tags > "$out/log/certificates.txt" 2>&1 ||
  { cat "$out/log/certificates.txt"; echo "box-export: certificates: FAILED"; exit 1; }
echo "box-export: certificates: $(echo $tags | wc -w) of $(wc -l < "$out/log/box-rows.txt") rows ($(awk '$3 == "fragment"' "$out/log/box-rows.txt" | wc -l) fragment form, $(awk '$3 == "calls"' "$out/log/box-rows.txt" | wc -l) calls form; without one: ${none:-none}), $(grep -c ': exit 0, 0 error(s), ' "$out/log/certificates.txt") elaborated with exit 0 and no error; slowest: $(sed -n 's/^\([^:]*\): exit 0.*TIME_\([0-9.]*\)_s_MAXRSS_\([0-9]*\)_KB$/\2 s \1/p' "$out/log/certificates.txt" | sort -g -r | head -1)"
# 2. the probe
if [ "$set_name" = certify ]; then
  lean_path=$(lake env printenv LEAN_PATH):$C4_BRIDGE/lit:$out/lean
else
  lean_path=$BOX_LEAN_PATH:$C4_BRIDGE/lit:$out/lean
fi
cp "$rel/BoxProbe.lean" "$out/lean/BridgeReleaseBox.lean"
LEAN_PATH=$lean_path $time_cmd lean --root="$out/lean" -o "$out/lean/BridgeReleaseBox.olean" \
  "$out/lean/BridgeReleaseBox.lean" > "$out/log/probe.log" 2>&1 ||
  { tail -20 "$out/log/probe.log"; echo "box-export: probe BridgeReleaseBox: FAILED"; exit 1; }
echo "box-export: probe BridgeReleaseBox (params/${rel#"$here"/}/BoxProbe.lean): ok, $(tail -1 "$out/log/probe.log")"
# 3. the export of BridgeReleaseBox.box over the step
cp audit/bridge/uint/*.v audit/bridge/lcnf/*.v audit/bridge/roots/*.v "$out/rocq/"
set -f   # the names contain "?"
. audit/bridge/roots/lists.sh
thm=BridgeReleaseBox.box
LEAN_PATH=$lean_path $time_cmd "$LEAN4EXPORT" BridgeReleaseBox -- "$thm" \
  > "$out/out/box.ndjson" 2> "$out/log/export.log" ||
  { tail -5 "$out/log/export.log"; echo "box-export: lean4export $thm: FAILED"; exit 1; }
echo "box-export: lean4export $thm: $(wc -l < "$out/out/box.ndjson") lines, $(tail -1 "$out/log/export.log")"
python3 audit/bridge/box/delta.py "$out/out/box.ndjson" "$C4_BRIDGE/out/step.ndjson" "$thm" True \
  "$out/out/delta-box.ndjson" > "$out/log/delta.log" 2>&1 || { cat "$out/log/delta.log"; echo "box-export: delta over the step: FAILED"; exit 1; }
grep '^bind: \|^delta: ' "$out/log/delta.log" | sed "s/^/box-export: /"
declared=$(python3 audit/bridge/scripts/ndjson_names.py "$out/out/delta-box.ndjson" | awk '{print $3}')
echo "$declared" > "$out/log/declared.txt"
# each form's check and soundness theorem and every row's certificate are constants of the import
need=
case " $forms " in *" fragment "*) need="BridgeGeneralEntry.Entry.check BridgeGeneralEntry.Entry.check_sound" ;; esac
case " $forms " in *" calls "*) need="$need LeanCodegen.EndToEnd.EntryCheck.Calls.Certificate LeanCodegen.EndToEnd.EntryCheck.Calls.check LeanCodegen.EndToEnd.EntryCheck.Calls.check_sound" ;; esac
for c in $need \
    $(for t in $tags; do echo "LeanCodegenEntryCertificate.$(echo "$t" | sed 's/_2e_/./g').certificate"; done); do
  grep -qxF "$c" "$out/log/declared.txt" || { echo "box-export: $c is not declared by the delta"; exit 1; }
done
# every name the ReleaseBox files take from the import is declared by the delta, every name they take
# from the step is the step's and not redeclared (the Rocq name of a Lean constant: `.` as `_`; read from
# the two exports, constructors and recursors included)
python3 - "$out/out/delta-box.ndjson" "$C4_BRIDGE/out/step.ndjson" "$rel" > "$out/log/box-names.txt" <<'PY' ||
import glob, json, os, re, sys
def rocq(path):
    """The Rocq names of the constants an NDJSON export declares: every definition, theorem, axiom,
    opaque, quotient constant, and every type, constructor and recursor of an inductive."""
    names, out = {0: ""}, set()
    for l in open(path):
        d = json.loads(l)
        if "in" in d:
            x = d.get("str") or d["num"]
            s = x["str"] if "str" in d else str(x["i"])
            p = names.get(x["pre"], "")
            names[d["in"]] = p + "." + s if p else s
            continue
        k = next(iter(d))
        v = d[k]
        if k not in ("def", "thm", "axiom", "opaque", "quot", "inductive") or not isinstance(v, dict):
            continue
        for e in [v] + v.get("types", []) + v.get("ctors", []) + v.get("recs", []):
            if isinstance(e, dict) and isinstance(e.get("name"), int) and e["name"] in names:
                out.add(names[e["name"]].replace(".", "_"))
    return out
delta, step = rocq(sys.argv[1]), rocq(sys.argv[2])
bad, nb, ns = [], set(), set()
files = sorted(glob.glob(os.path.join(sys.argv[3], "ReleaseBox_*.v")))
for f in files:
    t = open(f, encoding="utf-8").read()
    t = re.sub(r"\(\*.*?\*\)", " ", t, flags=re.S)
    for n in re.findall(r"\bCertBox\.BoxImport\.([A-Za-z0-9_']+)", t):
        nb.add(n)
        if n not in delta:
            bad.append(f"{f}: CertBox.BoxImport.{n} is not declared by the delta")
    for n in re.findall(r"\bBridge\.ImportStep\.([A-Za-z0-9_']+)", t):
        ns.add(n)
        if n not in step or n in delta:
            bad.append(f"{f}: Bridge.ImportStep.{n} is " + ("redeclared by the delta" if n in delta else "not a constant of the step"))
print("\n".join(bad) if bad else f"{len(files)} ReleaseBox files: {len(nb)} names of CertBox.BoxImport, each declared by the delta; {len(ns)} of Bridge.ImportStep, each the step's")
sys.exit(1 if bad or not files else 0)
PY
  { cat "$out/log/box-names.txt"; echo "box-export: the names of params/${rel#"$here"/}/ReleaseBox_*.v: FAILED"; exit 1; }
echo "box-export: names: $(cat "$out/log/box-names.txt")"
eqp=$(python3 audit/bridge/roots/gen_sparse.py eqs "$out/out/box.ndjson" "$out/rocq" \
  --declared "$out/log/declared.txt" 2> "$out/log/eqs.txt") || { cat "$out/log/eqs.txt"; exit 1; }
sed "s/^/box-export: /" "$out/log/eqs.txt"
poly_export "$out/out/box.ndjson" "$out/rocq" "$out/log/declared.txt" 2> "$out/log/poly.txt" ||
  { cat "$out/log/poly.txt"; exit 1; }
sed "s/^/box-export: /" "$out/log/poly.txt"
has() { echo "$declared" | grep -qxF "$1"; }
roots_pairs
pairs="$pairs $eqp"
# shellcheck disable=SC2086
python3 audit/bridge/uint/split.py "$out/out/delta-box.ndjson" "$out/rocq/BoxImport.v" Fail - $pairs \
  > "$out/log/split.txt" || { cat "$out/log/split.txt"; echo "box-export: split BoxImport.v: FAILED"; exit 1; }
sed -i '1a Require Import Bridge.ImportStep.' "$out/rocq/BoxImport.v"
echo "box-export: BoxImport.v: $(echo "$declared" | grep -c .) constants declared over the step, $(grep -c '^Load ' "$out/rocq/BoxImport.v") replacement files loaded ($(awk '{print $1}' "$out/log/split.txt" | tr '\n' ' '))"
# 4. the import (a Rocq job)
if [ -z "${BOX_IMPORT_TIMEOUT:-}" ]; then
  echo "box-export: box import: not tried (BOX_IMPORT_TIMEOUT not set)"; echo "box-export: ok"; exit 0
fi
: "${LEAN_IMPORT:?set LEAN_IMPORT (the rocq-lean-import plugin tree) for the import}"
inc="-Q $LEAN_IMPORT/src LeanImport -I $LEAN_IMPORT/src -R $C4_BRIDGE Bridge -R $out/rocq CertBox"
cd "$out/rocq"
if [ -n "${BOX_LINE_TIMEOUT:-}" ]; then
  sed -i -E "s/^Set Lean Line Timeout [0-9]+\.( \(\*.*\*\))?$/Set Lean Line Timeout $BOX_LINE_TIMEOUT./" BoxImport.v
  echo "box-export: every Line Timeout $BOX_LINE_TIMEOUT s ($(grep -c "^Set Lean Line Timeout $BOX_LINE_TIMEOUT\." BoxImport.v) in BoxImport.v)"
fi
limit=$BOX_IMPORT_TIMEOUT
if [ -n "${BOX_DEADLINE:-}" ]; then
  left=$((BOX_DEADLINE - $(date +%s)))
  [ "$left" -gt 60 ] || { echo "box-export: box import: not tried (${left} s to BOX_DEADLINE)"; exit 1; }
  [ "$left" -lt "$limit" ] && limit=$left
fi
echo "box-export: box import: timeout $limit s"
# shellcheck disable=SC2086
if $time_cmd timeout "$limit" rocq compile -w -register-all -time $inc BoxImport.v > "$out/log/import.log" 2>&1; then
  echo "box-export: box import: ok, $(tail -1 "$out/log/import.log"), $(grep -c '^Chars' "$out/log/import.log") sentences; $(grep -- '^- [0-9]* entries' "$out/log/import.log" | tr '\n' ' ')"
else
  grep -v '^Chars' "$out/log/import.log" | tail -8
  echo "box-export: box import: FAILED, $(tail -1 "$out/log/import.log"); $(grep -- '^- [0-9]* entries' "$out/log/import.log" | tr '\n' ' '); slowest: $(grep '^Chars' "$out/log/import.log" | sort -t' ' -k6 -g -r 2>/dev/null | head -3 | cut -c1-160 | tr '\n' ';')"
  exit 1
fi
echo "box-export: ok"
