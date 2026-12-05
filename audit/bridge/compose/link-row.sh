#!/bin/bash
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# link-row.sh ROOT TREE PLUGIN (route (b) at the link's two units): ONE recorded-oracle
# row for both units of AllocSep.v's link, run by alloc-link.sh (bash, not sourced) right after
# compose/alloc-row.sh (run with AR_KEEP_TREE=1, so that its recording ccomp is here) and before it
# compiles audit/compcert/AllocRowU.v.  Writes ROOT/build/bridge/link-row; its all/ holds a link to every
# file of ROOT/build/bridge/certify/asmbridge-gate/all and the row's own files, compiled there.
#   1. the export: alloc-row.sh's recording ccomp (canonical identifiers, as clightgen numbers them),
#      installed as bin/ccomp-cert beside ccomp-cert's compcert.ini, compiles helper-exports'
#      WrapOf.c and WrapOfWrap.c at helper-exports' own command line (line 2 of WrapOfWrap.s),
#      CCOMP_CANONICAL_ATOMS=1, with and without CCOMP_RECORD_PARAMS: .s and .v equal, and the .s is
#      helper-exports' WrapOfWrap.s (ccomp-cert's) but line 2.
#   2. the record RowU: the model's record (alloc-row.sh's rec.txt, the AllocModel row) and the export's,
#      in one file; record-params.py refuses two answers at one key, and this step refuses two answers
#      at one identifier (SelectOp.symbol_is_relocatable, Inlining.should_inline).
#   3. the Rocq files of two rows of that one record: LinkModel (program LinkModelWrap.prog, alloc-row.sh's
#      export of alloc_model.c) and LinkExport (program AllocLink.export_named: ccomp's export of
#      WrapOfWrap.c at clightgen's identifiers and the model's lean_object tag), Endpoint_LinkExport's
#      Row and RowAB module aliases of Endpoint_LinkModel's (one instance Make(RowU) of both units), its
#      Recorded, Oracles and OraclesLTL modules aliases of LinkModel's (the same files but the unit's name), and
#      BackRowLink.v (clightback.py gen-at at that instance); rocq compile in the order of their
#      "From LeanCodegenParams Require" lines.
#   4. the artifact check of both rows (the premises of AllocRowU.v's
#      printed_link_asm_behaves): audit/bridge/certify/artifact.sh, compose's artifact step, once at the
#      row LinkModel (C file alloc_model.c, -I the toolchain's include, as alloc-row.sh compiles it) and
#      once at LinkExport (WrapOfWrap.c and WrapOf.c, -I helper-exports' include, at helper-exports' own
#      command line), over all/, with ccomp-artifact built from alloc-row's tree (CERT_TREE; canonical
#      atoms, ARTIFACT_CANONICAL_ATOMS=1, as the rows' identifiers are clightgen's): the pinned ccomp-cert's
#      .s is, byte for byte, RowVal_<row>.asm13 printed as ccomp prints its own result, it is the pinned .s
#      (alloc-row's ref/AllocModelWrap.s; helper-exports' WrapOfWrap.s) but line 2, and the two negative
#      tests are rejected (at LinkModel, whose assembly has no immediate move, the second one changes a
#      move's displacement: artifact.sh's step 4).  The pinned dirs are pin/<row>Wrap/export: those C files and .s files under the
#      row's name (line 2's file names changed to it, every other line the same).
# Nothing here is a claim: AllocRowU.v's theorems are, and they need none of these steps to be sound
# (the row's values are closed terms; every value of them is a CompCert instance).  Removes alloc-row's
# tree after step 4, and the artifact copies of it.  Ends "link row: ok, ...".
set -u
root=$1 tree=$2 plugin=$3
lr_t0=$(date +%s)
out=$root/build/bridge/link-row
ar=$root/build/bridge/alloc-row
he=$root/build/helper-exports
P=$root/audit/bridge/certify/params
gate=$root/build/bridge/certify/asmbridge-gate/all
cert=$(cd "${CERT_TREE:?set CERT_TREE to the certified CompCert 3.18 tree that frontend/build-ccomp-cert.sh makes}" && pwd -P) || { echo "link row: no CERT_TREE"; exit 1; }
die() { rm -rf "$ar/tree" "$out"/artifact-*/tree; echo "link row: FAILED: $* ($(( $(date +%s) - lr_t0 )) s)"; exit 1; }
for f in "$gate/CompCertP7.vo" "$root/build/compose/AllocLink.vo" "$he/WrapOfWrap.c" "$he/WrapOf.c" "$he/WrapOfWrap.s" \
    "$ar/tree/ccomp" "$ar/rec.txt" "$ar/rec/AllocModelWrap.v" "$ar/ref/AllocModelWrap.c" "$ar/ref/AllocModelWrap.s" \
    "$root/audit/bridge/certify/artifact.sh"; do
  [ -f "$f" ] || die "$f is missing"
done
rm -rf "$out" && mkdir -p "$out/log" "$out/plain" "$out/rec" "$out/all" || die mkdir

# 1. the export
mkdir -p "$ar/tree/bin" && cp "$ar/tree/ccomp" "$ar/tree/bin/ccomp-cert" && cp "$cert/bin/compcert.ini" "$ar/tree/bin/compcert.ini" ||
  die "install bin/ccomp-cert"
Y=WrapOfWrap
line2=$(sed -n 2p "$he/$Y.s")
case $line2 in "# Command line: "*) ;; *) die "line 2 of $Y.s is not the command line" ;; esac
eargs=$(printf '%s\n' "${line2#\# Command line: }" | sed "s| -export-clight ExportWrapOfWrap.v | -export-clight LinkExportCanon.v |")
case $eargs in *"-export-clight LinkExportCanon.v $Y.c -o $Y.s") ;; *) die "unexpected command line: $eargs" ;; esac
echo "link row: the export's command line: $eargs"
for d in plain rec; do cp "$he/WrapOf.c" "$he/$Y.c" "$out/$d/" || die "cp $Y.c"; done
# shellcheck disable=SC2086
(cd "$out/plain" && env -u CCOMP_RECORD_PARAMS CCOMP_CANONICAL_ATOMS=1 "$ar/tree/bin/ccomp-cert" $eargs) || die "export compile"
# shellcheck disable=SC2086
(cd "$out/rec" && CCOMP_RECORD_PARAMS="$out/rec-e.txt" CCOMP_CANONICAL_ATOMS=1 "$ar/tree/bin/ccomp-cert" $eargs) || die "recording compile"
[ -s "$out/rec-e.txt" ] || die "no record"
cmp "$out/plain/$Y.s" "$out/rec/$Y.s" && cmp "$out/plain/LinkExportCanon.v" "$out/rec/LinkExportCanon.v" || die "the record changed the compilation"
cmp <(sed 2d "$out/rec/$Y.s") <(sed 2d "$he/$Y.s") || die "the export's .s differs from helper-exports' (ccomp-cert's) but line 2"

# 2. the record RowU
python3 - "$ar/rec.txt" "$out/rec-e.txt" "$out/rec.txt" <<'PY' || die "the record RowU"
import re, sys
body, seen = [], {}
for p in sys.argv[1:3]:
    ls = open(p).read().splitlines()
    assert ls[0] == "record-params v1" and re.fullmatch(r"end \d+", ls[-1]) and int(ls[-1].split()[1]) == len(ls) - 2, p
    body += ls[1:-1]
    for ln in ls[1:-1]:
        m = re.fullmatch(r"(SelectOp\.symbol_is_relocatable|Inlining\.should_inline) (\d+) (\S+) (true|false) calls \d+", ln)
        if m:
            seen.setdefault((m.group(1), m.group(2)), set()).add((m.group(3), m.group(4), p))
bad = {k: v for k, v in seen.items() if len({a for _, a, _ in v}) > 1}
for (k, i), v in sorted(bad.items()):
    print(f"link row: two answers of {k} at {i}: {sorted(v)}")
both = sorted(k for k, v in seen.items() if len({f for _, _, f in v}) > 1 and k not in bad)
print(f"link row: record RowU: {len(body)} lines; identifier answers asked in both units (the same): {len(both)}")
open(sys.argv[3], "w").write("record-params v1\n" + "\n".join(body) + f"\nend {len(body)}\n")
sys.exit(1 if bad else 0)
PY

# 3. the Rocq files
cd "$out/all" || die "cd all"
[ -z "$(ls "$gate" | grep -E "_Link(Model|Export)\.|^Link(Model|Export)Wrap\.|^BackRowLink\.")" ] || die "the gate set has files of the rows"
for f in "$gate"/*; do ln -s "$f" . || die "ln $f"; done
cp "$ar/rec/AllocModelWrap.v" LinkModelWrap.v || die "cp LinkModelWrap.v"
cat > LinkExportWrap.v <<'V'
(* compose/link-row.sh: the row LinkExport's program, AllocLink.v's export_named (ccomp's export of
   WrapOfWrap.c at clightgen's identifiers and the model's lean_object tag). *)
From compcert Require Clight.
From Bridge Require AllocLink.
Definition prog : Clight.program := Bridge.AllocLink.export_named.
V
rec=$out/rec.txt
before=$(ls | sort)
for M in LinkModel LinkExport; do
  W=${M}Wrap
  python3 "$P/record-params.py" rocq "$rec" "$M" > "Recorded_$M.v" || die "record-params.py rocq $M"
  python3 "$P/record-params.py" oracles "$rec" "$M" rtlgen > "Oracles_$M.v" || die "record-params.py oracles rtlgen $M"
  python3 "$P/record-params.py" oracles "$rec" "$M" ltl > "OraclesLTL_$M.v" || die "record-params.py oracles ltl $M"
  python3 "$P/functorize.py" row 1 "$M" "$W" > "Row1_$M.v" || die "functorize.py row 1 $M"
  python3 "$P/functorize.py" row 2 "$M" "$W" "$rec" > "Row2_$M.v" || die "functorize.py row 2 $M"
  python3 "$P/functorize.py" row 3 "$M" "$W" > "Row3_$M.v" || die "functorize.py row 3 $M"
  python3 "$P/rowgen.py" gen "$M" . --rec "$rec" > "$out/log/rowgen-$M.log" 2>&1 || { cat "$out/log/rowgen-$M.log"; die "rowgen.py gen $M"; }
done
# The row LinkExport's parameter modules are LinkModel's (module aliases): record-params.py writes the same three
# files at both rows of the one record RowU but the unit's name (checked here), and an alias is the same constant in
# the kernel, so that Make(RowU)'s passes at the two rows' modules (RowCClight_LinkExport.v's links, Row2_LinkExport's
# RowP2) are one term.  As two copies, RowCClight_LinkExport.v's link_select (RowC's Selection against
# Row2_LinkExport.RowP2's) does not end in 150 s: the conversion unfolds the two
# copies' constants.
python3 - <<'PY' || die "the LinkExport parameter aliases"
fs = (("Recorded", "LinkExport", "LinkModel", "record-params.py rocq"),
      ("Oracles", "LinkExport_more_likely", "LinkModel_more_likely", "record-params.py oracles rtlgen"),
      ("OraclesLTL", "LinkExport_ltl", "LinkModel_ltl", "record-params.py oracles ltl"))
for f, me, mm, how in fs:
    e, m = open(f"{f}_LinkExport.v").read(), open(f"{f}_LinkModel.v").read()
    assert "LinkModel" not in e and "LinkExport" not in m, f
    assert e.count(f"\nModule {me}") == 1 and m.count(f"\nModule {mm}") == 1, f
    assert e.replace("LinkExport", "\0") == m.replace("LinkModel", "\0"), f"{f}_LinkExport.v is not {f}_LinkModel.v at the other unit's name"
    open(f"{f}_LinkExport.v", "w").write(
        f"(* compose/link-row.sh: the row LinkExport's {f} module is the row LinkModel's ({f}_LinkModel.v), a module\n"
        f"   alias: {how} writes the same file at both rows of the record RowU but the unit's name\n"
        f"   (checked by link-row.sh), and as an alias it is the same constant in the kernel. *)\n"
        f"From LeanCodegenParams Require {f}_LinkModel.\n"
        f"Module {me} := {f}_LinkModel.{mm}.\n")
print("link row: Recorded, Oracles and OraclesLTL_LinkExport.v are module aliases of LinkModel's (the same files but the unit's name)")
PY
# Row3's more_likely_calls_at_row: RowU's more_likely_calls counts both units' calls, so each unit's lemma states
# its own recording's count, and Row3_LinkExport.v states that RowU's count is the two units' Sifthenelse keys together.
python3 - "$ar/rec.txt" "$out/rec-e.txt" "$rec" <<'PY' || die "the Row3 call counts"
import re, sys
def calls(p):
    ms = [re.fullmatch(r"RTLgen\.more_likely #\d+ key -?\d+ (?:true|false) calls (\d+)", l) for l in open(p).read().splitlines()]
    return sum(int(m.group(1)) for m in ms if m)
nm, ne, nu = (calls(p) for p in sys.argv[1:4])
assert nm + ne == nu, f"more_likely calls: model {nm} + export {ne} != RowU {nu}"
for M, k in (("LinkModel", nm), ("LinkExport", ne)):
    p = f"Row3_{M}.v"; s = open(p).read()
    old = f"  List.length (program_ifs_keys Row2_{M}.cminorsel_out) = {M}_more_likely.more_likely_calls.\n"
    assert s.count(old) == 1, p
    s = s.replace(old, f"  List.length (program_ifs_keys Row2_{M}.cminorsel_out) = {k}%nat.  (* this unit's recorded calls (compose/link-row.sh) *)\n")
    if M == "LinkExport":
        req = "From LeanCodegenParams Require CompCertP3 LinkExportWrap Row2_LinkExport.\n"
        assert s.count(req) == 1, "Row3_LinkExport require"
        s = s.replace(req, req + "From LeanCodegenParams Require Row2_LinkModel Row3_LinkModel.\n")
        d = "Definition rtl_out : RTL.program :=\n"
        assert s.count(d) == 1, "rtl_out"
        s = s.replace(d, "(** compose/link-row.sh: the record RowU has both units' calls of [more_likely], as many as the two\n"
                         "    units' Sifthenelse keys together. *)\n"
                         "Lemma more_likely_calls_rowu :\n"
                         "  (List.length (program_ifs_keys Row2_LinkModel.cminorsel_out)\n"
                         "   + List.length (program_ifs_keys Row2_LinkExport.cminorsel_out))%nat = LinkExport_more_likely.more_likely_calls.\n"
                         "Proof. rewrite Row3_LinkModel.more_likely_calls_at_row, more_likely_calls_at_row. reflexivity. Qed.\n\n" + d)
    open(p, "w").write(s)
print(f"link row: Row3 call counts: model {nm}, export {ne}, RowU {nu}")
PY
python3 - Endpoint_LinkExport.v <<'PY' || die "the Endpoint_LinkExport aliases"
import re, sys
p = sys.argv[1]; s = open(p).read()
req = "From LeanCodegenParams Require LinkExportWrap Row2_LinkExport.\n"
assert s.count(req) == 1, "require line"
s = s.replace(req, req + "From LeanCodegenParams Require Endpoint_LinkModel.\n")
m = re.search(r"^Module Row\.\n.*?^End Row\.\n", s, re.M | re.S)
assert m, "Module Row"
s = s[:m.start()] + ("(* compose/link-row.sh: Row and RowAB are Endpoint_LinkModel's (module aliases), so that RowC\n"
                     "   is the one instance Make(RowU) of both units. *)\nModule Row := Endpoint_LinkModel.Row.\n") + s[m.end():]
old = "Module RowAB := AsmBridge.AsmBridge Row.\n"
assert s.count(old) == 1, "RowAB"
s = s.replace(old, "Module RowAB := Endpoint_LinkModel.RowAB.\n")
open(p, "w").write(s)
PY
# RowCClight's pass 1: [simpl_locals_C] by link_simpl's conversion (RowC.C1's SimplLocals is Row1's RowP1's) from
# Row1's simpl_locals_at_row, which computes only that SimplLocals succeeds. The template's vm_compute of the whole
# equation normalizes both Clight programs; at the export (AllocLink.export_named, clightgen's long identifiers) that
# does not end in 1100 s, where Row1_LinkExport.v compiles in 4 s.
python3 - <<'PY' || die "RowCClight's simpl_locals_C"
for M in ("LinkModel", "LinkExport"):
    p = f"RowCClight_{M}.v"; s = open(p).read()
    st = f"Lemma simpl_locals_C :\n  RowC.C1.SimplLocals.transf_program {M}Wrap.prog = OK Row1_{M}.simpl_locals_out.\n"
    old = "(** Pass 1 at RowC.C1. *)\n" + st + "Proof. vm_compute. reflexivity. Qed.\n"
    assert s.count(old) == 1, p
    s = s.replace(old, f"(** Pass 1 at RowC.C1, by conversion from Row1_{M}.simpl_locals_at_row (compose/link-row.sh). *)\n" + st +
                  f"Proof.\n  assert (E: RowC.C1.SimplLocals.transf_program = Row1_{M}.RowP1.SimplLocals.transf_program) by reflexivity.\n"
                  f"  rewrite E. exact Row1_{M}.simpl_locals_at_row.\nQed.\n")
    h = "1 SimplLocals at RowC.C1 ([simpl_locals_C], vm_compute)"
    assert s.count(h) == 1, p + " header"
    s = s.replace(h, f"1 SimplLocals at RowC.C1 ([simpl_locals_C], Row1_{M}'s by conversion)")
    open(p, "w").write(s)
print("link row: RowCClight's simpl_locals_C by conversion from Row1's simpl_locals_at_row (LinkModel, LinkExport)")
PY
python3 "$root/audit/bridge/compose/clightback.py" gen-at "$tree" BackRowLink.v BackRowLink Endpoint_LinkModel.Row Endpoint_LinkModel.RowAB Endpoint_LinkModel > "$out/log/clightback.log" 2>&1 ||
  { cat "$out/log/clightback.log"; die "clightback.py gen-at"; }
new="$(comm -13 <(echo "$before") <(ls | sort) | tr '\n' ' ') LinkModelWrap.v LinkExportWrap.v"
for f in $new; do [ -L "$f" ] && die "$f: a file of the gate set"; done
order=$(python3 - . $new <<'PY'
import os, re, sys
d, files = sys.argv[1], sorted({f[:-2] for f in sys.argv[2:] if f.endswith(".v")})
req = re.compile(r"From\s+LeanCodegenParams\s+Require\s+(?:(?:Import|Export)\s+)?(.*?)\.(?=\s|$)", re.S)
deps = {m: sorted({n for g in req.findall(re.sub(r"\(\*.*?\*\)", " ", open(os.path.join(d, m + ".v")).read(), flags=re.S))
                   for n in g.split()} & set(files)) for m in files}
done, out = set(), []
def visit(m, path):
    if m in done: return
    if m in path: sys.exit("cycle: " + " ".join(path + [m]))
    for n in deps[m]: visit(n, path + [m])
    done.add(m); out.append(m)
for m in files: visit(m, [])
print(" ".join(f + ".v" for f in out))
PY
) || die "the compile order"
inc="-Q $plugin/src LeanImport -I $plugin/src -R $root/build/compose Bridge -R $he HelperExports -R $root/build/compose-frontend Frontend"
for d in lib common x86_64 x86 backend cfrontend driver cparser export; do inc="$inc -R $tree/$d compcert.$d"; done
inc="$inc -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib -R . LeanCodegenParams"
for f in $order; do
  # shellcheck disable=SC2086
  /usr/bin/time -o "$out/log/${f%.v}.time" -f "%e s, MAXRSS %M KB" rocq compile -q $inc "$f" > "$out/log/${f%.v}.log" 2>&1 ||
    { tail -30 "$out/log/${f%.v}.log"; die "rocq compile $f"; }
done
# 4. the artifact check of both rows
lr_lean=$(cd "$root" && lean --print-prefix)/include
[ -f "$lr_lean/lean/lean.h" ] && [ -f "$he/include/lean/lean.h" ] || die "no lean.h under $lr_lean or $he/include"
pin=$out/pin
mkdir -p "$pin/LinkModelWrap/export" "$pin/LinkExportWrap/export" || die "mkdir $pin"
cp "$ar/ref/AllocModelWrap.c" "$pin/LinkModelWrap/export/LinkModelWrap.c" &&
  sed '2s| AllocModelWrap\.c -o AllocModelWrap\.s$| LinkModelWrap.c -o LinkModelWrap.s|' "$ar/ref/AllocModelWrap.s" > "$pin/LinkModelWrap/export/LinkModelWrap.s" &&
  cp "$he/WrapOf.c" "$pin/LinkExportWrap/export/WrapOf.c" && cp "$he/$Y.c" "$pin/LinkExportWrap/export/LinkExportWrap.c" &&
  sed "2s| -export-clight Export$Y\.v $Y\.c -o $Y\.s\$| -export-clight LinkExportWrap.v LinkExportWrap.c -o LinkExportWrap.s|" "$he/$Y.s" > "$pin/LinkExportWrap/export/LinkExportWrap.s" ||
  die "the pinned dirs"
for f in "$ar/ref/AllocModelWrap.s:LinkModelWrap" "$he/$Y.s:LinkExportWrap"; do
  src=${f%:*} X=${f##*:}
  cmp -s <(sed 2d "$src") <(sed 2d "$pin/$X/export/$X.s") || die "pin/$X/export/$X.s is not $src but line 2"
  sed -n 2p "$pin/$X/export/$X.s" | grep -q " $X\.c -o $X\.s\$" || die "line 2 of pin/$X/export/$X.s does not name $X.c"
done
lr_rinc="-Q $plugin/src LeanImport -I $plugin/src -R $root/build/compose Bridge -R $he HelperExports -R $root/build/compose-frontend Frontend"
lr_art=""
for M in LinkModel LinkExport; do
  case $M in LinkModel) I=$lr_lean ;; *) I=$he/include ;; esac
  /usr/bin/time -o "$out/log/artifact-$M.time" -f "%e s, MAXRSS %M KB" env COMPCERT_TREE="$tree" CERT_TREE="$ar/tree" \
    ARTIFACT_CANONICAL_ATOMS=1 ARTIFACT_ROCQ_INC="$lr_rinc" sh "$root/audit/bridge/certify/artifact.sh" "$out/artifact-$M" "$out/all" "$pin" "$I" $M \
    > "$out/log/artifact-$M.log" 2>&1 || { tail -30 "$out/log/artifact-$M.log"; die "artifact.sh at the row $M (log $out/log/artifact-$M.log)"; }
  grep "^artifact: ok row $M: " "$out/log/artifact-$M.log" | cut -c1-600 | sed 's/^/link row: /'
  lr_art="$lr_art $M ($(sed -n "s/^artifact: ok row $M: \(.*\.s by the pinned ccomp = the certified asm13_$M printed (cmp, [0-9]* lines, sha256 [0-9a-f]*)\).*/\1/p" "$out/log/artifact-$M.log"));"
  rm -rf "$out/artifact-$M/tree"
done
rm -rf "$ar/tree"
echo "link row: ok, $(echo $order | wc -w) files compiled in $out/all ($(echo $order)); record RowU $(grep -c . "$rec") lines, the export's .s = helper-exports' but line 2; artifact at both rows:$lr_art $(( $(date +%s) - lr_t0 )) s, max $(cat "$out"/log/*.time | sed -n 's/.*MAXRSS \([0-9]*\) KB/\1/p' | sort -n | tail -1) KB"
